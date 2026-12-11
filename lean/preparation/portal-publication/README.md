# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lagarias–Sun asymptotic for reciprocal supernorm sums by largest part

## Original statement

    For each nonnegative integer $n$, let $\operatorname{Max}(n)$ be the set of all finite integer partitions whose largest part is exactly $n$. Define the sum of reciprocal supernorms
    $$
    \widehat W_{\max}(n)=\sum_{\lambda\in\operatorname{Max}(n)}\frac{1}{\widehat N(\lambda)}.
    $$
    The asymptotic asserted by Lagarias and Sun is
    $$
    \widehat W_{\max}(n)\sim\frac{e^\gamma}{n}\qquad(n\to\infty,\ n\in\mathbb N),
    $$
    where $\gamma$ is the Euler–Mascheroni constant. Equivalently, $n\widehat W_{\max}(n)$ tends to $e^\gamma$.
    
    The authors posed this asymptotic as a conjecture in the first version of their preprint. It follows from the paper’s exact product for the cumulative sum, its cumulative asymptotic, and its bounds for the prime indexed by the largest part.

## Source or original work

    Jeffrey C. Lagarias and Chenyang Sun, Asymptotics of Reciprocal Supernorm Partition Statistics, first arXiv version, August 2023. Section Three, subsection Three, printed page eleven, Conjecture Three dot Seven, Equation Three dot Eighteen.

## Definitions and assumptions

    Write $p_k$ for the $k$-th prime in increasing order, with $p_1=2$. If $\lambda=(\lambda_1,\ldots,\lambda_r)$ has positive parts in nonincreasing order, its supernorm is $\widehat N(\lambda)=\prod_{i=1}^r p_{\lambda_i}$, counting each occurrence of a repeated part. The empty partition has largest part zero and supernorm one. For $n\ge 1$, the sum ranges over all multiplicities of parts up to $n$, with a positive multiplicity of $n$. It is interpreted as a convergent sum of nonnegative real terms over that infinite set.
