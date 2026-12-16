# Finiteness and uniform truncation for root valuation labels

`Langlands.RootValuation.boundedLabels_spec` proves `BoundedLabelsStatement`
from [Coefficients](Coefficients.md). The argument uses the numerical identity
in `boundedLabels` and the positivity clause of
[`cartanCoefficients`](CartanCoefficientsProof.md).

Write $n=\dim_k V$, $c=\operatorname{conductor}(\rho(w))$ and
$\ell=\operatorname{ord}(w)$. The conductor is a natural number obtained by
subtracting a dimension from $n$, so $c\le n$. For $\delta\le B$ the common
level $N=2(B+n)+1$ satisfies $2(\delta+c)<N$. Since $W$ is finite,
$\ell>0$. For each index $i$ we therefore have

$$m_i\le\sum_j m_j=\ell(2\delta+c)\le\ell\,2(\delta+c)<\ell N.$$

For each $w$ we can thus regard $m$ as a function from $I$ to
`Fin (orderOf w * N)`. The dependent sum of these function spaces over $W$
is finite because both $I$ and $W$ are finite. The map forgetting the bounds
on the function values has every bounded label in its image.

If $\delta>0$, then $\ell(2\delta+c)>0$, so the sum has a nonzero term.
This yields an index with $m_i>0$ without assuming $I$ nonempty. For a
nonempty `cartanStratum`, the strict bounds on all $m_i$ let us apply
`cartanCoefficients` at cutoff $\ell N$. It gives $1\le c+C$ for the
linear cost $C$ at that cutoff. Adding $\delta$ and rearranging gives
$\delta+1\le C+(\delta+c)$.
