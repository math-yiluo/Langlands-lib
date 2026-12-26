# Direct sums of Arthur parameters and a hyperbolic form on a repeated block

`hyperbolicPair` proves `HyperbolicPairStatement`. That statement is the
linear algebra of adding a self-dual GL pair in the intermediate Levi
calculation of §6.2 of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets*. The proof sets
$\tau=\rho\oplus(\sigma\oplus\sigma)$ and puts a hyperbolic Gram matrix
on the repeated block.

## Direct sums

The module provides the following direct sum constructions in the namespace
`Langlands.Endoscopy.Parameter.HyperbolicPair`. They apply to any two
parameters, self-dual or not.

- `diagSum X Y` is the block-diagonal matrix $\begin{pmatrix}X&0\\0&Y\end{pmatrix}$.
  It is reindexed from `Fin m ⊕ Fin n` to `Fin (m + n)` by `finSumFinEquiv`,
  so the first $m$ coordinates carry $X$.
  `diagSum_mul`, `diagSum_one` and `diagSum_transpose` state that products,
  the identity and transposes are computed blockwise.
- `sumGL : ComplexGL m × ComplexGL n →* ComplexGL (m + n)` is the
  block-diagonal embedding, and `sumGL_val` gives its matrix as `diagSum`.
  `sumTrace` gives $\operatorname{tr}(X\oplus Y)=\operatorname{tr}X+\operatorname{tr}Y$,
  and `sumDet` gives $\det(X\oplus Y)=\det X\det Y$.
- `sumRep ρ σ : ARep k W (m + n)` is the direct sum of two Arthur parameters,
  the composite of $\rho\times\sigma$ with `sumGL`. `sumRep_apply` evaluates it.
- `sumParity` states that if $\rho$ and $\sigma$ satisfy the matrix parity
  condition `HasMatrixParity` for the same data $D$ and sign $\varepsilon$, so
  does their direct sum, with the block-diagonal Gram matrix.

`sumRep` satisfies the conditions in `ARep` as follows.

- *Semisimplicity.* For each Weil element, take the radical of the product of
  the two minimal polynomials. It is squarefree and divisible by both minimal
  polynomials, so it annihilates both blocks. By `aeval_fromBlocks_zero` it
  annihilates the block-diagonal matrix, which is therefore semisimple.
- *Regularity.* On the special linear factors, each matrix entry is an entry
  of one summand or zero.
- *Continuity.* The map is continuous entrywise in the same coordinates.
- *Bounded image.* The closure of the image of the Weil group lies in the image
  under the continuous map `sumGL` of the product of the two compact closures.

## The repeated self-dual block

Write $c,d$ for the automorphism and the element in $D$. By `parityMatrix`
(the matrix criterion for parity) it suffices to produce invertible Gram
matrices. Since $\sigma$ is conjugate self-dual, there is an invertible $A$
with $\sigma(c g)^t A\sigma(g)=A$ for all $g$. Put

$$
 B=\varepsilon (A\sigma(d))^t,\qquad
 J=\begin{pmatrix}0&A\\B&0\end{pmatrix}.
$$

$B$ is invertible because $\varepsilon=\pm1$.

- *Invariance of $B$.* The identity $d\,c(g)=c^{-1}(g)\,d$ follows from
  $c(c(x))=d^{-1}xd$. Apply it to the transpose of the invariance equation
  at $c^{-1}(g)$.
- *The relation $A^t=\varepsilon B\sigma(d)$.* Use the invariance at $d$,
  $c(d)=d$ and $\varepsilon^2=1$.

These two facts give invariance and the parity equation
$J^t=\varepsilon J(\sigma\oplus\sigma)(d)$ for $J$. Its inverse has
$B^{-1}$ in the upper right and $A^{-1}$ in the lower left block. So
$\sigma\oplus\sigma$ satisfies
`HasMatrixParity` with sign $\varepsilon$.

## Assembling $\tau$

For $\rho$, `parityMatrix` turns the hypothesis `HasParity` into a Gram
matrix when $m\ne0$. When $m=0$ the unique matrix of size zero serves.
`sumParity` then gives the parity of $\tau$, and `parityMatrix` converts it
back to `HasParity`. Two applications of `sumTrace` give
$\operatorname{tr}\tau(g)=\operatorname{tr}\rho(g)+(\operatorname{tr}\sigma(g)+\operatorname{tr}\sigma(g))$.
For the untwisted data, take determinants in $\sigma(g)^tA\sigma(g)=A$. This
gives $\det\sigma(g)^2=1$. Then two applications of `sumDet` give
$\det\tau=\det\rho$.
