# Strong representatives of SL₂ have nonsplit trace

This module proves `strongRepresentative_nonsplit`: for a number field
$F$ and every strong representative `r : StrongRepresentative F (group F)`
of $\mathrm{SL}_2$ over $F$ (an elliptic choice `r.a` of maximal torus
and a rational point `r.t` of that torus, whose image `r.element` in
$\mathrm{SL}_2$ has centralizer represented by the inclusion of the
torus), the trace $t$ of
the matrix coordinates of the point of `r.element` satisfies

$$t^2 - 4 \text{ is not a square in } F .$$

This is the half of
[`StrongIndexStatement`](StrongIndex.md) saying that the trace of a
strongly regular elliptic class with a rational point is nonsplit. The
proof works directly with the rational matrix $\rho\in\mathrm{SL}_2(F)$
of `r.element`: if $t^2-4=s^2$ with $s\in F$, it produces either a
nonzero homomorphism from the additive group into the centralizer
torus ($s=0$), which cannot exist, or an isomorphism of the centralizer
torus with $\mathbb{G}_m$ ($s\neq 0$), which contradicts ellipticity.

## Matrix algebra

The section `Matrices` holds identities for $2\times 2$ matrices over a
commutative ring $R$:

- `det_smul_one_add_smul`:
  $\det(x\cdot 1 + y M) = x^2 + xy\,\mathrm{tr}\,M + y^2\det M$, and
  `mul_self_fin_two`, the Cayley–Hamilton identity
  $M^2 = (\mathrm{tr}\,M)M - (\det M)\cdot 1$; `trace_map_fin_two` and
  `det_map_fin_two` say trace and determinant commute with ring maps.
- `unipotentMatrix Q`, for $\mathrm{tr}\,Q = \det Q = 0$, is the
  element $1 + xQ$ of $\mathrm{SL}_2(R)$; it is additive in $x$
  (`unipotentMatrix_zero`, `unipotentMatrix_add`) because $Q^2=0$.
- `torusMatrix P`, for $\mathrm{tr}\,P = 1$ and $\det P = 0$ (a rank-one
  idempotent, `mul_self_of_trace_det`), sends a unit $g$ to
  $g^{-1}\cdot 1 + (g-g^{-1})P\in\mathrm{SL}_2(R)$. It is a group
  homomorphism (`torusMatrix_one`, `torusMatrix_mul`) and injective
  (`torusMatrix_injective`), since $\mathrm{tr}(\texttt{torusMatrix}\,P\,g\cdot P) = g$
  (`trace_torusMatrix_mul`).
- `exists_eq_smul_one_add_smul`: if $M$ commutes with $D$ and one of
  $D_{01}$, $D_{10}$, $D_{00}-D_{11}$ is invertible, then
  $M = a\cdot 1 + bD$ for some $a,b\in R$. The coefficients are written
  down entrywise in each of the three cases and checked with
  `eq_smul_one_add_smul_of_entries`.

## Points of SL₂ and the rational matrix

For a test scheme $T$ over $\operatorname{Spec} F$, `testMap T` is the
structure map $F\to\Gamma(T,\mathcal O_T)$. `pointsEquiv_toUnit_comp`
shows that the pullback to $T$ of a rational section $x$ has matrix
coordinates the image of the rational matrix of $x$ under `testMap T`;
it is proved entrywise, as in
`Endoscopy.EllipticSL2.pointsEquiv_rationalSection`. Over the
spectrum of an $F$-algebra this gives `map_pointsEquiv_toUnit_comp`,
and over $F$ itself `coordinates_extendSection_eq`: the coordinates
`coordinates F F (extendSection F (group F) F x)` are
`SpecialLinear.Root.rationalMatrixEquiv F x`. With it,
`mem_pointCentralizer_iff` describes the centralizer of $x$ on $T$ as
the points whose matrix commutes with the image of the rational matrix
of $x$.

## Maps into a represented subgroup

For a subgroup functor $\Phi$ of a group scheme $G$ represented by
$i : K\to G$, `liftPoints` turns a natural family of homomorphisms
$\psi_T : H(T)\to G(T)$ with values in $\Phi(T)$ into a homomorphism of
group schemes $H\to K$; `liftPoints_comp` says that composing it with
$i$ recovers $\psi$ on points. It is built with `homOfPoints` from the
inverse of the bijection `IsRepresentedBy.pointsEquiv` between
$K(T)$ and $\Phi(T)$.

## The case $t^2 - 4 = 0$

`unipotentPoints N` is the family $y\mapsto 1 + yN$ on the points of
the vector group `VectorGroup.groupScheme F 1`, for a rational $N$ with
$\mathrm{tr}\,N=\det N=0$; it is natural in $T$
(`unipotentPoints_naturality`) and lands in the centralizer of $x$
when $N$ commutes with the rational matrix of $x$
(`unipotentPoints_mem`). `eq_zero_of_commute_of_isTorus` lifts it with
`liftPoints` to a homomorphism from the vector group into a torus
representing the centralizer. Such a homomorphism is trivial, because
the vector group is unipotent
(`VectorGroup.isUnipotent`, `comp_eq_one_of_isTorus`); evaluating at
the point $1$ over $F$ itself (`eq_zero_of_unipotentPoints_eq_one`)
gives $N=0$.

In the main theorem, $t^2-4=0$ gives $t = 2\varepsilon$ with
$\varepsilon=\pm 1$. If $\rho = \varepsilon\cdot 1$, the nilpotent
$N = \begin{pmatrix}0&1\\0&0\end{pmatrix}$ commutes with $\rho$, and
$N\neq 0$ is a contradiction. Otherwise $N=\rho-\varepsilon\cdot 1$ has
trace $0$ and determinant $1 - \varepsilon t + \varepsilon^2 = 0$, and
commutes with $\rho$, so $N=0$, again a contradiction.

## The case $t^2 - 4 = s^2$ with $s\neq 0$

Put $m = (t-s)/2$, a root of $X^2 - tX + 1$, and
$P = s^{-1}(\rho - m\cdot 1)$. Then $\mathrm{tr}\,P = 1$ and
$\det P = s^{-2}(m^2 - mt + 1) = 0$, so $P$ is a rational rank-one
idempotent.

`torusPoints P` is the family $g\mapsto g^{-1}\cdot 1 + (g-g^{-1})P$ on
the points of $\mathbb{G}_m$, natural in $T$
(`torusPoints_naturality`); `torusHom P` is the resulting homomorphism
$\mathbb{G}_m\to\mathrm{SL}_2$, a monomorphism by `mono_torusHom`.
`nonempty_iso_gm` shows that it represents the centralizer of $x$
whenever $P = c(\rho - m\cdot 1)$ for scalars $c, m$. Since
$\mathbb{G}_m$ is commutative, `range_eq_pointCentralizer` reduces this
to the inclusion of the centralizer in the image (the image then
contains $x$, and so commutes with it). A point $M$ of the centralizer
commutes with the image of $P$, and
`exists_inv_entry_map` shows that this image keeps an invertible
off-diagonal entry or an invertible difference of diagonal entries over
every $F$-algebra; so $M = a\cdot 1 + bP$ by
`exists_eq_smul_one_add_smul`. From $\det M = a(a+b) = 1$, the unit
$g = a+b$ with inverse $a$ satisfies $M = g^{-1}\cdot 1 + (g-g^{-1})P$.
Two monomorphisms representing the same subgroup functor are isomorphic
(`IsRepresentedBy.isoOfIsRepresentedBy`), so the torus of `r.a` is
isomorphic to $\mathbb{G}_m$.

`not_isEllipticTorus_of_iso` concludes: an isomorphism of the maximal
torus of a choice `a` for $\mathrm{SL}_2$ with $\mathbb{G}_m$, composed
with the isomorphism `a.scToTorus` (`choice_parts`), gives a rational
character and a rational cocharacter of the preimage torus with
pairing $1$, so `a` is not elliptic by
`not_isEllipticTorus_of_pairing` (both from
`Langlands.Stabilization.Elliptic.SL2.StrongIndexConjugation`). This
contradicts `r.elliptic`.
