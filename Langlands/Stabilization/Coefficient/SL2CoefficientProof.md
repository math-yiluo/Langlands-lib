# The four global coefficients for a quadratic torus of SL₂

`Langlands.Stabilization.Coefficient.sl2Coefficient` proves
[`SL2CoefficientStatement`](SL2Coefficient.md). For a quadratic extension
$E/F$ of number fields inside $\overline F$, take $G=\mathrm{SL}_2$ and
$H=\operatorname{Res}^1_{E/F}\mathbb G_m$. All four coefficients of
[the global datum](Global.md) equal $1/4$. The proof uses
[`sl2Centres`](SL2CentresProof.md) for existence of the coordinates, then
computes the values for **every** realization $A$ with `SL2Coordinates E h A`.

## Localization and the determinant

Write $\Gamma=\operatorname{Gal}(\overline F/F)$. The ambient character
module is trivial. Every element acts as the identity, so the quotient of
$\Gamma$ by the action kernel is trivial. On the endoscopic side the kernel
is $\Gamma_E$, of index $[E:F]=2$ by
`IntermediateField.finrank_eq_fixingSubgroup_index`. Both quotients are
cyclic. By [`kerOneFacts`](KerOneProof.md) the two localization kernels
are therefore trivial. Each has order one, giving $k=1$.

The ambient coinvariants are trivial by surjectivity of the coinvariant
map. The quotient by torsion, its rational scalar extension and the
quotient by the fixed space are consequently all zero. In
`quotientDet_of_subsingleton` the determinant on this last space is one,
so $j=1$.

## Fixed centres and Tamagawa factors

Let $U$ and $V$ denote `fixedG` and `fixedH`, and let $c$ count connected
components. The group $U$ lies in the ambient dual centre because the
lifts it centralizes include every pair $(x,1)$ for $x\in\widehat G$.
The ambient dual centre is trivial by `sl2Centres`. This also makes the
subgroups `overlap`, `kappaG` and `centralLifts` trivial, and hence the
quotient `centralQuotient` has just one component.

The same theorem gives $V=\{1,t(-1)\}$. The upper left entries distinguish
the two elements. Thus `barredCentreOrder`, the index $[V:U\cap V]$, is two.
A finite $T_1$ group is discrete, so $c(V)=2$. We get
\[
  \delta = c(U)c(V)^{-1}c(\mathrm{overlap}) = 1/2.
\]
[`fixedCoordinates`](FixedCoordinatesProof.md) identifies $c(U)$ and
$c(V)$ with the orders of the component groups in character coordinates.
Dividing these orders by the two localization kernel orders yields
$\tau_1(G)=1$ and $\tau_1(H)=2$.

## Automorphisms modulo the dual torus

The argument in `SL2CoefficientProof.slTwoAutomorphismOrders` works for
the [matrix datum](../../Endoscopy/Data/SL2EllipticTorus.md) attached to
any open subgroup of index two, given the trivial ambient dual centre and
`outKernel = dual`. Both hypotheses hold here by `sl2Centres`.

Write $n$ for `weyl` and $c_w$ for `weylHom` at $w$. The endoscopic group
consists of pairs $(g,w)$ with $g c_w^{-1}\in\widehat H$. Conjugation
by $n$ acts on the torus by inversion, and $n$ commutes with $c_w$ since
$c_w$ is either $1$ or $n$. Thus $(n,1)$ normalizes the group. Since $n$
commutes with $s=t(-1)$, it represents an automorphism. Its middle diagonal
entry $-1$ distinguishes it from every torus element.

An automorphism $g$ satisfies $gsg^{-1}=zs$ with $z$ central in the
ambient dual group. Hence $z=1$. The matrix calculation `centralizer_sElt`
puts $g$ in $\widehat H$ or $\widehat Hn$. Since $n^2=1$, either $g$ or
$gn$ belongs to the torus. This proves the relative index is two by
`Subgroup.relIndex_eq_two_iff_exists_notMem_and`. The kernel equality
then gives $|\mathrm{Out}|=2$. The torus is closed by `isClosed_torusGroup`,
so its preimage in the automorphism group is closed. The quotient
`AutModDual` is therefore a two-point $T_1$ space. Its component order is
also two.

## Substitution and comparison

In the following table $b=[V:U\cap V]$, $o=|\mathrm{Out}|$ and
$a_G=\tau_1(G)c(\mathrm{centralQuotient})^{-1}c(\mathrm{overlap})=1$.
The last step unfolds the four rational expressions and normalizes them.

| Expression | Formula | Value |
|---|---|---|
| `mwCoefficient` | $j^{-1}c(\mathrm{AutModDual})^{-1} k\delta$ | $1/4$ |
| `arthurCoefficient` | $c(\kappa_G)^{-1} k b^{-1} o^{-1}$ | $1/4$ |
| `ksCoefficient` | $a_G o^{-1}\tau_1(H)^{-1}$ | $1/4$ |
| `kottwitzCoefficient` | $\tau_1(G)\tau_1(H)^{-1}o^{-1}$ | $1/4$ |

Labesse and Langlands, *L-indistinguishability for SL(2)*, §5, printed
p. 756, take one torus per isomorphism class of quadratic extension. Each
regular stable class has two representatives in its torus, and the index
$[\mathfrak E(H/\mathbb A):\mathfrak E(H/F)]$ is two. The multiplier
immediately before (5.9) is therefore $2^{-1}2^{-1}$. The final equality
compares `kottwitzCoefficient` to this scalar, `labesseLanglandsFactor`.
The torus volume stays inside (5.9). The comparison concerns the scalar
alone and makes no claim about transfer of test functions.

The source is `labesse-langlands-1979-l-indistinguishability-sl2`, SHA-256
`fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`.
The [statement page](SL2Coefficient.md) records the source normalizations
for the four formulas.
