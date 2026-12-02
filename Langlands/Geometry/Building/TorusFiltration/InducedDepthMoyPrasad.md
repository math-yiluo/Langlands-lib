# Moy–Prasad quotients of the induced depth models

Let \(F\) be a nonarchimedean local field, \(K\) the maximal unramified
extension of \(F\) inside its separable closure, and \(O\) the valuation ring
of \(K\). Let \(E_i\) (\(i\in I\), \(I\) finite) be intermediate fields of the
separable closure over \(K\) that are finite over \(K\), \(B=\prod_i E_i\), and
\(C\) the product of their valuation rings (`productIntegers`). For a
nonnegative real \(r\), \(J_r\subseteq C\) is the ideal of tuples all of whose
components have additive valuation \(\nu\ge r\), where \(\nu\) is the additive
valuation of the separable closure normalized over \(F\)
(`algebraicExtensionAddValuation`, `depthIdeal`).
`InducedTorusShallow.depthModel F E r`, from `InducedDepthPairs`, is the
depth-\(r\) integral model of \(T=\operatorname{Res}_{B/K}\mathbf G_m\). The
construction makes no assumption on the characteristic, so it covers equal and
mixed characteristic.

## Lie coordinates and the Lie lattice

`depthLieCoordinates` is the \(K\)-linear equivalence from the generic Lie
algebra `GenericLie O T` to \(B\). It is the composite of `GenericLie.equiv`,
which identifies the type synonym `GenericLie` with the Lie algebra of the
group scheme over \(K\), and `WeilGm.lieCoefficientEquiv`, which sends a
tangent vector to the first-order coefficient \(b\) of its dual-number unit
\(1+\varepsilon b\).

The model `depthModel F E r` is by definition `WeilCongruence.integralModel`
for the coefficient equivalence `productTensorEquiv`
\(K\otimes_O C\simeq B\) and the nonzero element \(\pi^{\lceil r\rceil}\) of
\(O\), where \(\pi\) is the base uniformizer. The image of
\(\pi^{\lceil r\rceil}\) lies in \(J_r\) because \(\nu(\pi)=1\). The module
proves this definitional equality by `rfl`. `WeilCongruence.mem_lieLattice_iff`
therefore says that a generic tangent vector lies in the Lie lattice of the
model exactly when its coefficient is the image of \(1\otimes j\) for some
\(j\in J_r\). By `productTensorEquiv_tmul` this image is the tuple
\((j_i)_i\). Conversely, an element of \(B\) whose coordinates all have value
at least \(r\ge0\) has integral coordinates and comes from an element of
\(J_r\) (`mem_depthIdeal`). This proves `mem_depthModel_lieLattice_iff`: a
generic tangent vector \(Y\) lies in the Lie lattice of `depthModel F E r`
exactly when \(r\le\nu(Y_i)\) for every \(i\), where \((Y_i)_i\) are its Lie
coordinates.

## Integral points and Lie lattice from the coefficients

A unit \(w\) of \(C\) maps to the unit \((w_i)_i\) of \(B\), which is a
rational point of \(T\) through `WeilGm.rationalUnitsEquiv`. This map is
injective because \(C\to B\) is injective. `mem_depthModel` says that a
rational point is integral for the depth-\(r\) model exactly when its
coefficient is the image of a unit \(w\) of \(C\) with \(w-1\in J_r\), that is,
of an element of `WeilCongruence.principalUnits` \(U_{J_r}\). This gives the
group isomorphism `depthModelPointEquiv r` from \(U_{J_r}\) to the integral
points of `depthModel F E r`. `depthModelPointEquiv_coordinate` states that the
coefficients of the point attached to \(w\) are the coordinates of \(w\).

Similarly, sending \(j\in J_r\) to the generic tangent vector with Lie
coordinates \((j_i)_i\) is \(O\)-linear and injective. The scalar law for this
map follows from \(1\otimes(cj)=(\operatorname{algebraMap}(c))\cdot
(1\otimes j)\) and the \(K\)-linearity of the two coordinate maps. The proof
uses the canonical module structures for \(K\) over \(O\), \(K\otimes_O C\)
over \(K\), and the generic Lie algebra over \(K\). By the Lie lattice
criterion the map sends \(J_r\) onto the Lie lattice of `depthModel F E r`.
This gives the \(O\)-linear equivalence `depthModelLieEquiv r`, with coordinate
formula `depthModelLieEquiv_coordinate`.

## The quotient isomorphism

The rational points of \(T\) commute, since they correspond to units of the
commutative ring \(B\). Hence the integral points of the depth-\(s\) model
that lie in the depth-\(r\) group form a normal subgroup of that group
(`depthModel_integralPoints_subgroupOf_normal`). The denominators are the
intersections with the numerators: the subgroup
`(depthModel F E s).integralPoints.subgroupOf (depthModel F E r).integralPoints`
and the comap of the depth-\(s\) Lie lattice along the inclusion of the
depth-\(r\) Lie lattice. Applying the two coefficient criteria at depth \(s\),
`depthModelPointEquiv r` matches the first with
\(U_{J_s}\cap U_{J_r}\), as a subgroup of \(U_{J_r}\), and
`depthModelLieEquiv r` matches the second with the comap of \(J_s\) along
\(J_r\hookrightarrow C\). The latter equality uses the fact that a linear
equivalence carries a submodule onto another submodule when membership in
the second is equivalent to membership of its inverse image in the first.

For \(0<r\) and \(s\le 2r\), `depthModelMoyPrasadEquiv` is the composite of
the following isomorphisms:

1. the isomorphism of quotient groups induced by the inverse of
   `depthModelPointEquiv r` (`QuotientGroup.congr`);
2. `depthPrincipalUnitEquiv`, which sends the class of \(w\) to the class of
   \(w-1\) in \(J_r/(J_r\cap J_s)\);
3. `Submodule.Quotient.restrictScalarsEquiv`, which identifies this quotient of
   \(C\)-modules with the quotient of the underlying \(O\)-modules;
4. the map induced on quotients by `depthModelLieEquiv r`
   (`Submodule.Quotient.equiv`).

The `Multiplicative` type synonym writes the additive quotient of Lie lattices
as a group, as in `depthPrincipalUnitEquiv`.

`depthModelDifference r x` is the element of the depth-\(r\) Lie lattice that
`depthModelLieEquiv r` attaches to \(w-1\), where \(w\in U_{J_r}\) corresponds
to the integral point \(x\). `depthModelDifference_coordinate` identifies
each Lie coordinate with the corresponding coordinate of \(w-1\).
Applying `depthModelPointEquiv_coordinate` to \(w\) and using the inverse
law of `depthModelPointEquiv r` identifies this coordinate with the
coefficient of \(x\) minus one. `depthModelMoyPrasadEquiv_mk`
states that the class of \(x\) maps to the class of `depthModelDifference r x`.
It holds by `rfl`.

The construction requires only \(0<r\) and \(s\le2r\), the hypotheses of
`depthPrincipalUnitEquiv`. If also \(r\le s\), then \(J_s\subseteq J_r\), so
the denominators are the depth-\(s\) integral points and Lie lattice
themselves. This is the range \(0<r\le s\le 2r\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.6.9 and the paragraph of its proof on induced tori, printed pp. 673–674
(PDF pp. 704–705). There the isomorphism is stated for \(r>0\) and
\(r<s\le2r\). For \(T=\operatorname{Res}_{\ell/k}S\) with \(S\) split, the
proof identifies \(T(k)_r\) and \(\mathfrak t(k)_r\) with \(S(\ell)_r\) and
\(\mathfrak s(\ell)_r\) for the extended valuation and uses
\(1+x\mapsto x\), factor by factor. This module carries out that computation for
the induced torus \(\operatorname{Res}_{B/K}\mathbf G_m\) on the integral
points and the Lie lattice of `depthModel`.

- Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`
- SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`
