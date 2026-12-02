# Spreading out abelian schemes over number fields

`Langlands.AbelianScheme.numberFieldAbelianModel` proves the proposition
`Langlands.AbelianScheme.NumberFieldAbelianModelStatement`. Given a number
field \(K\), a smooth proper \(K\)-scheme \(X\) and an abelian scheme \(A\)
over \(X\), it chooses one ring of \(S\)-integers over which both extend,
with a generic-fibre isomorphism of abelian schemes over \(X\).

## The model and its operations

`numberFieldSpreadProperExistence` supplies an initial model \(N_0 \to M_0\) of
the proper morphism underlying \(A \to X\), with compatible generic-fibre
isomorphisms. Their compatibility identifies the underlying \(X\)-scheme of
\(A\) with the pullback of \(N_0 \to M_0\) along \(X \to M_0\).
`numberFieldSIntegersOverIsColimit` identifies \(K\) as the colimit of the
rings of \(S\)-integers above the initial level. Taking spectra and pulling
back along \(M_0\) gives a limit of schemes with limit \(X\). These models of
\(X\) are quasi-compact and quasi-separated, and their transition maps are
affine.

`relativeMorphismAtLevel` pulls this limit diagram back to the source of the
morphism to be descended. The terminal object and the relevant fibre
powers of \(N_0\) are proper over \(M_0\), so this pullback gives
quasi-compact, quasi-separated sources at every stage. Mathlib's
`Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` factors its
generic morphism to the original target through a finite stage. The pullback
universal property then gives a morphism over that stage, with the same
generic-fibre compatibility at every refinement. `abelianSchemeAtLevel`
applies this to the unit, multiplication and inverse. It compares terminal
objects by uniqueness and fibre products by their two projections, so the
lifted operations pull back to the operations of \(A\) under the underlying
scheme isomorphism.

The proof chooses a common refinement of the stages for these operations
and for `numberFieldSpreadEventualSmoothness`,
`numberFieldSpreadEventualProperness` and
`numberFieldSpreadEventualSmoothGeometricallyConnected`. At this stage
\(M\) is smooth and proper over the ring of \(S\)-integers, and the relative
model \(N \to M\) is smooth, proper and has geometrically connected fibres.
Properness of \(N \to M\) comes from base change of \(N_0 \to M_0\).

## The group laws and the generic-fibre isomorphism

The inclusion of the \(S\)-integers into \(K\) induces an affine,
schematically dominant morphism of spectra. Since \(M\) is flat over the
ring of \(S\)-integers, the generic-fibre map \(X \to M\) is quasi-compact
and schematically dominant. For a flat source and a separated target over
\(M\), two relative morphisms that agree after pullback to \(X\) agree over
\(M\). Indeed, the pulled-back source is schematically dominant over the
source by flat base change, and the diagonal of the separated target is a
closed immersion. The proof uses
`Langlands.GroupScheme.ext_of_isSchemeTheoreticallyDominant` for this
last step.

Smoothness makes \(N\) and its fibre powers flat over \(M\), and properness
makes \(N \to M\) separated. The group identities, including commutativity,
therefore follow from those of \(A\). The compatible unit and multiplication
give an isomorphism of group schemes, which is an isomorphism in
`AbelianScheme X.left`. The final pullback comparison identifies \(X \to M\)
with the inverse of `e : numberFieldModelGenericFiber K S M ≅ X` followed by
the first projection, as required by the proposition.

## Sources

Grothendieck and Dieudonné, *Éléments de géométrie algébrique IV*, provide
the finite-presentation limit theorem in IV₃, Théorème 8.8.2(i)–(ii)
(pp. 28–29), eventual properness in IV₃, Théorème 8.10.5(xii) (pp. 37–38),
constructibility of the geometrically connected fibre locus in IV₃,
Théorème 9.7.7(ii) (p. 79), and eventual smoothness in IV₄, Proposition
17.7.8(ii) (p. 75). See the [third part](https://www.numdam.org/item/PMIHES_1966__28__5_0/)
and the [fourth part](https://numdam.org/item/10.1007/BF02732123.pdf).

Brian Conrad, *Weil and Grothendieck approaches to adelic points* (2011),
Theorem 3.4 and Remark 3.5 (pp. 5–6), give the limit argument for schemes
over rings of outside-set integers. The registered source identifiers
appear in the [statement's source map](NumberFieldAbelianModelStatement.md).
