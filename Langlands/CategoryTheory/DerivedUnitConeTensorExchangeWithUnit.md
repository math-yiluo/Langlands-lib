# Exchange of the tensor comparisons of derived cone triangles of units via computation units

## Setting

`𝒜`, `𝒢`, `𝒮` and `𝒜'`, `𝒢'`, `𝒮'` are Grothendieck abelian closed braided
monoidal categories whose tensor products are additive in each variable, with
derived categories and functorial flat resolutions. There are additive
functors with adjunctions `adj : j ⊣ r` (`j : 𝒜 ⥤ 𝒢`) and
`adj' : j' ⊣ r'` (`j' : 𝒜' ⥤ 𝒢'`), and additive functors `i : 𝒜 ⥤ 𝒮`,
`i' : 𝒜' ⥤ 𝒮'`. The functors `j`, `j'` are strong monoidal on complexes, and
`i`, `i'` are lax monoidal on complexes. The module
`Langlands.CategoryTheory.DerivedUnitConeTensor` gives the tensor comparisons
`d = unitConeTensorHom adj αi` and `d' = unitConeTensorHom adj' αi'` for the
derived cone triangles `T`, `T'` of the whiskered units `i ⟶ (j ⋙ r) ⋙ i` and
`i' ⟶ (j' ⋙ r') ⋙ i'`. Here `αi : Qh ⋙ Li ≅ i ⋙ Qh` and
`αi' : Qh ⋙ Li' ≅ i' ⋙ Qh` identify functors `Li`, `Li'` between derived
categories with `i`, `i'` on homotopy categories.

The exchange is along additive lax monoidal functors `t : 𝒜 ⥤ 𝒜'`,
`s : 𝒮 ⥤ 𝒮'`, `g : 𝒢 ⥤ 𝒢'` with comparisons `a : i ⋙ s ⟶ t ⋙ i'` and
`c : t ⋙ j' ≅ j ⋙ g`. Derived functors `Lt`, `Ls` come with isomorphisms
`γt : Q ⋙ Lt ≅ t ⋙ Q` and `γs : Q ⋙ Ls ≅ s ⋙ Q`. `Ls` commutes with shifts
and `γs.hom` respects the shifts. Lax monoidal structures are given on `Ls`,
`Lt`, on `t`, `s`, `g`, and on these functors applied degreewise to cochain
complexes, together with a natural transformation `e_ex : Li ⋙ Ls ⟶ Lt ⋙ Li'`.
The exchange of the derived cone triangles is
`ex = DerivedCone.derivedConeTriangleExchangeWithUnit` with first comparison
`a` and second comparison `DerivedCone.unitExchangeSnd adj adj' a c`.

## Result

`unitConeTensorHom_exchangeWithUnit_hom₃` assumes the following.

* `hs`, `hi`, `hi'`, `ht`, `hg`, `hj`, `hj'`: the tensorators of the
  degreewise functors on complexes are given in each bidegree by the tensorators
  of `s`, `i`, `i'`, `t`, `g`, `j`, `j'` (`IsDegreewiseTensorator`).
* `ha`: `a` is monoidal:
  `μ_s(i X, i Y) ≫ s(μ_i(X, Y)) ≫ a(X ⊗ Y) = (a X ⊗ a Y) ≫ μ_i'(t X, t Y) ≫ i'(μ_t(X, Y))`.
* `hc`: `c.inv` is monoidal in the same sense, with `g`, `j`, `j'` in place of
  `s`, `i`, `i'`.
* `hμs`, `hμt`: the comparison isomorphisms `γs`, `γt` are monoidal on all
  complexes, as in `Langlands.CategoryTheory.DerivedConeTensorExchangeWithUnit`.
* `he`: for every complex `P`,
  `e_ex(Q P) ≫ Li'(γt P) ≫ objQNatIso i' Li' αi' (t P) = Ls(objQNatIso i Li αi P) ≫ γs(i P) ≫ Q(a_P)`,
  where `objQNatIso i Li αi : Q ⋙ Li ≅ i ⋙ Q` is obtained from `αi`.

The conclusion holds for all `X`, `Y` in `D(𝒜)`:
`μ_Ls(T(X)₃, Li Y) ≫ Ls(d(X, Y).hom₃) ≫ ex(X ⊗ Y).hom₃ = (ex(X).hom₃ ⊗ e_ex(Y)) ≫ d'(Lt X, Lt Y).hom₃ ≫ T'(μ_Lt(X, Y)).hom₃`.

It differs from `unitConeTensorHom_exchange_hom₃` in
`Langlands.CategoryTheory.DerivedUnitConeTensorExchange` in two ways. There is
no hypothesis that `t` preserves K-injective complexes or K-flat complexes, and
the exchange is the one characterized by the computation units.

## Proof

The chain-level hypotheses are produced exactly as in
`unitConeTensorHom_exchange_hom₃`. The lemma `mapHomologicalComplex_μ_comp_app_tensor`
turns `ha` and `hc` into the corresponding identities for the degreewise
functors on complexes. `unitChainB_unitExchangeSnd` gives the compatibility of
the second comparison `unitExchangeSnd adj adj' a c` with the chain-level
comparisons. `mappingConeTriangleExchange_app_tensor_hom₃` then gives the
chain-level hypothesis `hcone`. The result is
`derivedConeTensorHom_exchangeWithUnit_hom₃` (module
`Langlands.CategoryTheory.DerivedConeTensorExchangeWithUnit`) applied to the
chain tensor data `unitChainTensorData adj`, `unitChainTensorData adj'` and the
identifications `objQNatIso i Li αi`, `objQNatIso i' Li' αi'`.

## Provenance

Internal. The identity is internal work toward the coefficient-ring tensor
compatibility `IsVanishingBaseLineTwistCoefficient` (module
`Langlands.Correspondence.Laumon.LocalFourierBaseChange`). SGA 7 II, Exposé XIII
(2.1.2.4), p. 100, is the source of the specialization triangle, whose third
vertex is the complex of vanishing cycles. G. Laumon, *Transformation de
Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65 (1987), (2.5.2), p. 165, compares the three local Fourier
transforms with extension of the finite base field; it is the base-change
context of the statement served here, not a source of this identity.
