# Finiteness of the character action of a realized chart: proof

Module `Langlands.Endoscopy.Weighted.FacetWeightImageProof`.

It proves `Langlands.Endoscopy.Weighted.Facet.WeightImageStatement` as the
theorem `Langlands.Endoscopy.Weighted.Facet.weightImageStatement`: if a chart
`C : Chart R P` realizes a transport table `t : Transport R k`
(`C.Realizes t`), then there is a subgroup `H` of the integral automorphisms
`D.X ≃ₗ[ℤ] D.X` of the **full** character lattice whose carrier is the range of
`t.weight` and which is finite.

Notation: `K = SeparableClosure F` and `Γ = Gal(K/F)`. A tame operator `τ` is
realized by `σ ∈ Γ` (`TameOperator.RealizedBy B σ`) when `σ` restricts on the
tame field `B.tameField` to an automorphism realizing `τ`. The torus clause of
`Chart.Realizes` says: if `τ` is realized by `σ`, then for every geometric point
`h` of the split torus of the chart there is a point `h'` with
`σ • C.point h = C.point h'` and `σ(χ(h)) = (t.weight τ χ)(h')` for every
`χ ∈ D.X`, where `χ(h)` denotes the value of the character `C.L.weight χ` at `h`.

The idea: every element of `Γ` realizes some tame operator and every tame
operator is realized by some element of `Γ`, so `t.weight` induces a group
homomorphism `Γ → (D.X ≃ₗ[ℤ] D.X)` with the same range. Its kernel contains the
fixing subgroup of a finite extension of `F`, so it has finite index and the
range is finite. All helper results are in the namespace
`Langlands.Endoscopy.Weighted.Facet.WeightImage`.

## Realizing elements

`exists_realizedBy B σ` and `exists_realizer B τ` come from the theorem
`tameOperatorStatement` (module `Langlands.Endoscopy.Weighted.TameOperatorProof`):
the tame field is normal over `F`, every automorphism of it over `F` realizes a
tame operator, and every tame operator is realized by an automorphism of it.
Restriction (`AlgEquiv.restrictNormal`) and extension (`AlgEquiv.liftNormal`)
between `Γ` and the automorphisms of the normal subextension `B.tameField`
transfer both facts to `Γ`: every `σ ∈ Γ` realizes some tame operator, and every
tame operator is realized by some `σ ∈ Γ`.

## Points and characters of the chart's torus

- `exists_unit_zpow_eq_one`: `K` has a unit `v` of infinite order. By
  `ValuativeRel.IsNontrivial.exists_lt_one` and
  `ValuativeRel.valuation_surjective` there is `a ∈ F` with valuation strictly
  between `0` and `1`; then `a ^ m` has valuation `< 1` for `m > 0`
  (`pow_lt_one₀`), so no nonzero power of `a`, and hence of its image in `K`,
  equals `1`.
- `character_ext`: two elements `χ, ψ ∈ D.X` whose characters take the same
  value at every geometric point of the split torus are equal. Otherwise there
  is a `ℤ`-linear functional `f` with `f(χ - ψ) ≠ 0`
  (`Module.Projective.exists_dual_ne_zero`). The homomorphism
  `λ ↦ v ^ f(C.L.weight⁻¹ λ)` on the character lattice of the split torus is the
  family of character values of some point `s`
  (`EquivariantCharacterValueDescent.exists_characterValue_eq`, applied to the
  split torus `C.p.isSplitTorus`). Evaluating at `s` gives `v ^ f χ = v ^ f ψ`,
  so `v ^ f(χ - ψ) = 1` and `f(χ - ψ) = 0`, a contradiction.
- `point_injective`: `C.point` (the inclusion of the torus followed by
  conjugation by `C.g`) is injective on geometric points, because the inclusion
  is a monomorphism (`C.p.isMaximalTorus`) and the base-change equivalence of
  points is a bijection.
- `inverseConjugate_inv`: the coefficient conjugations
  `inverseConjugate F K C.p.torus σ` and `inverseConjugate F K C.p.torus σ⁻¹` of
  torus points are mutually inverse; both are coefficient actions
  (`affineBaseChangeEquiv_inverseConjugate`), and `GaloisPoint.conjugate` is an
  action.
- `characterValue_inverseConjugate_inv`: if `σ⁻¹` acts trivially on the
  character lattice (`characterLattice.galoisRepresentation F K C.p.torus σ⁻¹ = 1`),
  then `χ(inverseConjugate σ⁻¹ s) = σ(χ(s))`; this is the library lemma
  `characterValue_inverseConjugate` with the Galois action on `χ` removed.
- `smul_point`: if `σ` fixes the conjugator `C.g`, then
  `σ • C.point h = C.point (inverseConjugate σ⁻¹ h)`: conjugation by the fixed
  `C.g` commutes with `σ`, and the inclusion of the torus is natural with
  respect to the coefficient automorphism `σ`
  (`GroupScheme.affinePointsTarget_naturality`).

## The weights as a homomorphism

- `weight_eq_one`: if `τ` is realized by `σ`, `σ` fixes `C.g`, and `σ⁻¹` acts
  trivially on the character lattice, then `t.weight τ = 1`. For a point `s`,
  apply the torus clause to `h = inverseConjugate σ s`: by `smul_point` and
  `inverseConjugate_inv`, `σ • C.point h = C.point s`, so the point `h'` it
  provides is `s` (`point_injective`). Hence
  `(t.weight τ χ)(s) = σ(χ(inverseConjugate σ s)) = χ(s)` by
  `characterValue_inverseConjugate_inv` and `inverseConjugate_inv`, and
  `character_ext` gives `t.weight τ χ = χ`.
- `weight_mul`: if `τ₁, τ₂, τ₃` are realized by `σ₁, σ₂, σ₁σ₂`, then
  `t.weight τ₃ = t.weight τ₁ * t.weight τ₂`. Given a point `s`, the torus
  clause for a tame operator realized by `(σ₁σ₂)⁻¹` gives `h` with
  `(σ₁σ₂) • C.point h = C.point s`. Applying the torus clause for `τ₂` to `h`,
  then for `τ₁` to the resulting point, and for `τ₃` to `h`, both chains end at
  `s` (`point_injective`), and both give `(σ₁σ₂)(χ(h))` as the value at `s` of
  the characters of `t.weight τ₃ χ` and of `t.weight τ₁ (t.weight τ₂ χ)`.
  Conclude by `character_ext`.
- `weight_eq`: the weight depends only on a realizing element. If `τ` and `τ'`
  are both realized by `σ`, take a tame operator `τ₀` realized by `1`;
  `weight_mul` for `τ'`, `τ₀` and `τ` (realized by `σ`, `1` and `σ · 1`) gives
  `t.weight τ = t.weight τ' * t.weight τ₀`, and `t.weight τ₀ = 1` by
  `weight_eq_one` (the identity fixes `C.g` and acts trivially on the lattice).
- `weightOf B t σ` is the weight of a chosen tame operator realized by `σ`;
  `weightOf_mul` is `weight_mul` for the chosen operators; `weightHom` is the
  resulting monoid homomorphism `Γ →* (D.X ≃ₗ[ℤ] D.X)`, and `weightHom_eq` says
  `weightHom σ = t.weight τ` for every `τ` realized by `σ`.

## The main theorem

Take `H` to be the range of `weightHom`.

- Its carrier is the range of `t.weight`: each `weightHom σ` is the weight of
  the chosen operator, and each `t.weight τ` equals `weightHom σ` for an element
  `σ` realizing `τ` (`exists_realizer`, `weightHom_eq`).
- Finiteness. `LeviCoverIndexProof.exists_finite_fixing` gives a finite
  intermediate field `E_g` whose fixing subgroup fixes `C.g`, and
  `torusLatticeGaloisContinuity` (for the torus `C.p.torus`, split over `K`)
  gives a finite intermediate field `L` whose fixing subgroup acts trivially on
  the character lattice. The fixing subgroup of `E_g ⊔ L` is the intersection
  of the two (`IntermediateField.fixingSubgroup_sup`); for `σ` in it, `σ⁻¹`
  also fixes `L`, so `weight_eq_one` and `weightHom_eq` put `σ` in the kernel of
  `weightHom`. The fixing subgroup of the finite-dimensional field `E_g ⊔ L`
  has index its degree (`IntermediateField.finrank_eq_fixingSubgroup_index`,
  as `K/F` is Galois), which is positive, so the kernel has finite index
  (`Subgroup.finiteIndex_of_le`), and the range, isomorphic to the quotient by
  the kernel (`QuotientGroup.quotientKerEquivRange`), is finite.
