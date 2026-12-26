# Descent of the roots-of-unity action to a Frobenius form

Module `Langlands.Endoscopy.Weighted.FacetFrobeniusActionProof`.

This module proves `Langlands.Endoscopy.Weighted.Facet.FrobeniusActionStatement`, stated in
`Langlands.Endoscopy.Weighted.FacetFrobeniusDescent`, as the theorem
`Langlands.Endoscopy.Weighted.Facet.frobeniusAction`. The statement says that for a
geometric cyclic grading `Γ` over a finite field `k` and a Frobenius form `E` of `Γ`,
there is an `E.Action`. That is an action of `μ_m` on the form `E.G` over `k`,
together with its full fixed group, that descends the action of `μ_m` on `Γ.S.G`
through `θ = Γ.θ`, and its fixed group, along `E.ψ : (E.G)_kbar ≅ (Γ.S.G)_kbar`.

## Proof

Write `kbar` for the algebraic closure of `k`, `q` for the number of elements of `k`,
`F` for the arithmetic Frobenius `x ↦ x ^ q` of `kbar` acting on `kbar`-points, and
`ψ = E.ψ`.

*The transported automorphism.* `transportedAut E = ψ⁻¹ ∘ θ ∘ ψ`, as an automorphism of
`(E.G)_kbar` (Mathlib's `Aut.autMulEquivOfIso` applied to `ψ⁻¹`). This is a group
isomorphism of automorphism groups. So `transportedAut_pow` gives
`(ψ⁻¹ θ ψ) ^ n = ψ⁻¹ θ ^ n ψ`, and `transportedAut_order` gives order dividing `m`, from
`Γ.order`. `transportedAut_hom` records that its underlying morphism is
`ψ.hom ≫ θ.hom ≫ ψ.inv`.

*Points.* On `kbar`-points, `ψ` is a bijection (`onPoints_inv_hom`, `onPoints_hom_inv`,
`onPoints_hom_injective`). `onPoints_transportedAut_pow`:
`ψ((ψ⁻¹ θ ψ) ^ n x) = θ ^ n (ψ x)`.

*Frobenius.* The arithmetic Frobenius of the Library (`arithmeticFrobenius k`, which
uses `Fintype.ofFinite`) agrees with `FrobeniusTensorDescent.frobenius k kbar` for every
`Fintype` instance on `k` (`arithmeticFrobenius_eq`). Its action on points
(`GaloisPoint.coefficientAction`) is `Lie.affineMap` along it
(`arithmeticFrobenius_smul`).

*The Frobenius relation* (`frobeniusRelation`): `F ∘ (ψ⁻¹ θ ψ) = (ψ⁻¹ θ ψ) ^ q ∘ F` on
`kbar`-points of `E.G`, which is
`FrobeniusRootsAction.FrobeniusRelation (transportedAut E)`. Write `Φ` for the twisted
Frobenius `y ↦ Γ.twistPoints (F y)` on points of `Γ.S.G`. The form's field
`E.frobenius` says `ψ ∘ F = Φ ∘ ψ`. The grading's field `Γ.frobeniusPoints` says
`Φ ∘ θ = θ ^ q ∘ Φ`. Since `ψ` is injective, it suffices to prove the relation after
applying `ψ`:

`ψ(F(ψ⁻¹θψ x)) = Φ(ψ(ψ⁻¹θψ x)) = Φ(θ(ψ x)) = θ^q(Φ(ψ x)) = θ^q(ψ(F x)) = ψ((ψ⁻¹θψ)^q(F x))`.

`Γ.frobeniusPoints` is stated with `Nat.card k`, which equals `Fintype.card k`.

*Conclusion* (`frobeniusAction`). Fix the instance `Fintype.ofFinite k`. The form
`E.G` is affine (`E.affine`) and smooth (`E.reductive.smooth`). `Γ.ζ` is a primitive
`Γ.m`-th root of unity (`Γ.primitive`). The theorem
`FrobeniusRootsAction.exists_action`, in
`Langlands.Endoscopy.Weighted.FrobeniusRootsAction`, applies to `ψ⁻¹ θ ψ`. It gives an
action `a` of `μ_m` on `E.G` over `k` with
`(GradedNilpotent.rootTwist a Γ.ζ _).hom = ψ.hom ≫ θ.hom ≫ ψ.inv`. The theorem
`GeometricGrading.Form.nonempty_action_of_rootTwist`, in
`Langlands.Endoscopy.Weighted.FacetFrobeniusActionTransport`, turns such an action into
an `E.Action`. It supplies the fixed group and its comparison with `Γ.C`.

## Dependencies

- `Langlands.Endoscopy.Weighted.FrobeniusRootsAction` (with
  `Langlands.GroupScheme.FrobeniusTensorDescent`,
  `Langlands.GroupScheme.FrobeniusPointRelation`, `Langlands.GroupScheme.RootIdempotents`,
  `Langlands.GroupScheme.IdempotentMix` and `Langlands.GroupScheme.AffinePointAction`):
  the construction of an action of `μ_m` from an automorphism that satisfies the
  Frobenius relation.
- `Langlands.Endoscopy.Weighted.FacetFrobeniusActionTransport`: the passage from an
  action with the right `θ_ζ` to an `E.Action`.

The theorem uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
