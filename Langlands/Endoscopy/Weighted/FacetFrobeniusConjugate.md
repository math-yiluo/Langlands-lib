# Galois conjugates of pinned automorphisms of a split group

This module collects facts about the Galois conjugate `descentConjugate` of homomorphisms of
base-changed groups (defined in `Langlands.GroupScheme.Descent.GaloisConjugateDifferential`).
They are used for the twisted Frobenius descent in
`Langlands.Endoscopy.Weighted.FacetFrobeniusFormProof`. All declarations are in the namespace
`Langlands.GroupScheme`.

## Conjugation as a Galois action

Let `E / k` be a field extension and `G` a group over `k`. For `σ ∈ Aut_k(E)` the conjugate by
`Spec σ` of a homomorphism `f : G_E ⟶ G_E` is `descentConjugate (algebraBaseMap k E)
(galoisBaseMap k E σ) _ f`. This is definitionally `Descent.pullHom (Spec σ) _ _ f`.

- `pullHom_id_base`: pulling back along the identity of the base is the identity. The proof
  evaluates both sides on the canonical point of the pullback with `Descent.pullHom_eval`.
- `descentConjugate_one`: conjugation by `1` is the identity. It follows from
  `galoisBaseMap_one` and `pullHom_id_base`.
- `descentConjugate_mul`: conjugation by `σ * τ` is conjugation by `τ` followed by conjugation
  by `σ`. It follows from `galoisBaseMap_mul` (`Spec (σ τ) = Spec σ ≫ Spec τ`) and
  `Descent.pullHom_pullHom`.
- `descentConjugateIso` is the conjugate of an isomorphism, as an isomorphism.
- `galoisAutAction : (E ≃ₐ[k] E) →* MulAut (Aut G_E)` is conjugation on automorphisms.
  Multiplicativity in the automorphism comes from `descentConjugate_comp`. Multiplicativity in
  `σ`, and bijectivity, come from `descentConjugate_mul` and `descentConjugate_one`.
  `galoisAutAction_hom` records the underlying morphism.

## Conjugates of pinned automorphisms

- `SplitPinning.exists_innerIso_of_fixes_torus`: over an algebraically closed field, an
  automorphism of a group with a split pinning that is the identity on the torus of the pinning
  is the inner automorphism of a rational point. The proof is the argument of the private
  theorem `inner_of_fixes_torus` in `Langlands.Endoscopy.Weighted.DiagramPinnedAlignmentProof`.
  `SplitPinning.exists_eq_rootScalingIso` writes the automorphism as a root scaling. A rational
  lift of the scaling point through the surjection `rootScalingProjection` from the torus gives
  the conjugating point.
- `GaloisPinningData.exists_descentConjugate_basedRootDatumAutLift`: let `d` be Galois pinning
  data for `G` over an algebraically closed `E`, so the torus of the pinning is defined over
  `k`. Suppose `σ` acts trivially on the root datum (`d.galoisAction σ = 1`). Then for every
  based root datum automorphism `e`, the conjugate by `σ` of the pinned lift `ϑ` of `e` is
  `Ad(z) ≫ ϑ` for a rational point `z`.

  Proof. The Galois action on the root datum is the Galois representation on characters, so
  `σ` fixes every character of the torus. Hence `galoisHomTransport σ τ = τ` for the torus lift
  `τ` of `e`: compare both on characters with `galoisHomTransport_comp`, and conclude with
  `IsSplitTorus.hom_ext_of_characters`. The inclusion of the torus is the base change of a
  homomorphism over `k`, so `descentConjugate_baseChange` and the square
  `basedRootDatumAutLift_square` show that the conjugate of `ϑ`, followed by `ϑ⁻¹`, fixes the
  torus. `SplitPinning.exists_innerIso_of_fixes_torus` then gives `z`.
