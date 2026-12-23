import Langlands.Endoscopy.Rigid.InnerTwistStatement

/-! # `inv(δ, δ̇')` is well defined (Kaletha 2016, §5.1) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

section Invariant

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]
  {W : UExtension F K} {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G}

/-- The value of `invariantCocycle` at `w`, as an element of `G(K)`, is `g⁻¹ z(w) w(g)`. -/
theorem invariantCocycle_apply (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {t : RigidInnerTwist W G z} {δ : RationalPoint K G} (d : StableConjugate t δ)
    (w : W.carrier) :
    ((invariantCocycle hz hsurj d).val.val w).val =
      d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj :=
  rfl

/-- For an isomorphism `(f, g₀) : (ψ₁, z₁) → (ψ₂, z₂)` with `f(δ'₁) = δ'₂`, the element
`g₀ g₁ δ g₁⁻¹ g₀⁻¹` equals `g₂ δ g₂⁻¹`: both have image `δ'₂` under `ψ₂`. -/
theorem StableConjugate.conj_conj_eq {t₁ t₂ : RigidInnerTwist W G z}
    (e : RigidInnerTwist.Iso t₁ t₂) {δ : RationalPoint K G}
    (d₁ : StableConjugate t₁ δ) (d₂ : StableConjugate t₂ δ)
    (h : t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) d₁.point = d₂.point) :
    e.element * (d₁.conj * δ.val * d₁.conj⁻¹) * e.element⁻¹ = d₂.conj * δ.val * d₂.conj⁻¹ := by
  apply (isoPoints t₂.iso).injective
  rw [e.comm, d₁.conj_eq, h, d₂.conj_eq]

/-- Under the same hypotheses, `s⁻¹ = g₁⁻¹ g₀⁻¹ g₂` centralizes `δ`, where
`s = g₂⁻¹ g₀ g₁`. -/
theorem StableConjugate.transition_mem {t₁ t₂ : RigidInnerTwist W G z}
    (e : RigidInnerTwist.Iso t₁ t₂) {δ : RationalPoint K G}
    (d₁ : StableConjugate t₁ δ) (d₂ : StableConjugate t₂ δ)
    (h : t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) d₁.point = d₂.point) :
    d₁.conj⁻¹ * e.element⁻¹ * d₂.conj ∈ pointCentralizer δ.val := by
  have hc := StableConjugate.conj_conj_eq e d₁ d₂ h
  have key : (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj) * δ.val *
      (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj)⁻¹ = δ.val := by
    calc (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj) * δ.val * (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj)⁻¹ =
        d₁.conj⁻¹ * e.element⁻¹ * (d₂.conj * δ.val * d₂.conj⁻¹) * e.element * d₁.conj := by
          group
      _ = d₁.conj⁻¹ * e.element⁻¹ * (e.element * (d₁.conj * δ.val * d₁.conj⁻¹) *
          e.element⁻¹) * e.element * d₁.conj := by rw [hc]
      _ = δ.val := by group
  rw [pointCentralizer, Subgroup.mem_centralizer_iff]
  intro x hx
  rw [Set.mem_singleton_iff] at hx
  subst hx
  calc δ.val * (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj) =
      ((d₁.conj⁻¹ * e.element⁻¹ * d₂.conj) * δ.val * (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj)⁻¹) *
        (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj) := by rw [key]
    _ = (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj) * δ.val := by group

/-- Kaletha §5.1: an isomorphism `(f, g₀)` of rigid inner twists with `f(δ'₁) = δ'₂` carries
the invariant cocycle of `δ̇'₁` to a cohomologous one: `c₂(w) = s c₁(w) w(s)⁻¹` for
`s = g₂⁻¹ g₀ g₁`, which centralizes `δ`. -/
theorem invariant_eq_of_iso (hz : IsCentral z)
    (hsurj : ∀ i : Level F K, Function.Surjective (levelProj (F := F) (K := K) i))
    {t₁ t₂ : RigidInnerTwist W G z} (e : RigidInnerTwist.Iso t₁ t₂) {δ : RationalPoint K G}
    (d₁ : StableConjugate t₁ δ) (d₂ : StableConjugate t₂ δ)
    (h : t₁.target.affinePointsTarget e.hom.hom (CommAlgCat.of F K) d₁.point = d₂.point) :
    invariant hz hsurj d₁ = invariant hz hsurj d₂ := by
  refine Quotient.sound ⟨⟨_, StableConjugate.transition_mem e d₁ d₂ h⟩, fun w => Subtype.ext ?_⟩
  change ((invariantCocycle hz hsurj d₂).val.val w).val =
    (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj)⁻¹ * ((invariantCocycle hz hsurj d₁).val.val w).val *
      W.proj w • (d₁.conj⁻¹ * e.element⁻¹ * d₂.conj)
  rw [invariantCocycle_apply, invariantCocycle_apply, e.cocycle_eq]
  simp only [smul_mul', smul_inv']
  group

end Invariant

/-- **Kaletha 2016, §5.1.** `inv(δ, δ̇')` depends neither on the choice of `g` with
`ψ(g δ g⁻¹) = δ'` nor on `δ̇'` within its isomorphism class in `𝒞_Z(δ)`. -/
theorem invariantWellDefined : InvariantWellDefinedStatement.{u} := by
  intro F K _ _ _ _ _ W G Z z hz hsurj δ t₁ t₂ e d₁ d₂ h
  exact invariant_eq_of_iso hz hsurj e d₁ d₂ h

end Langlands.Endoscopy.Rigid
