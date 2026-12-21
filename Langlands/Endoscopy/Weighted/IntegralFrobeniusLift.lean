import Langlands.Endoscopy.Weighted.FiniteIntegralCosets
import Langlands.Endoscopy.Weighted.TranslationFrobenius
import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.GroupScheme.IntegralModel.SemilinearPoints

/-! # Frobenius lifts with a change of model and of orbit representative -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.FiniteIntegralCosets
open GroupScheme GroupScheme.GaloisPointComparison LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {M : IntegralModel 𝒪[F] F G}
  {E : IntermediateField F (SeparableClosure F)} [FiniteDimensional F E] [IsGalois F E]
  [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [ValuativeExtension F E]
  {G' : GroupScheme (Spec (CommRingCat.of E))} {N : IntegralModel 𝒪[E] E G'}
  {e : baseChanged F E G ≅ G'} (d : (M.baseChangeValued E).Iso N e)
  (a : rationalPoints G')

/-- Transport cosets by the model isomorphism, followed by left translation. -/
def transport : rationalPoints (baseChanged F E G) ⧸ (M.baseChangeValued E).integralPoints ≃
    rationalPoints G' ⧸ N.integralPoints :=
  let i : rationalPoints (baseChanged F E G) ≃ rationalPoints G' :=
    ⟨rationalPoints.map e.hom, rationalPoints.map e.inv,
      rationalPoints.map_iso_inv_hom e.symm, rationalPoints.map_iso_inv_hom e⟩
  Quotient.congr (i.trans (Equiv.mulLeft a)) (by
    intro g h
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change g⁻¹ * h ∈ _ ↔
      (a * rationalPoints.map e.hom g)⁻¹ * (a * rationalPoints.map e.hom h) ∈ N.integralPoints
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left, ← map_inv, ← map_mul,
      ← d.map_integralPoints]
    exact (Subgroup.mem_map_iff_mem (rationalPoints.map_iso_injective e)).symm)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E]
  [IsGalois F E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] in
theorem transport_mk (g : rationalPoints (baseChanged F E G)) :
    transport d a g = ↑(a * rationalPoints.map e.hom g) := rfl

variable [IsAffine G.X.left]

/-- Galois action in the translated coordinates. -/
def transportedAction : (E ≃ₐ[F] E) →* Function.End (rationalPoints G' ⧸ N.integralPoints) where
  toFun σ := (transport d a).conj (action M E σ)
  map_one' := by
    rw [map_one]
    funext x
    exact (transport d a).apply_symm_apply x
  map_mul' σ τ := by
    rw [map_mul]
    exact Equiv.conj_comp _ _ _

omit [IsGalois F E] in
theorem act_transport (σ : E ≃ₐ[F] E)
    (x : rationalPoints (baseChanged F E G) ⧸ (M.baseChangeValued E).integralPoints) :
    transportedAction d a σ (transport d a x) = transport d a (action M E σ x) := by
  change transport d a (action M E σ ((transport d a).symm (transport d a x))) = _
  rw [Equiv.symm_apply_apply]

omit [IsGalois F E] in
theorem invariant {A : Type*} (w : rationalPoints G' ⧸ N.integralPoints → A) (σ : E ≃ₐ[F] E)
    (hw : ∀ g, w ↑(a * rationalPoints.map e.hom (rationalConjugate F E G σ g)) =
      w ↑(a * rationalPoints.map e.hom g)) (y) :
    w (transportedAction d a σ y) = w y := by
  obtain ⟨x, rfl⟩ := (transport d a).surjective y
  rw [act_transport]
  induction x using QuotientGroup.induction_on with | _ g =>
  exact hw g

variable {Λ : Type*} [Group Λ]
  {H : Subgroup (rationalPoints G)} {H' : Subgroup (rationalPoints G')}
  {T : Subgroup H} {T' : Subgroup H'}
  (L : TranslationLattice T Λ) (L' : TranslationLattice T' Λ)
  (hl : ∀ l, a * rationalPoints.map e.hom (rationalExtend F E G (L.trans l)) =
    L'.trans l * a)

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [FiniteDimensional F E]
  [IsGalois F E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [IsAffine G.X.left] in
include hl in
private theorem transport_translation (l : Λ)
    (x : rationalPoints (baseChanged F E G) ⧸ (M.baseChangeValued E).integralPoints) :
    transport d a (rationalExtend F E G (L.trans l) • x) = L'.trans l • transport d a x := by
  induction x using QuotientGroup.induction_on with | _ g =>
  change (↑(a * rationalPoints.map e.hom (rationalExtend F E G (L.trans l) * g)) :
      rationalPoints G' ⧸ N.integralPoints) = ↑(L'.trans l * (a * rationalPoints.map e.hom g))
  rw [map_mul, ← mul_assoc, hl, mul_assoc]

omit [IsGalois F E] in
private theorem action_translation (σ : E ≃ₐ[F] E) (t : rationalPoints G)
    (x : rationalPoints (baseChanged F E G) ⧸ (M.baseChangeValued E).integralPoints) :
    action M E σ (rationalExtend F E G t • x) = rationalExtend F E G t • action M E σ x := by
  induction x using QuotientGroup.induction_on with | _ g =>
  have h : rationalConjugate F E G σ (rationalExtend F E G t) = rationalExtend F E G t := by
    apply (baseChangeCoeffEquiv F E G).injective
    rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_rationalExtend,
      GaloisPoint.conjugate_extend]
  change (↑(rationalConjugate F E G σ (rationalExtend F E G t * g)) :
    rationalPoints (baseChanged F E G) ⧸ (M.baseChangeValued E).integralPoints) =
      ↑(rationalExtend F E G t * rationalConjugate F E G σ g)
  rw [map_mul, h]

/-- The Frobenius lift for two compatible translation lattices. The element `a`
transports the extended base point to the chosen representative upstairs. -/
def frobeniusLift (hM : M.IsSmooth)
    (hc : ConnectedSpace ((GroupScheme.baseChange (Spec.algebraMap 𝒪[F] 𝓀[F])).obj M.group).X.left)
    (hE : E ≤ inertiaFixedField F) (σ : E ≃ₐ[F] E) (hσ : ∀ τ, τ ∈ Subgroup.zpowers σ)
    {n : ℕ} (hn : Module.finrank F E = n) :
    L.FrobeniusLift M.integralPoints L' N.integralPoints n where
  σ := transportedAction d a σ
  power := by
    rw [← hn, ← IsGalois.card_aut_eq_finrank, ← map_pow, pow_card_eq_one', map_one]
  commute l y := by
    obtain ⟨x, rfl⟩ := (transport d a).surjective y
    rw [← transport_translation d a L L' hl, act_transport, act_transport, action_translation,
      transport_translation d a L L' hl]
  embed x := transport d a (extend M E x)
  inj := (transport d a).injective.comp (extend_injective M E)
  equivariant l x := by
    rw [← transport_translation d a L L' hl]
    induction x using QuotientGroup.induction_on with | _ g =>
    change transport d a (↑(rationalExtend F E G (L.trans l * g))) =
      transport d a (↑(rationalExtend F E G (L.trans l) * rationalExtend F E G g))
    rw [map_mul]
  fixed x := by rw [act_transport, action_extend]
  onto y hy := by
    obtain ⟨x, rfl⟩ := (transport d a).surjective y
    rw [act_transport, Equiv.apply_eq_iff_eq] at hy
    obtain ⟨z, rfl⟩ := onto M hM hc hE σ hσ x hy
    exact ⟨z, rfl⟩

end Langlands.Endoscopy.Weighted.FiniteIntegralCosets
