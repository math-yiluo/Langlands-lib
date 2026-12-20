import Langlands.Endoscopy.Weighted.TwistedPower
import Langlands.Endoscopy.TwistedSpaceChart
import Langlands.GroupScheme.GaloisPointDescent

/-! # Descent through the central change of origin -/

noncomputable section

open CategoryTheory AlgebraicGeometry SemidirectProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme GroupScheme.GaloisPointComparison

universe u v w

section Power

variable {N C : Type*} [Group N] [Group C] {φ : C →* MulAut N}

private theorem left_pow_mem (x : N ⋊[φ] C) (J : Subgroup N) (hx : x.left ∈ J)
    (hs : ∀ y ∈ J, φ x.right y ∈ J) (n : ℕ) : (x ^ n).left ∈ J := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_left]
    exact J.mul_mem hx (hs _ ih)

private theorem left_pow_error (x : N ⋊[φ] C) (σ : MulAut N) (b : ℕ)
    (he : ∀ y, σ (φ x.right y) = φ x.right (σ y))
    (hz : ∃ z ∈ Subgroup.center N, z ^ b = 1 ∧ σ x.left = x.left * z) (n : ℕ) :
    ∃ z ∈ Subgroup.center N, z ^ b = 1 ∧ σ (x ^ n).left = (x ^ n).left * z := by
  induction n with
  | zero => exact ⟨1, (Subgroup.center N).one_mem, one_pow _, by simp⟩
  | succ n ih =>
    obtain ⟨z, hzc, hzb, hz⟩ := hz
    obtain ⟨c, hcc, hcb, hc⟩ := ih
    have hφ : φ x.right c ∈ Subgroup.center N :=
      Subgroup.map_center_le_center (φ x.right).surjective ⟨c, hcc, rfl⟩
    refine ⟨z * φ x.right c, (Subgroup.center N).mul_mem hzc hφ, ?_, ?_⟩
    · have h : Commute z (φ x.right c) := Subgroup.mem_center_iff.mp hφ z
      rw [h.mul_pow, hzb, ← map_pow, hcb, map_one, one_mul]
    · rw [pow_succ', mul_left, map_mul, hz, he, hc, map_mul, mul_assoc, ← mul_assoc z,
        ← Subgroup.mem_center_iff.mp hzc, mul_assoc, mul_assoc]

private theorem pow_left_fixed (x : N ⋊[φ] C) (σ : MulAut N) (a b : ℕ)
    (he : ∀ y, σ (φ x.right y) = φ x.right (σ y))
    (hz : ∃ z ∈ Subgroup.center N, z ^ b = 1 ∧ σ x.left = x.left * z) :
    σ ((x ^ a).left ^ b) = (x ^ a).left ^ b := by
  obtain ⟨c, hc, hb, h⟩ := left_pow_error x σ b he hz a
  have hcomm : Commute (x ^ a).left c := Subgroup.mem_center_iff.mp hc _
  rw [map_pow, h, hcomm.mul_pow, hb, mul_one]

private theorem pow_eq_inl (x : N ⋊[φ] C) (a b : ℕ) (ha : x.right ^ a = 1) :
    x ^ (a * b) = inl ((x ^ a).left ^ b) := by
  have h : (x ^ a).right = 1 := by
    change rightHom (x ^ a) = 1
    rw [map_pow]
    exact ha
  have hx := inl_left_mul_inr_right (x ^ a)
  rw [h, map_one, mul_one] at hx
  rw [pow_mul, map_pow, hx]

end Power

section Descent

variable {F E : Type u} [Field F] [Field E] [Algebra F E]
  {G : GroupScheme (Spec (CommRingCat.of F))} {C : Type w} [Group C]
  {φ : C →* MulAut (rationalPoints (baseChanged F E G))}
  {X : Type v} {B : TwistedSpace (rationalPoints G) X} {o : X}
  {t : rationalPoints (baseChanged F E G)} {θ : C} {p a b : ℕ}

local notation "e" => rationalExtend F E G
local notation "j" => twistedChart E G φ B o t θ
local notation "i" => chartInclusion E G φ

private theorem chart_left (g : rationalPoints G) (δ : X) : j (B.left g δ) = i g * j δ := by
  have h : (B.chart o).symm (B.left g δ) = g * (B.chart o).symm δ := by
    apply (B.chart o).injective
    rw [Equiv.apply_symm_apply]
    change B.left g δ = B.left (g * _) o
    rw [B.mul_left, show B.left ((B.chart o).symm δ) o = δ from (B.chart o).apply_symm_apply _]
  ext <;> simp [twistedChart, chartInclusion, h, mul_assoc]

private theorem chart_right (h : IsPinnedChart E G φ B o t θ p a b)
    (δ : X) (g : rationalPoints G) : j (B.right δ g) = j δ * i g := by
  have hδ : (B.chart o).symm (B.right δ g) = (B.chart o).symm δ * B.ad o g := by
    apply (B.chart o).injective
    rw [Equiv.apply_symm_apply]
    change B.right δ g = B.left (_ * _) o
    rw [B.mul_left, ← B.right_eq_left_ad, ← B.commute,
      show B.left ((B.chart o).symm δ) o = δ from (B.chart o).apply_symm_apply _]
  ext <;> simp [twistedChart, chartInclusion, hδ, h.action, mul_assoc]

private theorem chart_error (h : IsPinnedChart E G φ B o t θ p a b)
    (δ : X) (σ : E ≃ₐ[F] E) :
    ∃ z ∈ Subgroup.center _, z ^ b = 1 ∧ rationalConjugate F E G σ (j δ).left = (j δ).left * z := by
  let z := rationalConjugate F E G σ t * t⁻¹
  obtain ⟨hc, hb⟩ := h.cocycle σ
  have hz : rationalConjugate F E G σ t = z * t := (inv_mul_cancel_right _ _).symm
  have hg (g : rationalPoints G) : rationalConjugate F E G σ (e g) = e g := by
    apply (baseChangeCoeffEquiv F E G).injective
    simp
  refine ⟨z⁻¹, (Subgroup.center _).inv_mem hc, ?_, ?_⟩
  · rw [inv_pow, show z ^ b = 1 from hb, inv_one]
  · change rationalConjugate F E G σ (e _ * t⁻¹) = e _ * t⁻¹ * z⁻¹
    rw [map_mul, hg, map_inv, hz, mul_inv_rev, mul_assoc]

variable [FiniteDimensional F E] [IsGalois F E] [IsAffineHom G.X.hom]

private theorem descend_fixed (x : rationalPoints (baseChanged F E G))
    (hx : ∀ σ : E ≃ₐ[F] E, rationalConjugate F E G σ x = x) : ∃ g, e g = x := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨g, hg⟩ := (GaloisPoint.mem_range_extend_iff F E G (baseChangeCoeffEquiv F E G x)).mpr
    (fun σ => by rw [← baseChangeCoeffEquiv_rationalConjugate, hx σ])
  refine ⟨(rationalCoeffEquiv F G).symm g, (baseChangeCoeffEquiv F E G).injective ?_⟩
  rw [baseChangeCoeffEquiv_rationalExtend, MulEquiv.apply_symm_apply, hg]

private theorem chart_power (h : IsPinnedChart E G φ B o t θ p a b)
    (δ : X) (J : Subgroup (rationalPoints (baseChanged F E G))) (ht : t ∈ J)
    (hs : ∀ y ∈ J, φ θ y ∈ J) (hg : e ((B.chart o).symm δ) ∈ J) :
    j δ ^ (a * b) ∈ (J.comap e).map i := by
  obtain ⟨g, he⟩ := descend_fixed ((j δ ^ a).left ^ b) (fun σ =>
    pow_left_fixed (j δ) _ _ _ (h.equivariant σ) (chart_error h δ σ))
  refine ⟨g, ?_, ?_⟩
  · change e g ∈ J
    rw [he]
    exact J.pow_mem (left_pow_mem (j δ) J (J.mul_mem hg (J.inv_mem ht)) hs _) _
  · change inl (e g) = _
    rw [he, pow_eq_inl (j δ) a b h.component.2.2]

end Descent

theorem twistedPower : TwistedPowerStatement.{u,v,w} := by
  intro F E _ _ _ _ _ G _ C _ φ X B o t θ p a b h
  refine ⟨chart_left, chart_right h, ?_, chart_power h⟩
  intro δ
  obtain ⟨g, _, hg⟩ := chart_power h δ ⊤ (by trivial) (by intros; trivial) (by trivial)
  exact ⟨a * b, Nat.mul_pos h.component.1 h.exponent.1,
    h.component.2.1.mul_right h.exponent.2, g, hg⟩

end Langlands.Endoscopy.Weighted
