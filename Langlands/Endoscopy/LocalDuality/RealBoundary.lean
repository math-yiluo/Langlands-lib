import Langlands.Endoscopy.LocalDuality.RealQuadraticPairing
import Langlands.Endoscopy.LocalDuality.QuadraticInvolution
import Langlands.Endoscopy.LocalDuality.QuadraticCharacter
import Langlands.Endoscopy.LocalDuality.NormBoundaryProof
import Mathlib.RingTheory.Complex

/-! # Signs and cyclic representatives of the real quadratic norm boundary -/

noncomputable section

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme TwistedConjugacy
open GroupScheme.TorusPointsTensorGalois Multiplicative
open scoped _root_.CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

local instance : IsAlgClosure ℝ ℂ := ⟨inferInstance, Algebra.IsAlgebraic.of_finite ℝ ℂ⟩

variable (E : Type) [Field E] [Algebra ℝ E] [FiniteDimensional ℝ E]
  (h₂ : Module.finrank ℝ E = 2) (τ : E →ₐ[ℝ] ℂ)

local notation "T" => WeilGm.normOneCommGroupScheme (CommRingCat.of ℝ) E
local notation "Y" => cocharacterLattice (baseChanged ℝ ℂ T)
local notation "coord" => quadraticCoordinate ℝ E ℂ h₂ τ
local notation "κ" => quadraticKappa ℝ E ℂ h₂ τ
local notation "pt" => normOneCoordinate ℝ E ℂ τ
local notation "δ" => quadraticBoundaryCocycle ℝ E ℂ h₂ τ

include h₂ in
private theorem bijective_real_embedding : Function.Bijective τ :=
  ⟨τ.injective, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := τ.toLinearMap) (h₂.trans Complex.finrank_real_complex.symm)).mp τ.injective⟩

include h₂ in
theorem real_conj_embedding_ne : Complex.conjAe.symm.toAlgHom.comp τ ≠ τ := by
  intro h
  obtain ⟨a, ha⟩ := (bijective_real_embedding E h₂ τ).2 Complex.I
  have he : starRingEnd ℂ (τ a) = τ a := DFunLike.congr_fun h a
  rw [ha, Complex.conj_I] at he
  exact Complex.I_ne_zero (by linear_combination -he / 2)

include h₂ τ in
theorem real_norm_mem (t : ℝˣ) :
    t ∈ (Units.map (Algebra.norm ℝ (S := E))).range ↔ 0 < (t : ℝ) := by
  constructor
  · rintro ⟨w, rfl⟩
    let e := AlgEquiv.ofBijective τ (bijective_real_embedding E h₂ τ)
    rw [Units.coe_map, ← Algebra.norm_eq_of_algEquiv e, Algebra.norm_complex_apply]
    exact Complex.normSq_pos.mpr ((map_ne_zero e).mpr w.ne_zero)
  · intro ht
    obtain ⟨a, ha⟩ := Real.isSquare_iff.mpr ht.le
    have ha' : a ≠ 0 := fun he => t.ne_zero (by simp [ha, he])
    refine ⟨Units.mk0 (algebraMap ℝ E a) ((map_ne_zero _).mpr ha'), Units.ext ?_⟩
    rw [Units.coe_map, Units.val_mk0, Algebra.norm_algebraMap, h₂, sq, ← ha]

include h₂ τ in
theorem real_normBoundary_iff {t : ℝˣ} {c : NormOneH1 ℝ E ℂ}
    (hc : IsNormBoundary ℝ E ℂ t c) (s : ℝˣ) :
    IsNormBoundary ℝ E ℂ s c ↔ (0 < (t : ℝ) ↔ 0 < (s : ℝ)) := by
  let := (T).comm
  obtain ⟨e, he, -⟩ := normBoundary ℝ E ℂ
  rw [← he, ← (he t c).mpr hc, e.injective.eq_iff, QuotientGroup.eq_iff_div_mem,
    real_norm_mem E h₂ τ, Units.val_div_eq_div_val, div_pos_iff]
  rcases lt_or_gt_of_ne t.ne_zero with ht | ht <;>
    rcases lt_or_gt_of_ne s.ne_zero with hs | hs <;> simp [ht, hs, ht.not_gt, hs.not_gt]

private theorem real_galois_cases (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = Complex.conjAe := by
  rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
  · exact Or.inl (DFunLike.ext _ _ fun x => DFunLike.congr_fun h x)
  · exact Or.inr (DFunLike.ext _ _ fun x => DFunLike.congr_fun h x)

private theorem cocycle_one {Γ A : Type*} [Group Γ] [Group A] [MulDistribMulAction Γ A]
    (z : Cocycle Γ A) : z.val 1 = 1 := by
  have h := z.property 1 1
  rw [one_mul, one_smul] at h
  exact mul_eq_left.mp h.symm

/-- The chosen coordinate of the connecting cocycle at complex conjugation. -/
theorem real_boundary_coordinate (t : ℝˣ) :
    (pt) (((δ) t).val Complex.conjAe) = Units.map (algebraMap ℝ ℂ).toMonoidHom t := by
  have he := quadraticBoundaryCocycle_coordinate ℝ E ℂ h₂ τ t Complex.conjAe
  rw [ite_eq_right (real_conj_embedding_ne E h₂ τ)] at he
  exact he

include h₂ in
/-- A single coordinate at complex conjugation determines the entire cocycle. -/
theorem real_boundary_of_coordinate {c : NormOneH1 ℝ E ℂ}
    (z : Cocycle (ℂ ≃ₐ[ℝ] ℂ) (affinePoints (T).toGrp (CommAlgCat.of ℝ ℂ)))
    (hz : Quotient.mk _ z = c.val) (s : ℝˣ)
    (hs : (pt) (z.val Complex.conjAe) = Units.map (algebraMap ℝ ℂ).toMonoidHom s) :
    IsNormBoundary ℝ E ℂ s c := by
  have he : z = (δ) s := by
    apply Subtype.ext
    funext σ
    rcases real_galois_cases σ with rfl | rfl
    · rw [cocycle_one, cocycle_one]
    · exact normOneCoordinate_injective ℝ E ℂ h₂ τ
        (hs.trans (real_boundary_coordinate E h₂ τ s).symm)
  rw [he] at hz
  have h : quadraticBoundaryClass ℝ E ℂ h₂ τ s = c := Subtype.ext hz
  rw [← h]
  exact quadraticBoundaryClass_spec ℝ E ℂ h₂ τ s

/-- An anti-invariant cocharacter for the sign representative of the norm coset of `t`. -/
def realBoundaryCocharacter (t : ℝˣ) : Y :=
  (coord).symm (if 0 < (t : ℝ) then 0 else 1)

private theorem sign_map (P : Prop) [Decidable P] :
    Units.map (algebraMap ℝ ℂ).toMonoidHom (if P then 1 else -1) =
      (if P then 1 else -1) := by
  apply Units.ext
  split <;> simp

/-- The real Tate pairing at the nontrivial fixed point on any norm boundary. -/
theorem hasRealNormValue_iff_sign {t : ℝˣ} {c : NormOneH1 ℝ E ℂ}
    (hc : IsNormBoundary ℝ E ℂ t c) (v : ℂˣ) :
    HasRealNormValue E (κ) c v ↔ v = if 0 < (t : ℝ) then 1 else -1 := by
  constructor
  · rintro ⟨x, -, rfl, z, -, hz, hx⟩
    let P := Even ((coord) x)
    let s : ℝˣ := if P then 1 else -1
    have hs : (pt) (z.val Complex.conjAe) = Units.map (algebraMap ℝ ℂ).toMonoidHom s := by
      rw [hx, normOneCoordinate_neg_one ℝ E ℂ h₂ τ, neg_one_zpow_eq_ite]
      exact (sign_map P).symm
    have he := (real_normBoundary_iff E h₂ τ hc s).mp
      (real_boundary_of_coordinate E h₂ τ z hz s hs)
    have hp : 0 < (s : ℝ) ↔ P := by
      unfold s
      split <;> norm_num <;> assumption
    rw [quadraticKappa_apply, neg_one_zpow_eq_ite]
    exact if_congr (he.trans hp).symm rfl rfl
  · rintro rfl
    let s : ℝˣ := if 0 < (t : ℝ) then 1 else -1
    have hs : IsNormBoundary ℝ E ℂ s c := by
      apply (real_normBoundary_iff E h₂ τ hc s).mpr
      unfold s
      split <;> norm_num <;> linarith
    have he : quadraticBoundaryClass ℝ E ℂ h₂ τ s = c := by
      obtain ⟨e, h, -⟩ := normBoundary ℝ E ℂ
      exact ((h s _).mpr (quadraticBoundaryClass_spec ℝ E ℂ h₂ τ s)).symm.trans
        ((h s c).mpr hs)
    let x := realBoundaryCocharacter E h₂ τ t
    have hx : (κ).val (ofAdd x) = if 0 < (t : ℝ) then 1 else -1 := by
      unfold x realBoundaryCocharacter
      rw [quadraticKappa_apply, AddEquiv.apply_symm_apply]
      split <;> simp
    refine ⟨x, ?_, hx, (δ) s, quadraticBoundaryCocycle_lc ℝ E ℂ h₂ τ s,
      congrArg Subtype.val he, ?_⟩
    · rw [quadratic_cocharacter_action ℝ E ℂ h₂ τ, ite_eq_right (real_conj_embedding_ne E h₂ τ)]
    · apply normOneCoordinate_injective ℝ E ℂ h₂ τ
      rw [real_boundary_coordinate, normOneCoordinate_neg_one ℝ E ℂ h₂ τ,
        ← quadraticKappa_apply, hx]
      exact sign_map _

end Langlands.Endoscopy.LocalDuality
