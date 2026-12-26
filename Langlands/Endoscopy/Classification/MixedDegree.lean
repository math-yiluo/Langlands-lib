import Langlands.Endoscopy.Classification.SmallSpectrum
import Langlands.Endoscopy.Classification.LocalFactorsProof
import Langlands.Endoscopy.Classification.GeneralStep
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! # The least standard degree of a mixed parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u v w i g r o a

namespace CubicPair
open Matrix.SpecialLinearGroup

/-- The Weyl representative that interchanges the two weight lines. -/
def reflection : SL₂ := ⟨!![0,-1; 1,0], by simp [Matrix.det_fin_two]⟩

theorem invert (z : ℂ) (hz : z ≠ 0) :
    diag2 z hz * reflection = reflection * (diag2 z hz)⁻¹ := by
  rw [diag2_inv]
  apply Subtype.ext
  rw [coe_mul, coe_mul, diag2_coe', diag2_coe']
  ext i j
  fin_cases i <;> fin_cases j <;> simp [reflection, Matrix.mul_apply, Fin.sum_univ_two]

theorem order_three (z : ℂ) (hz : z ≠ 0) (hc : z ^ 3 = 1) : (diag2 z hz) ^ 3 = 1 := by
  apply Subtype.ext
  rw [coe_pow, diag2_coe, Matrix.diagonal_pow, coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inv_pow, hc]

theorem lower (c : ℂ) :
    transvection one_ne_zero c * reflection = reflection * transvection zero_ne_one (-c) := by
  apply Subtype.ext
  rw [coe_mul, coe_mul, transvection_coe, transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [reflection, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.single_apply]

/-- Centralizing the image of one regular diagonal element forces triviality. -/
theorem trivial_of_central {H : Type*} [Group H] (ρ : SL₂ →* H) (z : ℂ) (hz : z ≠ 0)
    (hne : z ^ 2 ≠ 1) (h : ∀ a, Commute (ρ (diag2 z hz)) (ρ a)) (g : SL₂) : ρ g = 1 := by
  have up (c : ℂ) : ρ (transvection zero_ne_one c) = 1 := by
    rw [← Matrix.commutator_diag2_transvection z hz (c / (z ^ 2 - 1)) c
      (div_mul_cancel₀ c (sub_ne_zero_of_ne hne)).symm, map_commutatorElement]
    exact (h _).commutator_eq
  have down (c : ℂ) : ρ (transvection one_ne_zero c) = 1 := by
    have e := congrArg ρ (lower c)
    rw [map_mul, map_mul, up, mul_one] at e
    exact mul_right_cancel (e.trans (one_mul _).symm)
  refine Matrix.SL2.transvection_induction (fun k => ρ k = 1) ?_ ?_ g
  · intro i j hij c
    fin_cases i <;> fin_cases j <;> first | contradiction | exact up c | exact down c
  · intro a b ha hb
    rw [map_mul,ha,hb,one_mul]

/-- In dimensions at most three, two commuting actions cannot both be nontrivial. -/
theorem dichotomy {n : ℕ} (hd : n ≤ 3) (ρ σ : SL₂ →* ComplexGL n)
    (comm : ∀ g h, Commute (ρ g) (σ h)) : (∀ g, ρ g = 1) ∨ (∀ h, σ h = 1) := by
  obtain ⟨z,hz⟩ : ∃ z : ℂ, IsPrimitiveRoot z 3 :=
    ⟨_, Complex.isPrimitiveRoot_exp 3 (by decide)⟩
  have hn := hz.ne_zero (by decide)
  have hs : z ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  let t := diag2 z hn
  by_cases ht : ρ t = 1
  · exact Or.inl (trivial_of_central ρ z hn hs (fun a => by
      change Commute (ρ t) (ρ a)
      rw [ht]
      exact Commute.one_left _))
  right
  let V := Fin n → ℂ
  let e : ComplexGL n ≃* LinearMap.GeneralLinearGroup ℂ V := Matrix.GeneralLinearGroup.toLin
  let f := e.toMonoidHom.comp ρ
  have tc : t ^ 3 = 1 := order_three z hn hz.pow_eq_one
  have ti : t⁻¹ = t ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ',tc])
  have tw : t * reflection = reflection * t ^ 2 := (invert z hn).trans (congrArg _ ti)
  have p : CubicPair (f t).val (f reflection).val := by
    constructor
    · rw [← Units.val_pow_eq_pow_val, ← map_pow, tc, map_one, Units.val_one]
    · intro h
      apply ht
      apply e.injective
      rw [map_one]
      exact Units.ext h
    · exact (f reflection).toLinearEquiv.injective
    · rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, ← Units.val_mul, ← map_pow,
        ← map_mul, ← map_mul, tw]
  have dim : Module.finrank ℂ V ≤ 3 := by simpa [V] using hd
  have c (a : SL₂) : Commute (f t).val (e (σ a)).val :=
    congrArg Units.val ((comm t a).map e).eq
  apply trivial_of_central σ z hn hs
  intro a
  change Commute (σ t) (σ a)
  change σ t * σ a = σ a * σ t
  apply e.injective
  rw [map_mul, map_mul]
  exact Units.ext (p.centralizer dim (c t) (c a)).eq

end CubicPair

variable {W : Type u} [Group W] [TopologicalSpace W] {G : Index (Quadratic W)}

namespace Index

/-- The mixed branch is absent in all families through standard degree three. -/
theorem pure_of_le_three (hd : G.degree ≤ 3) (ψ : G.Param) : G.Tempered ψ ∨ G.CoTempered ψ := by
  obtain ⟨ρ,he,_⟩ := ψ.property
  let A : SL₂ →* ComplexGL G.degree := ρ.val.comp (MonoidHom.inr _ _)
  let D : SL₂ →* ComplexGL G.degree := ρ.val.comp ((MonoidHom.inl _ _).comp (MonoidHom.inr _ _))
  have comm (a d : SL₂) : Commute (A a) (D d) := by
    change ρ.val (1,a) * ρ.val ((1,d),1) = ρ.val ((1,d),1) * ρ.val (1,a)
    rw [← map_mul, ← map_mul]
    simp
  rcases CubicPair.dichotomy hd A D comm with ha | hd
  · exact Or.inl ⟨ρ,he,ha⟩
  · exact Or.inr ((G.coTempered_iff_deligne ψ ρ he).mpr hd)

/-- Standard degrees at which neither purity condition holds for some parameter. -/
def mixedDegrees (W : Type u) [Group W] [TopologicalSpace W] : Set ℕ :=
  {n | ∃ H : Index (Quadratic W), H.degree = n ∧ ∃ ψ, ¬ H.Tempered ψ ∧ ¬ H.CoTempered ψ}

theorem least_mixed_degree (W : Type u) [Group W] [TopologicalSpace W] :
    IsLeast (mixedDegrees W) 4 := by
  refine ⟨⟨oddSO 2,rfl,mixedPlane W,mixedPlane_not_tempered W,mixedPlane_not_coTempered W⟩, ?_⟩
  rintro n ⟨H,rfl,ψ,ht,hc⟩
  by_contra! h
  exact (pure_of_le_three (by omega : H.degree ≤ 3) ψ).elim ht hc

end Index

theorem LocalSystem.mixedInput_of_le_three (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (C : Comparisons W) (hd : G.degree ≤ 3) : L.MixedInput C G := by
  intro _ _ _ _ ψ ht hc
  exact ((Index.pure_of_le_three hd ψ).elim ht hc).elim

end Langlands.Endoscopy.Classification
