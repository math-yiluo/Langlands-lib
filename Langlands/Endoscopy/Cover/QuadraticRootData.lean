import Langlands.Endoscopy.Cover.EndoscopicSL2Weil
import Langlands.Endoscopy.TransferFactor.SL2
import Langlands.Endoscopy.EllipticSL2.QuadraticADatum

/-! # Field-side root data for the quadratic Weil model -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover.EndoscopicSL2

open EllipticSL2 TransferFactor Multiplicative Langlands.LocalClassField
open scoped Classical QuadraticAlgebra

variable {F : Type} [Field F] (d : F) [Fact (¬ IsSquare d)]

/-- Conjugation in the eigenvalue field. -/
def conjugation : Extension d ≃ₐ[F] Extension d where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' := star_mul'
  map_add' := star_add
  commutes' t := by ext <;> simp

omit [Fact (¬ IsSquare d)] in
theorem conjugation_omega : conjugation d ω = -ω := by
  change star (ω : Extension d) = -ω
  ext <;> simp

theorem aut_cases (σ : Extension d ≃ₐ[F] Extension d) :
    σ = 1 ∨ σ = conjugation d := by
  have hs : σ ω ^ 2 = (ω : Extension d) ^ 2 :=
    (eval_omega_sq σ.toAlgHom).trans (eval_omega_sq (AlgHom.id F (Extension d))).symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with he | he
  · left
    have h : σ.toAlgHom = AlgHom.id F (Extension d) := QuadraticAlgebra.algHom_ext he
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x
  · right
    have h : σ.toAlgHom = (conjugation d).toAlgHom :=
      QuadraticAlgebra.algHom_ext (he.trans (conjugation_omega d).symm)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun h x

variable [CharZero F]

omit [Fact (¬ IsSquare d)] in
theorem conjugation_ne : conjugation d ≠ 1 := by
  intro h
  have he := conjugation_omega d
  rw [h, AlgEquiv.one_apply] at he
  have hi := congrArg QuadraticAlgebra.im he
  norm_num at hi

/-- The sign coordinate on the Galois group, written in the direction from parity. -/
def signIso : ℤˣ ≃* (Extension d ≃ₐ[F] Extension d) :=
  MulEquiv.ofBijective
    (show ℤˣ →* (Extension d ≃ₐ[F] Extension d) from
      { toFun := fun i => if i = 1 then 1 else conjugation d
        map_one' := by simp
        map_mul' := by
          have he : conjugation d * conjugation d = 1 := by
            exact AlgEquiv.ext fun x => star_star x
          intro i j
          rcases Int.units_eq_one_or i with rfl | rfl <;>
            rcases Int.units_eq_one_or j with rfl | rfl <;> simp [he] })
    (by
      constructor
      · intro i j h
        rcases Int.units_eq_one_or i with rfl | rfl <;>
          rcases Int.units_eq_one_or j with rfl | rfl <;>
            simp [conjugation_ne d, (conjugation_ne d).symm] at h ⊢
      · intro σ
        rcases aut_cases d σ with rfl | rfl
        · exact ⟨1, by simp⟩
        · exact ⟨-1, by simp⟩)

theorem signIso_neg : signIso d (-1) = conjugation d := by simp [signIso]

def fieldSign : Representation ℤ (Extension d ≃ₐ[F] Extension d) ℤ :=
  latticeSign.comp (signIso d).symm.toMonoidHom

theorem fieldSign_apply (i : ℤˣ) : fieldSign d (signIso d i) = latticeSign i := by
  change latticeSign ((signIso d).symm (signIso d i)) = _
  rw [MulEquiv.symm_apply_apply]

theorem fieldSign_conjugation (n : ℤ) : fieldSign d (conjugation d) n = -n := by
  rw [← signIso_neg, fieldSign_apply]
  change ((-1 : ℤˣ) : ℤ) * n = -n
  simp

theorem fieldSign_rational (z : Torus d) : IsRationalPoint (fieldSign d) (SL2.point z) := by
  intro σ n
  rcases aut_cases d σ with rfl | rfl
  · simp
  · rw [fieldSign_conjugation]
    change (↑(z.val ^ (-n)) : Extension d) = star (↑(z.val ^ n) : Extension d)
    have he : star z.val = z.val⁻¹ := Units.ext (torus_inv_val z).symm
    rw [← Units.coe_star, star_zpow, he, inv_zpow, zpow_neg]

def fieldA (s : Fˣ) (n : ℤ) : (Extension d)ˣ :=
  let a := positiveUnit (AlgHom.id F (Extension d)) s
  if n = 2 then a else -a

theorem fieldA_two (s : Fˣ) :
    (fieldA d s 2 : Extension d) = 2 * ω * algebraMap F (Extension d) (s : F) := by
  simp [fieldA, positiveUnit]

theorem fieldA_data (s : Fˣ) : IsADatum (fieldSign d) SL2.roots (fieldA d s) := by
  have h : conjugation d (fieldA d s 2 : Extension d) = -(fieldA d s 2 : Extension d) := by
    rw [fieldA_two, map_mul, map_mul, map_ofNat, conjugation_omega, AlgEquiv.commutes,
      mul_neg, neg_mul]
  have e : (fieldA d s (-2) : Extension d) = -(fieldA d s 2 : Extension d) := by
    simp [fieldA]
  constructor
  · intro σ n hn
    rcases aut_cases d σ with rfl | rfl
    · simp
    · rw [fieldSign_conjugation]
      simp only [SL2.roots, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> simp only [e, map_neg, h, neg_neg]
  · intro n hn
    simp only [SL2.roots, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> simp only [e, neg_neg]

theorem rootField_all {n : ℤ} (hn : n ≠ 0) (x : (Extension d)ˣ) :
    x ∈ rootFieldUnits (fieldSign d) n := by
  intro σ hσ
  rcases aut_cases d σ with rfl | rfl
  · rfl
  · rw [fieldSign_conjugation] at hσ
    omega

theorem pmRootField_scalar {n : ℤ} {x : (Extension d)ˣ}
    (hx : x ∈ pmRootFieldUnits (fieldSign d) n) :
    ∃ t : Fˣ, scalarUnits d t = x := by
  apply (hilbertMap_eq_one_iff x).mp
  have hs : star x = x := Units.ext (hx (conjugation d) (.inr (fieldSign_conjugation d n)))
  apply Subtype.ext
  change x / star x = 1
  exact div_eq_one.mpr hs.symm

/-- The LS root norm condition on a scalar is the ordinary quadratic norm condition. -/
theorem isRootNorm_scalar_iff {n : ℤ} (hn : n ≠ 0) (t : Fˣ) :
    IsRootNorm (fieldSign d) n (scalarUnits d t) ↔ t ∈ normSubgroup d := by
  constructor
  · rintro ⟨y, _, σ, hσ, he⟩
    rcases aut_cases d σ with rfl | rfl
    · rw [map_one, Module.End.one_apply] at hσ
      omega
    refine ⟨y, Units.ext ?_⟩
    change Algebra.norm F y.val = t.val
    apply (algebraMap F (Extension d)).injective
    rw [norm_eq, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
    exact he.symm
  · rintro ⟨y, rfl⟩
    refine ⟨y, rootField_all d hn y, conjugation d, fieldSign_conjugation d n, ?_⟩
    change algebraMap F (Extension d) (Algebra.norm F y.val) = y.val * star y.val
    rw [norm_eq, QuadraticAlgebra.algebraMap_norm_eq_mul_star]

def fieldChi (χ : (Extension d)ˣ →* ℂˣ) (n : ℤ) (x : (Extension d)ˣ) : ℂˣ :=
  if n = 2 then χ x else (χ x)⁻¹

variable {d} {χ : (Extension d)ˣ →* ℂˣ}

theorem fieldChi_data (hχ : IsChi d χ) :
    IsChiDatum (fieldSign d) SL2.roots (fieldChi d χ) := by
  constructor
  · intro n _ x _ y _
    unfold fieldChi
    split <;> simp [mul_comm]
  · intro σ n hn x _
    rcases aut_cases d σ with rfl | rfl
    · rw [map_one, Module.End.one_apply]
      rfl
    · rw [fieldSign_conjugation]
      change fieldChi d χ (-n) (star x) = _
      simp only [SL2.roots, Finset.mem_insert, Finset.mem_singleton] at hn
      rcases hn with rfl | rfl <;> norm_num [fieldChi, hχ.conjugate]
  · intro n hn x _
    simp only [SL2.roots, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl <;> norm_num [fieldChi]
  · intro n hn _ x hx
    obtain ⟨t, rfl⟩ := pmRootField_scalar d hx
    have hn0 : n ≠ 0 := by
      simp only [SL2.roots, Finset.mem_insert, Finset.mem_singleton] at hn
      omega
    have he : χ (scalarUnits d t) = if t ∈ normSubgroup d then 1 else -1 := by
      apply Units.ext
      rw [hχ, normSign]
      change (if t ∈ normSubgroup d then (1 : ℂ) else -1) = _
      split <;> simp
    simp only [isRootNorm_scalar_iff d hn0, fieldChi, he]
    split_ifs <;> simp

theorem fieldChi_continuous [TopologicalSpace (Extension d)]
    (h : Continuous χ) : IsContinuousChiDatum (fieldSign d) SL2.roots (fieldChi d χ) := by
  intro n _
  apply Continuous.continuousOn
  unfold fieldChi
  by_cases hn : n = 2
  · simpa only [ite_eq_left hn] using h
  · simp only [ite_eq_right hn]
    exact continuous_inv.comp h

end Langlands.Endoscopy.Cover.EndoscopicSL2
