import Langlands.Representation.RealReductive.Instances.ClozelNoncompactUnitaryRoots
import Langlands.Representation.RealReductive.UnitaryTorusMass

/-! # The compact Cartan subgroup of `U(n - 1, 1)` and analytic integrality

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Shimura Matrix
open scoped TensorProduct Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The real algebra `Unit → M_n(ℂ)`. -/
local notation "𝕄" n:max => Unit → Matrix (Fin n) (Fin n) ℂ

variable {n : ℕ}

/-! ## Matrices of group elements -/

/-- The matrix of an element of the group `⁰G` of `U(n - 1, 1)`. -/
def clozelMatrix (g : (clozelNoncompactUnitary n).zeroGroup) : Matrix (Fin n) (Fin n) ℂ :=
  (((g : (ClozelRealPlace.noncompactInvolution n).unitary) : (𝕄 n)ˣ) : 𝕄 n) ()

theorem clozelMatrix_eq_toUnits (g : (clozelNoncompactUnitary n).zeroGroup) :
    clozelMatrix g = (((clozelNoncompactZero n).toUnits g : (𝕄 n)ˣ) : 𝕄 n) () :=
  rfl

theorem clozelMatrix_mul (g h : (clozelNoncompactUnitary n).zeroGroup) :
    clozelMatrix (g * h) = clozelMatrix g * clozelMatrix h :=
  rfl

theorem clozelMatrix_one : clozelMatrix (1 : (clozelNoncompactUnitary n).zeroGroup) = 1 :=
  rfl

theorem clozelMatrix_mul_inv (g : (clozelNoncompactUnitary n).zeroGroup) :
    clozelMatrix g * clozelMatrix g⁻¹ = 1 := by
  rw [← clozelMatrix_mul, mul_inv_cancel, clozelMatrix_one]

theorem clozelMatrix_inv_mul (g : (clozelNoncompactUnitary n).zeroGroup) :
    clozelMatrix g⁻¹ * clozelMatrix g = 1 := by
  rw [← clozelMatrix_mul, inv_mul_cancel, clozelMatrix_one]

/-- Two elements with the same matrix are equal. -/
theorem clozelMatrix_injective :
    Function.Injective (clozelMatrix (n := n)) := by
  intro g h hgh
  apply (clozelNoncompactZero n).toUnits_injective
  apply Units.ext
  funext u
  cases u
  exact hgh

/-- `Ad(g) X = g X g⁻¹` on matrices. -/
theorem clozelMatrix_adjoint (g : (clozelNoncompactUnitary n).zeroGroup)
    (X : (clozelNoncompactZero n).lieAlgebra) :
    (((clozelNoncompactZero n).adjoint g X : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () =
      clozelMatrix g * (X : 𝕄 n) () * clozelMatrix g⁻¹ :=
  rfl

/-- The exponential of `diag(i t)` is `diag(e^{i t})`. -/
theorem clozelMatrix_exp (t : Fin n → ℝ) :
    clozelMatrix ((clozelNoncompactZero n).exp
        ((clozelCartanElem t : clozelCartan n) : (clozelNoncompactZero n).lieAlgebra)) =
      Matrix.diagonal fun j => circlePoint (t j) := by
  rw [clozelMatrix_eq_toUnits, RealReductiveGroup.coe_toUnits_exp, coe_clozelCartanElem]
  exact congrFun (exp_torusAngleMap Unit n fun p => t p.2) ()

/-! ## The compact Cartan subgroup is diagonal -/

/-- An element of the compact Cartan subgroup `B` of `𝔱` has a diagonal matrix: it commutes with
the regular element `diag(i · 0, i · 1, …, i · (n - 1))`. -/
theorem clozelMatrix_isDiag {b : (clozelNoncompactUnitary n).zeroGroup}
    (hb : b ∈ (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n)) :
    (clozelMatrix b).IsDiag := by
  let H : clozelCartan n := clozelCartanElem fun j => (j.val : ℝ)
  have h := congrArg (fun Y : (clozelNoncompactZero n).lieAlgebra => (Y : 𝕄 n) ())
    (hb.2 (H : (clozelNoncompactZero n).lieAlgebra) H.2)
  rw [clozelMatrix_adjoint] at h
  have hc : clozelMatrix b * ((H : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () =
      ((H : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () * clozelMatrix b := by
    calc _ = clozelMatrix b * ((H : (clozelNoncompactZero n).lieAlgebra) : 𝕄 n) () *
          (clozelMatrix b⁻¹ * clozelMatrix b) := by rw [clozelMatrix_inv_mul, mul_one]
      _ = _ := by rw [← mul_assoc, h]
  intro p q hpq
  have e := congrFun (congrFun hc p) q
  simp only [H, coe_clozelCartanElem, clozelDiag, Matrix.mul_diagonal,
    Matrix.diagonal_mul] at e
  have e' : clozelMatrix b p q * (((q.val : ℝ) : ℂ) - ((p.val : ℝ) : ℂ)) * Complex.I = 0 := by
    linear_combination e
  rcases mul_eq_zero.mp e' with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact h2
    · exfalso
      apply hpq
      apply Fin.ext
      have : ((q.val : ℝ) : ℂ) = ((p.val : ℝ) : ℂ) := sub_eq_zero.mp h2
      exact_mod_cast this.symm
  · exact absurd h1 Complex.I_ne_zero

/-- The diagonal entries of a product of elements of `B` multiply. -/
theorem clozelMatrix_mul_apply_self {b c : (clozelNoncompactUnitary n).zeroGroup}
    (hb : b ∈ (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n)) (j : Fin n) :
    clozelMatrix (b * c) j j = clozelMatrix b j j * clozelMatrix c j j := by
  rw [clozelMatrix_mul, Matrix.mul_apply, Finset.sum_eq_single j]
  · intro k _ hk
    rw [clozelMatrix_isDiag hb (Ne.symm hk), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j) h

/-- The diagonal entries of an element of `B` are nonzero. -/
theorem clozelMatrix_apply_self_ne_zero {b : (clozelNoncompactUnitary n).zeroGroup}
    (hb : b ∈ (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n)) (j : Fin n) :
    clozelMatrix b j j ≠ 0 := by
  have h := clozelMatrix_mul_apply_self (c := b⁻¹) hb j
  rw [mul_inv_cancel, clozelMatrix_one, Matrix.one_apply_eq] at h
  exact left_ne_zero_of_mul_eq_one h.symm

/-- The entries of the matrix of a group element depend continuously on it. -/
theorem continuous_clozelMatrix_apply (p q : Fin n) :
    Continuous fun g : (clozelNoncompactUnitary n).zeroGroup => clozelMatrix g p q := by
  have h : Continuous fun g : (clozelNoncompactUnitary n).zeroGroup =>
      (((g : (ClozelRealPlace.noncompactInvolution n).unitary) : (𝕄 n)ˣ) : 𝕄 n) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  exact ((continuous_apply ()).comp h).matrix_elem p q

/-! ## Characters of `B` -/

/-- **The `j`-th coordinate character** `b ↦ b_jj` of the compact Cartan subgroup `B`. -/
def clozelTorusCoord (j : Fin n) :
    (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n) →* ℂˣ where
  toFun b := Units.mk0 (clozelMatrix (b : (clozelNoncompactUnitary n).zeroGroup) j j)
    (clozelMatrix_apply_self_ne_zero b.2 j)
  map_one' := Units.ext (by
    rw [Units.val_mk0, Units.val_one]
    exact Matrix.one_apply_eq j)
  map_mul' b c := Units.ext (clozelMatrix_mul_apply_self b.2 j)

@[simp] theorem coe_clozelTorusCoord (j : Fin n)
    (b : (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n)) :
    ((clozelTorusCoord j b : ℂˣ) : ℂ) = clozelMatrix (b : (clozelNoncompactUnitary n).zeroGroup) j j :=
  rfl

theorem continuous_clozelTorusCoord (j : Fin n) : Continuous (clozelTorusCoord (n := n) j) :=
  Units.isEmbedding_val₀.continuous_iff.mpr
    ((continuous_clozelMatrix_apply j j).comp continuous_subtype_val)

/-- **The character `b ↦ ∏_j b_jj ^ m_j`** of `B`, for integers `m_j`. -/
def clozelTorusCharacter (m : Fin n → ℤ) :
    (clozelNoncompactZero n).compactCartanSubgroup (clozelCartan n) →* ℂˣ where
  toFun b := ∏ j, clozelTorusCoord j b ^ m j
  map_one' := by simp
  map_mul' b c := by simp only [map_mul, mul_zpow, Finset.prod_mul_distrib]

theorem continuous_clozelTorusCharacter (m : Fin n → ℤ) :
    Continuous (clozelTorusCharacter m) :=
  continuous_finsetProd Finset.univ fun j _ => (continuous_clozelTorusCoord j).zpow (m j)

/-- The differential of `b ↦ ∏_j b_jj ^ m_j` is `cartanForm m`. -/
theorem isCharacterDifferential_clozelTorusCharacter (m : Fin n → ℤ) :
    (clozelNoncompactZero n).IsCharacterDifferential (clozelCartan n) (clozelTorusCharacter m)
      (cartanForm fun j => (m j : ℂ)) := by
  intro X b hb
  obtain ⟨t, rfl⟩ : ∃ t, X = clozelCartanElem t := ⟨_, eq_clozelCartanElem X⟩
  have hM : clozelMatrix (b : (clozelNoncompactUnitary n).zeroGroup) =
      Matrix.diagonal fun j => circlePoint (t j) := by
    rw [hb, clozelMatrix_exp]
  rw [cartanForm_clozelCartanElem]
  simp only [clozelTorusCharacter, MonoidHom.coe_mk, OneHom.coe_mk, Units.coe_prod,
    Units.val_zpow_eq_zpow_val, coe_clozelTorusCoord, hM, Matrix.diagonal_apply_eq, circlePoint]
  rw [Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Complex.exp_int_mul]
  congr 1
  ring

/-! ## Analytically integral forms -/

/-- **Analytic integrality on `𝔱`**: `cartanForm ν` is the differential of a continuous character
of `B` if and only if every `ν_j` is an integer. -/
theorem isAnalyticallyIntegral_cartanForm_iff (ν : Fin n → ℂ) :
    (clozelNoncompactZero n).IsAnalyticallyIntegral (clozelCartan n) (cartanForm ν) ↔
      ∀ j, ∃ m : ℤ, ν j = m := by
  constructor
  · rintro ⟨ξ, -, hξ⟩ j
    let t : Fin n → ℝ := Pi.single j (2 * Real.pi)
    have h1 : (clozelNoncompactZero n).exp
        ((clozelCartanElem t : clozelCartan n) : (clozelNoncompactZero n).lieAlgebra) = 1 := by
      apply clozelMatrix_injective
      rw [clozelMatrix_exp, clozelMatrix_one, ← Matrix.diagonal_one]
      congr 1
      funext k
      by_cases hk : k = j
      · subst hk
        simp only [t, Pi.single_eq_same, circlePoint]
        rw [show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring]
        exact Complex.exp_two_pi_mul_I
      · simp only [t, Pi.single_eq_of_ne hk, circlePoint_zero]
    have h := hξ (clozelCartanElem t) 1 h1.symm
    rw [map_one, Units.val_one, cartanForm_clozelCartanElem,
      Finset.sum_eq_single j (fun k _ hk => by simp [t, Pi.single_eq_of_ne hk])
        (fun h => absurd (Finset.mem_univ j) h)] at h
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h.symm
    refine ⟨m, ?_⟩
    have h2 : ν j * (2 * Real.pi * Complex.I) = m * (2 * Real.pi * Complex.I) := by
      rw [← hm]
      simp only [t, Pi.single_eq_same]
      push_cast
      ring
    exact mul_right_cancel₀ Complex.two_pi_I_ne_zero h2
  · intro hν
    choose m hm using hν
    obtain rfl : ν = fun j => (m j : ℂ) := funext hm
    exact ⟨clozelTorusCharacter m, continuous_clozelTorusCharacter m,
      isCharacterDifferential_clozelTorusCharacter m⟩

/-! ## Harish-Chandra parameters -/

theorem rootForm_clozelCartanElem (p q : Fin n) (s : Fin n → ℝ) :
    rootForm p q (clozelCartanElem s) = Complex.I * ((s p : ℂ) - s q) := by
  rw [rootForm_apply, coe_clozelCartanElem, clozelDiag_apply, clozelDiag_apply]
  simp only [↓reduceIte]
  ring

theorem im_I_mul_sub (a b : ℝ) : (Complex.I * ((a : ℂ) - b)).im = a - b := by
  simp

/-- For a regular `cartanForm μ`, every positive system making `cartanForm μ` dominant is the
set `positiveRootsOfForm (cartanForm μ)` of roots pairing positively with `cartanForm μ`. -/
theorem eq_positiveRootsOfForm_of_isDominant {μ : Fin n → ℂ}
    (hμ : (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) (cartanForm μ))
    {Δ : Set (clozelCartan n →ₗ[ℝ] ℂ)}
    (hΔ : (clozelNoncompactZero n).IsPositiveSystem (clozelCartan n) Δ)
    (hdom : (clozelNoncompactZero n).IsDominant (clozelCartan n) Δ (cartanForm μ)) :
    Δ = (clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) (cartanForm μ) := by
  ext α
  constructor
  · intro hα
    have hr : (clozelNoncompactZero n).IsRoot (clozelCartan n) α := by
      obtain ⟨X₀, -, rfl⟩ := hΔ
      exact hα.1
    exact ⟨hr, lt_of_le_of_ne (hdom α hα) (hμ α hr).symm⟩
  · rintro ⟨hr, hpos⟩
    obtain ⟨p, q, hpq, rfl⟩ := isRoot_clozelCartan_iff.mp hr
    obtain ⟨X₀, hX₀, rfl⟩ := hΔ
    obtain ⟨s, rfl⟩ : ∃ s, X₀ = clozelCartanElem s := ⟨_, eq_clozelCartanElem X₀⟩
    simp only [RealReductiveGroup.positiveRootsOf, Set.mem_ofPred_eq]
    refine ⟨hr, ?_⟩
    rw [rootForm_clozelCartanElem, im_I_mul_sub, sub_pos]
    by_contra hle
    push Not at hle
    have hne : s p ≠ s q := by
      intro h
      apply hX₀ _ hr
      rw [rootForm_clozelCartanElem, h, sub_self, mul_zero]
    have hqp : rootForm q p ∈ (clozelNoncompactZero n).positiveRootsOf (clozelCartan n)
        (clozelCartanElem s) := by
      simp only [RealReductiveGroup.positiveRootsOf, Set.mem_ofPred_eq]
      refine ⟨isRoot_clozelCartan_iff.mpr ⟨q, p, Ne.symm hpq, rfl⟩, ?_⟩
      rw [rootForm_clozelCartanElem, im_I_mul_sub, sub_pos]
      exact lt_of_le_of_ne hle hne
    have h1 := hdom _ hqp
    rw [rootPairing_rootForm] at h1 hpos
    have e : ((μ q).re - (μ p).re) / (2 * n) = -(((μ p).re - (μ q).re) / (2 * n)) := by ring
    linarith

/-- **Regular Harish-Chandra parameters on `𝔱`**: a regular `cartanForm μ` is a Harish-Chandra
parameter if and only if `μ - rhoCoeff μ` has integer entries. -/
theorem isHarishChandraParameter_cartanForm_iff {μ : Fin n → ℂ}
    (hμ : (clozelNoncompactZero n).IsRegularParameter (clozelCartan n) (cartanForm μ)) :
    (clozelNoncompactZero n).IsHarishChandraParameter (clozelCartan n) (cartanForm μ) ↔
      ∀ j, ∃ m : ℤ, μ j - rhoCoeff μ j = m := by
  constructor
  · rintro ⟨Δ, hΔ, hdom, hint⟩
    rw [eq_positiveRootsOfForm_of_isDominant hμ hΔ hdom, rho_positiveRootsOfForm_cartanForm,
      ← cartanForm_sub, isAnalyticallyIntegral_cartanForm_iff] at hint
    exact hint
  · intro h
    refine ⟨(clozelNoncompactZero n).positiveRootsOfForm (clozelCartan n) (cartanForm μ), ?_,
      fun α hα => hα.2.le, ?_⟩
    · refine ⟨clozelCartanElem fun j => (μ j).re, ?_, ?_⟩
      · intro α hα
        obtain ⟨p, q, hpq, rfl⟩ := isRoot_clozelCartan_iff.mp hα
        rw [rootForm_clozelCartanElem]
        have := (isRegularParameter_cartanForm_iff μ).mp hμ p q hpq
        refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr ?_)
        exact_mod_cast this
      · ext α
        rw [positiveRootsOfForm_cartanForm]
        simp only [RealReductiveGroup.positiveRootsOf, Set.mem_ofPred_eq, Set.mem_image]
        constructor
        · rintro ⟨⟨p, q⟩, hpq, rfl⟩
          refine ⟨isRoot_clozelCartan_iff.mpr ⟨p, q, ?_, rfl⟩, ?_⟩
          · rintro rfl
            exact lt_irrefl _ hpq
          · rw [rootForm_clozelCartanElem, im_I_mul_sub, sub_pos]
            exact hpq
        · rintro ⟨hr, hpos⟩
          obtain ⟨p, q, hpq, rfl⟩ := isRoot_clozelCartan_iff.mp hr
          refine ⟨(p, q), ?_, rfl⟩
          rw [rootForm_clozelCartanElem, im_I_mul_sub, sub_pos] at hpos
          exact hpos
    · rw [rho_positiveRootsOfForm_cartanForm, ← cartanForm_sub,
        isAnalyticallyIntegral_cartanForm_iff]
      exact h

end Langlands.RealReductive
