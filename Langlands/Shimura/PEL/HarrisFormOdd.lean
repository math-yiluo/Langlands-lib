import Langlands.Shimura.PEL.HarrisCentralForm

/-! # The odd-degree central reduction for locally standard Harris forms -/

noncomputable section

open NumberField _root_.Algebra Langlands.CentralSimple
open scoped TensorProduct

namespace Langlands.Shimura.PEL

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root Global Landherr

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "σ" => D.rationalInvolution
local notation "τ" => harrisFixedFieldInvolution D
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "classes" => HarrisRegularFormClasses D

private theorem dividedForm_real_factor (s : LocallyStandardRegularForm σ)
    (a : Eˣ) (ha : ∀ v : E →+* ℝ, 0 < v (a : E)) :
    ∃ x : Bˣ,
      (1 : ℝ) ⊗ₜ[ℚ] ((s.unit * (Units.map (algebraMap E A).toMonoidHom a)⁻¹ : Aˣ) : A) =
        (x : B) * ((σ).baseChange ℝ) x := by
  obtain ⟨b, hb, hcentral, hb2⟩ := exists_harrisRealCentralSquareRoot D a ha
  obtain ⟨g, hg⟩ := s.real_factor
  let j : Aˣ →* Bˣ :=
    Units.map (Algebra.TensorProduct.includeRight : A →ₐ[ℚ] B).toMonoidHom
  let q := Units.map (algebraMap E A).toMonoidHom a
  have hg' : j s.unit = g * ((σ).baseChange ℝ).units g := Units.ext hg
  have hb' : ((σ).baseChange ℝ).units b = b := Units.ext hb
  have hb2' : b * b = j q := Units.ext hb2
  have hC (u : Bˣ) : Commute b u := Units.val_injective (hcentral (u : B)).eq
  let x := g * b⁻¹
  refine ⟨x, ?_⟩
  suffices key : j (s.unit * q⁻¹) = x * ((σ).baseChange ℝ).units x from congrArg Units.val key
  rw [map_mul, map_inv, hg', ← hb2']
  simp only [x]
  rw [((σ).baseChange ℝ).units_mul,
    ((σ).baseChange ℝ).units_inv, hb', mul_inv_rev]
  have hC' : Commute (((σ).baseChange ℝ).units g) (b⁻¹ * b⁻¹) :=
    ((hC (((σ).baseChange ℝ).units g)).inv_left.symm).mul_right
      ((hC (((σ).baseChange ℝ).units g)).inv_left.symm)
  simpa only [mul_assoc] using congrArg (g * ·) hC'.eq

private theorem exists_dividedForm_isometry (hn : Odd n) (s : LocallyStandardRegularForm σ)
    (a : Eˣ) (ha : harrisFieldNorm D (s.unit : A) = algebraMap E F (a : E))
    (hpos : ∀ v : E →+* ℝ, 0 < v (a : E)) :
    ∃ x : Aˣ, ((s.unit * (Units.map (algebraMap E A).toMonoidHom a)⁻¹ : Aˣ) : A) =
      (x : A) * σ (x : A) := by
  letI := D.finite
  letI := D.central
  letI := D.simple
  obtain ⟨k, hk⟩ := hn
  let q := Units.map (algebraMap E A).toMonoidHom a
  let y := s.unit * q⁻¹
  have hq : σ (q : A) = q := D.involution.apply_algebraMap (a : E)
  have hqinv : (↑q⁻¹ : A) = algebraMap E A (↑a⁻¹ : E) := by
    change (↑(Units.map (algebraMap E A).toMonoidHom a)⁻¹ : A) = _
    rw [← map_inv]
    rfl
  have hy : τ (y : A) = y := by
    change σ ((s.unit : A) * (↑q⁻¹ : A)) = _
    have hq' : (σ).units q = q := Units.ext hq
    have hi : σ (↑q⁻¹ : A) = (↑q⁻¹ : A) := congrArg Units.val (by
      rw [(σ).units_inv, hq'] : (σ).units q⁻¹ = q⁻¹)
    rw [(σ).apply_mul, hi, s.symmetric, hqinv]
    exact Algebra.commutes (↑a⁻¹ : E) (s.unit : A)
  apply numberFieldLandherr_of_finiteNorm E F A τ (harrisFixedFieldInvolution_center D) y hy
    (harrisInfiniteFactorOfReal D y (dividedForm_real_factor D s a hpos))
  let c := algebraMap E F (a : E)
  let z := c⁻¹ ^ k
  have hc : c ≠ 0 := (map_ne_zero_iff (algebraMap E F) (algebraMap E F).injective).2 a.ne_zero
  have hnorm : harrisFieldNorm D (y : A) = z * z := by
    change harrisFieldNorm D ((s.unit : A) * (↑q⁻¹ : A)) = _
    rw [hqinv, map_mul, ha, IsScalarTower.algebraMap_apply E F A, harrisFieldNorm_scalar,
      Units.val_inv_eq_inv_val, map_inv₀]
    change c * c⁻¹ ^ n = c⁻¹ ^ k * c⁻¹ ^ k
    rw [hk, Nat.two_mul, pow_succ', pow_add, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hz : conjugation E F z = z := by
    simp [z, c, AlgEquiv.commutes]
  intro v
  let K := FiniteCompletion E v
  refine ⟨z ⊗ₜ[E] (1 : K), ?_⟩
  have hdiag :
      relNorm E F A K ((1 : K) ⊗ₜ[E] (y : A)) =
        harrisFieldNorm D (y : A) ⊗ₜ[E] (1 : K) :=
    UnitaryPoints.relativeNorm_includeRight E F A K y
  rw [hdiag, hnorm]
  change (z * z) ⊗ₜ[E] (1 : K) =
    (z ⊗ₜ[E] (1 : K)) * (conjugation E F z ⊗ₜ[E] (1 : K))
  rw [hz, Algebra.TensorProduct.tmul_mul_tmul, one_mul]

/-- In odd degree every class is represented by a central unit. -/
theorem harrisCentralForm_surjective_of_odd (hn : Odd n) :
    Function.Surjective (LocallyStandardRegularForm.classOf σ ∘ harrisCentralForm D) := by
  intro q
  induction q using Quotient.inductionOn with
  | _ s =>
    obtain ⟨a, ha⟩ := exists_harrisFieldNorm_fixed_unit D s.unit s.symmetric
    have hpos := s.fieldNorm_positive D a ha
    let b : HarrisLocallyStandardCenter (E := E) (F := F) :=
      ⟨a, hpos, s.fieldNorm_center D hn a ha⟩
    obtain ⟨x, hx⟩ := exists_dividedForm_isometry D hn s a ha hpos
    change ((s.unit * (harrisCentralForm D b).unit⁻¹ : Aˣ) : A) = _ at hx
    refine ⟨b, ((LocallyStandardRegularForm.classOf_eq_iff σ s (harrisCentralForm D b)).mpr
      ⟨x⁻¹, 1, zero_lt_one, ?_⟩).symm⟩
    let t := (harrisCentralForm D b).unit
    have ht (w : A) : Commute (t : A) w := Algebra.commutes (a : E) w
    have hs : (s.unit : A) = ((x : A) * σ (x : A)) * (t : A) :=
      (Units.mul_inv_eq_iff_eq_mul t).mp hx
    have h := (σ).apply_mul (↑x⁻¹ : A) (x : A)
    rw [Units.inv_mul, (σ).apply_one] at h
    change (↑x⁻¹ : A) * (s.unit : A) * σ (↑x⁻¹ : A) =
      (t : A) * algebraMap ℚ A ((1 : ℚˣ) : ℚ)
    rw [hs, ← mul_assoc (↑x⁻¹ : A), ← mul_assoc (↑x⁻¹ : A), Units.inv_mul,
      one_mul, (ht (σ (x : A))).eq.symm, mul_assoc, ← h]
    simp

private theorem algebraMap_quadraticNorm (z : F) :
    algebraMap E F (Algebra.norm E z) = z * conjugation E F z := by
  classical
  letI : FiniteDimensional E F :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two E F)
  rw [Algebra.norm_eq_prod_automorphisms, quadratic_aut_univ E F, Finset.prod_insert,
    Finset.prod_singleton]
  · rfl
  · exact Finset.notMem_singleton.mpr (Ne.symm (conjugation_ne_one E F))

/-- In odd degree, two central representatives have the same rational
class exactly when their ratio is a positive rational times a field norm. -/
theorem harrisCentralForm_class_eq_iff_of_odd (hn : Odd n)
    (a b : HarrisLocallyStandardCenter (E := E) (F := F)) :
    LocallyStandardRegularForm.classOf σ (harrisCentralForm D a) =
        LocallyStandardRegularForm.classOf σ (harrisCentralForm D b) ↔
      ∃ (c : ℚˣ) (z : Fˣ), 0 < (c : ℚ) ∧
        (a.val : E) = (b.val : E) * algebraMap ℚ E (c : ℚ) * Algebra.norm E (z : F) := by
  letI : FiniteDimensional E F :=
    Module.finite_of_finrank_eq_succ (Algebra.IsQuadraticExtension.finrank_eq_two E F)
  let ν : Fˣ →* Eˣ := Units.map (Algebra.norm E : F →* E)
  let μ : Aˣ →* Fˣ := Units.map (harrisFieldNorm D).toMonoidHom
  let ι : Eˣ →* Fˣ := Units.map (algebraMap E F).toMonoidHom
  rw [LocallyStandardRegularForm.classOf_eq_iff]
  constructor
  · rintro ⟨x, c, hc, h⟩
    simp only [harrisCentralForm_unit] at h
    let c₀ : Eˣ := Units.map (algebraMap ℚ E).toMonoidHom c
    have hN : a.val ^ n * ν (μ x) = (b.val * c₀) ^ n := by
      apply Units.ext
      apply (algebraMap E F).injective
      have h' := congrArg (harrisFieldNorm D) h
      simp only [map_mul, SecondKindInvolution.rationalInvolution_apply,
        harrisFieldNorm_involution] at h'
      simp only [IsScalarTower.algebraMap_apply E F A, IsScalarTower.algebraMap_apply ℚ E A,
        IsScalarTower.algebraMap_apply E F A, harrisFieldNorm_scalar] at h'
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      change algebraMap E F ((a.val : E) ^ n * Algebra.norm E (harrisFieldNorm D x)) =
        algebraMap E F (((b.val : E) * algebraMap ℚ E (c : ℚ)) ^ n)
      rw [map_mul, map_pow, algebraMap_quadraticNorm, map_pow, map_mul, mul_pow]
      convert h' using 1 <;> ring
    let r := a.val / (b.val * c₀)
    have hr : r ^ n = (ν (μ x))⁻¹ := by
      simp only [r]
      rw [div_pow, ← hN, div_eq_mul_inv, mul_inv, mul_inv_cancel_left]
    have hν (v : Eˣ) : ν (ι v) = v ^ 2 := by
      apply Units.ext
      change Algebra.norm E (algebraMap E F (v : E)) = (v : E) ^ 2
      rw [Algebra.norm_algebraMap, Algebra.IsQuadraticExtension.finrank_eq_two]
    obtain ⟨k, hk⟩ := hn
    let z := (μ x)⁻¹ * ((ι r)⁻¹) ^ k
    have hz : ν z = r := by
      simp only [z]
      rw [map_mul, map_pow, map_inv, map_inv, hν, ← hr, hk, pow_add, pow_one, pow_mul,
        ← inv_pow, mul_right_comm, ← mul_pow, ← mul_pow, mul_inv_cancel, one_pow, one_pow,
        one_mul]
    refine ⟨c, z, hc, ?_⟩
    change (a.val : E) = (b.val : E) * (c₀ : E) * (ν z : E)
    rw [hz]
    exact congrArg Units.val (mul_div_cancel (b.val * c₀) a.val).symm
  · rintro ⟨c, z, hc, ha⟩
    let x := Units.map (algebraMap F A).toMonoidHom z⁻¹
    let b₀ := Units.map (algebraMap E A).toMonoidHom (ν z)
    refine ⟨x, c, hc, ?_⟩
    have hnorm : (x : A) * σ (x : A) = (↑b₀⁻¹ : A) := by
      have hb₀ : (↑b₀⁻¹ : A) = algebraMap E A ((Algebra.norm E (z : F))⁻¹) := by
        change (↑(Units.map (algebraMap E A).toMonoidHom (ν z))⁻¹ : A) = _
        rw [← map_inv, Units.coe_map, Units.val_inv_eq_inv_val]
        rfl
      change algebraMap F A (↑z⁻¹ : F) * σ (algebraMap F A (↑z⁻¹ : F)) = _
      rw [SecondKindInvolution.rationalInvolution_center, conjugation_unique E F (cmConjugation E F) (cmConjugation_ne_one E F),
        ← map_mul, Units.val_inv_eq_inv_val, map_inv₀, ← mul_inv,
        ← algebraMap_quadraticNorm, ← map_inv₀, ← IsScalarTower.algebraMap_apply, hb₀]
    change (x : A) * algebraMap E A (a.val : E) * σ (x : A) =
      algebraMap E A (b.val : E) * algebraMap ℚ A (c : ℚ)
    rw [← Algebra.commutes (a.val : E) (x : A), mul_assoc, hnorm, ha, map_mul, map_mul]
    change (algebraMap E A (b.val : E) * algebraMap E A (algebraMap ℚ E (c : ℚ))) *
      (b₀ : A) * (↑b₀⁻¹ : A) = _
    rw [Units.mul_inv_cancel_right, ← IsScalarTower.algebraMap_apply]

end Langlands.Shimura.PEL
