import Langlands.Endoscopy.Transfer.QuadraticGL2

/-! # The quadratic determinant character and the lower-left entry -/

noncomputable section
open scoped MatrixGroups
open Langlands.LocalClassField Matrix.SpecialLinearGroup MeasureTheory
namespace Langlands.Endoscopy.Transfer.QuadraticGL2
open EllipticSL2 SimultaneousTransfer QuotientIntegration

variable {F : Type} [Field F] {d : F}

private theorem realIndex (a : ℝ) [ha : Fact (¬ IsSquare a)] :
    (normSubgroup a).index = 2 := by
  have hn : a < 0 := by
    by_contra! he
    exact ha.out ⟨Real.sqrt a, (Real.mul_self_sqrt he).symm⟩
  have pos (b : ℝˣ) (hb : 0 < (b : ℝ)) : b ∈ normSubgroup a := by
    let x : Extension a := ⟨Real.sqrt b, 0⟩
    have hx : x ≠ 0 := fun h => (Real.sqrt_pos.mpr hb).ne' (congrArg QuadraticAlgebra.re h)
    refine ⟨Units.mk0 x hx, Units.ext ?_⟩
    change Algebra.norm ℝ x = (b : ℝ)
    rw [norm_eq, QuadraticAlgebra.norm_def]
    simp [x, Real.mul_self_sqrt hb.le]
  refine Subgroup.index_eq_two_iff_exists_notMem_and.mpr ⟨-1, ?_, fun b => ?_⟩
  · rintro ⟨x, hx⟩
    have he : Algebra.norm ℝ x.val = -1 := congrArg Units.val hx
    simp only [norm_eq, QuadraticAlgebra.norm_def, zero_mul, add_zero] at he
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le (sq_nonneg x.val.im), sq_nonneg x.val.re]
  · rcases lt_or_gt_of_ne b.ne_zero with hb | hb
    · exact Or.inl (pos _ (by simpa using hb))
    · exact Or.inr (pos b hb)

theorem mulRep_val (z : (Extension d)ˣ) :
    (mulRep d z).val = !![z.val.re, d * z.val.im; z.val.im, z.val.re] := by
  change !![0, 1; 1, 0] * matrix d z.val * !![0, 1; 1, 0] = _
  simp [matrix_apply]

theorem det_mulRep (z : (Extension d)ˣ) : (mulRep d z).val.det = Algebra.norm F z.val := by
  simp [mulRep_val, Matrix.det_fin_two_of, norm_eq, QuadraticAlgebra.norm_def]

private theorem centralizer_eq {z : (Extension d)ˣ} (hz : z.val.im ≠ 0) :
    (TwistedSpace.ofAut (MulEquiv.refl _)).centralizer (mulRep d z) = (mulRep d).range := by
  ext g
  change g⁻¹ * mulRep d z * g = mulRep d z ↔ _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul]
  constructor
  · intro h
    have H : (mulRep d z).val * g.val = g.val * (mulRep d z).val := congrArg Units.val h
    rw [mulRep_val] at H
    have h₀ := congrArg (fun A => A 1 0) H
    have h₁ := congrArg (fun A => A 1 1) H
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    have e₁ : g.val 0 0 = g.val 1 1 := by
      apply mul_left_cancel₀ hz
      linear_combination h₀
    have e₂ : d * g.val 1 0 = g.val 0 1 := by
      apply mul_left_cancel₀ hz
      linear_combination -h₁
    let w : Extension d := ⟨g.val 0 0, g.val 1 0⟩
    have eq : !![w.re, d * w.im; w.im, w.re] = g.val := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [w, e₁, e₂]
    have hw : IsUnit w := by
      rw [QuadraticAlgebra.isUnit_iff_norm_isUnit, ← norm_eq]
      have e : Algebra.norm F w = g.val.det := by
        rw [← eq]
        simp only [Matrix.det_fin_two_of, norm_eq, QuadraticAlgebra.norm_def, zero_mul, add_zero]
      rw [e, ← Matrix.GeneralLinearGroup.val_det_apply]
      exact Units.isUnit _
    exact ⟨hw.unit, Units.ext ((mulRep_val hw.unit).trans eq)⟩
  · rintro ⟨w, rfl⟩
    exact (Commute.all z w).map (mulRep d)

variable [Fact (¬ IsSquare d)]

private theorem trace_det_iff {z : (Extension d)ˣ} (hz : z.val.im ≠ 0) (x : GL (Fin 2) F) :
    (∃ g, g⁻¹ * mulRep d z * g = x) ↔
      x.val.trace = 2 * z.val.re ∧ x.val.det = Algebra.norm F z.val := by
  constructor
  · rintro ⟨g, rfl⟩
    constructor
    · rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, ← mul_assoc, mul_inv_cancel,
        one_mul, mulRep_val, Matrix.trace_fin_two_of, two_mul]
    · rw [← Matrix.GeneralLinearGroup.val_det_apply, map_mul, map_mul, map_inv,
        mul_comm _ (Matrix.GeneralLinearGroup.det g), ← mul_assoc, mul_inv_cancel, one_mul,
        Matrix.GeneralLinearGroup.val_det_apply, det_mulRep]
  · rintro ⟨ht, he⟩
    rw [Matrix.trace_fin_two] at ht
    rw [Matrix.det_fin_two, norm_eq, QuadraticAlgebra.norm_def, zero_mul, zero_mul, add_zero] at he
    have hx : x.val 1 0 ≠ 0 := by
      intro hx
      apply (Fact.out : ¬ IsSquare d)
      refine ⟨(x.val 0 0 - z.val.re) / z.val.im, ?_⟩
      rw [div_mul_div_comm, eq_div_iff (mul_ne_zero hz hz)]
      rw [hx, mul_zero, sub_zero] at he
      linear_combination he - x.val 0 0 * ht
    let A := !![z.val.im, x.val 0 0 - z.val.re; 0, x.val 1 0]
    have ha : A.det ≠ 0 := by simpa [A, Matrix.det_fin_two_of] using mul_ne_zero hz hx
    let g := Matrix.GeneralLinearGroup.mkOfDetNeZero A ha
    refine ⟨g⁻¹, ?_⟩
    rw [inv_inv, mul_inv_eq_iff_eq_mul]
    apply Units.ext
    change A * (mulRep d z).val = x.val * A
    rw [mulRep_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · ring
    · linear_combination he - x.val 0 0 * ht
    · linear_combination -x.val 1 0 * ht

private theorem sign_mul (h : (normSubgroup d).index = 2) (x t : F) :
    normWeight d (x * t) = normWeight d x * normWeight d t := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases ht : t = 0
  · simp [ht]
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) (Units.mk0 x hx)
  obtain ⟨k, hk⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) (Units.mk0 t ht)
  have he := congrArg Units.val (map_mul (detTwist h) g k)
  change normSign (Extension d) (Matrix.GeneralLinearGroup.det (g * k)) =
    normSign (Extension d) (Matrix.GeneralLinearGroup.det g) *
      normSign (Extension d) (Matrix.GeneralLinearGroup.det k) at he
  rw [map_mul, hg, hk, ← normWeight_unit, ← normWeight_unit, ← normWeight_unit] at he
  exact he

private theorem sign_div (h : (normSubgroup d).index = 2) (x : F) {t : F} (ht : t ≠ 0) :
    normWeight d (x / t) = normWeight d x * normWeight d t := by
  rw [← div_mul_cancel₀ x ht]
  rw [mul_div_cancel_right₀ _ ht, sign_mul h, mul_assoc, ← sq, normWeight_sq ht, mul_one]

private theorem sign_norm (w : (Extension d)ˣ) : normWeight d (Algebra.norm F w.val) = 1 := by
  let t := Units.map (Algebra.norm F (S := Extension d)) w
  have ht : t ∈ normSubgroup d := ⟨w, rfl⟩
  unfold normSubgroup at ht
  change normWeight d (t : F) = 1
  rw [normWeight_unit, normSign, ite_eq_left ht]

/-- The first column of `g` is the quadratic element whose norm occurs in the sign. -/
theorem lowerLeft_sign (h : (normSubgroup d).index = 2) (z : (Extension d)ˣ)
    (g : GL (Fin 2) F) : normWeight d ((g⁻¹ * mulRep d z * g).val 1 0) =
      normWeight d z.val.im * (detTwist h g : ℂ) := by
  let x := g⁻¹ * mulRep d z * g
  let w : Extension d := ⟨g.val 0 0, g.val 1 0⟩
  have hw : w ≠ 0 := by
    intro he
    have h₀ : g.val 0 0 = 0 := congrArg QuadraticAlgebra.re he
    have h₁ : g.val 1 0 = 0 := congrArg QuadraticAlgebra.im he
    exact Matrix.GeneralLinearGroup.det_ne_zero g (by simp [Matrix.det_fin_two, h₀, h₁])
  have hprod : g.val * x.val = (mulRep d z).val * g.val :=
    congrArg Units.val (show g * x = mulRep d z * g by simp [x, mul_assoc])
  rw [mulRep_val] at hprod
  have h₀ := congrArg (fun A => A 0 0) hprod
  have h₁ := congrArg (fun A => A 1 0) hprod
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
  have he : x.val 1 0 = z.val.im * Algebra.norm F w / g.val.det := by
    rw [eq_div_iff (Matrix.GeneralLinearGroup.det_ne_zero g), Matrix.det_fin_two,
      norm_eq, QuadraticAlgebra.norm_def]
    dsimp [w]
    linear_combination g.val 0 0 * h₁ - g.val 1 0 * h₀
  have hn : normWeight d (Algebra.norm F w) = 1 := sign_norm (Units.mk0 w hw)
  change normWeight d (x.val 1 0) = _
  rw [he, sign_div h _ (Matrix.GeneralLinearGroup.det_ne_zero g), sign_mul h, hn, mul_one,
    ← Matrix.GeneralLinearGroup.val_det_apply, normWeight_unit]
  rfl

private theorem kills_centralizer (h : (normSubgroup d).index = 2)
    {z : (Extension d)ˣ} (hz : z.val.im ≠ 0) :
    (TwistedSpace.ofAut (MulEquiv.refl _)).centralizer (mulRep d z) ≤ (detTwist h).ker := by
  rw [centralizer_eq hz]
  rintro _ ⟨w, rfl⟩
  apply MonoidHom.mem_ker.mpr
  apply Units.ext
  change normSign (Extension d) (Matrix.GeneralLinearGroup.det (mulRep d w)) = 1
  rw [← normWeight_unit, Matrix.GeneralLinearGroup.val_det_apply, det_mulRep, sign_norm]

private theorem detTwist_ne_one (h : (normSubgroup d).index = 2) : detTwist h ≠ 1 := by
  obtain ⟨a, ha, -⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp h
  obtain ⟨g, hg⟩ := Matrix.GeneralLinearGroup.det_surjective (n := Fin 2) a
  intro he
  have hv : normSign (Extension d) (Matrix.GeneralLinearGroup.det g) = 1 :=
    congrArg (fun χ : GL (Fin 2) F →* ℂˣ => (χ g : ℂ)) he
  unfold normSubgroup at ha
  rw [hg, normSign, ite_eq_right ha] at hv
  norm_num at hv

private theorem detTwist_sq (h : (normSubgroup d).index = 2) (g : GL (Fin 2) F) :
    detTwist h g ^ 2 = 1 := by
  apply Units.ext
  rw [sq, Units.val_mul, ← sq]
  change normSign (Extension d) (Matrix.GeneralLinearGroup.det g) ^ 2 = 1
  rw [normSign]
  split <;> norm_num

private theorem normOne_eq (v : AbsoluteValue F ℝ) (L : ℂ) (r : (Extension d)ˣ) (w : Torus d) :
    mulRep d w.val = toGL (llEmbed w) ∧ llWeight v L r w.val = llFactor v L r w := by
  have hn : Algebra.norm F w.val.val = 1 := congrArg Units.val (MonoidHom.mem_ker.mp w.property)
  refine ⟨Units.ext (mulRep_val w.val), ?_⟩
  simp [llWeight, llFactor, discr, hn]

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

private theorem orbital_eq (h : (normSubgroup d).index = 2) (v : AbsoluteValue F ℝ) (L : ℂ)
    {r z : (Extension d)ˣ} (hr : r.val.im ≠ 0) (hz : z.val.im ≠ 0)
    [TopologicalSpace F] [IsTopologicalRing F] [SecondCountableTopology F]
    [MeasurableSpace (GL (Fin 2) F)] [BorelSpace (GL (Fin 2) F)] (dg : Measure (GL (Fin 2) F))
    (m : OrbitMeasure dg ((TwistedSpace.ofAut (MulEquiv.refl _)).centralizer (mulRep d z)))
    (f : GL (Fin 2) F → ℂ) :
    llWeight v L r z * twistedOrbitalIntegral (MulEquiv.refl _) (mulRep d z) m (detTwist h) f =
      L * normWeight d r.val.im * discr v z * orbitalIntegral (mulRep d z) m (entryWeight d f) := by
  let B := TwistedSpace.ofAut (MulEquiv.refl (GL (Fin 2) F))
  let y := mulRep d z
  have hu : B.centralizer y ≤ (1 : GL (Fin 2) F →* ℂˣ).ker := fun _ _ => rfl
  have hk : B.centralizer y ≤ (detTwist h).ker := kills_centralizer h hz
  have he (q : LeftQuotient (B.centralizer y)) :
      weightedOrbit B y le_rfl 1 (entryWeight d f) q =
        normWeight d z.val.im * weightedOrbit B y le_rfl (detTwist h) f q := by
    induction q using Quotient.inductionOn with
    | h g =>
      simp only [weightedOrbit, dite_eq_left hu, dite_eq_left hk, descend_mk,
        MonoidHom.one_apply, Units.val_one, one_mul, entryWeight]
      change normWeight d ((g⁻¹ * mulRep d z * g).val 1 0) * _ = _
      rw [lowerLeft_sign h, mul_assoc]
  change llWeight v L r z * (∫ q, weightedOrbit B y le_rfl (detTwist h) f q ∂m.ν) =
    L * normWeight d r.val.im * discr v z * (∫ q, weightedOrbit B y le_rfl 1 (entryWeight d f) q ∂m.ν)
  simp_rw [he]
  rw [integral_const_mul, llWeight, sign_div h _ hr]
  ring

/-- The full regular orbit and determinant-twisted integral in the quadratic model. -/
theorem quadraticGL2 : QuadraticGL2Statement := by
  refine ⟨?_, realIndex, ?_⟩
  · intro K _ _ _ _ _ a ha
    have hn : a ≠ 0 := fun he => ha.out ⟨0, by rw [he, zero_mul]⟩
    let := (isQuadraticInvolution_quadraticAlgebraConj hn).isGalois
    exact index_range_norm_eq_two (F := K) (E := Extension a)
      (Algebra.IsQuadraticExtension.finrank_eq_two K _)
  · intro K _ _ a _ h
    refine ⟨detTwist_ne_one h, detTwist_sq h, fun v L r hr =>
      ⟨normOne_eq v L r, fun z hz => ⟨centralizer_eq hz, kills_centralizer h hz,
        trace_det_iff hz, lowerLeft_sign h z, ?_⟩⟩⟩
    intro _ _ _ _ _ dg _ m f
    exact orbital_eq h v L hr hz dg m f

end Langlands.Endoscopy.Transfer.QuadraticGL2
