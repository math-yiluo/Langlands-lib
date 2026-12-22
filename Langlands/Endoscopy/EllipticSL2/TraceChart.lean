import Langlands.Endoscopy.EllipticSL2.UnipotentAverage

/-! # The first row and trace as coordinates for elliptic integrals -/

noncomputable section

open scoped MatrixGroups Topology
open Filter

namespace Langlands.Endoscopy.EllipticSL2

variable {F : Type} [NormedField F] {d : F}

open Classical in
/-- Matrix of trace `τ` with first row `A,y` on the chart `y ≠ 0`, extended by one off it. -/
def upperChart (τ A y : F) : SL(2, F) :=
  if hy : y ≠ 0 then
    ⟨!![A, y; (A * (τ - A) - 1) / y, τ - A], by
      rw [Matrix.det_fin_two]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      field_simp
      ring⟩
  else 1

theorem upperChart_val (τ A y : F) (hy : y ≠ 0) :
    (upperChart τ A y).val = !![A, y; (A * (τ - A) - 1) / y, τ - A] := by
  erw [upperChart, dite_eq_left hy]

theorem upperChart_row (τ A y : F) (hy : y ≠ 0) :
    ((upperChart τ A y).val 0 0, (upperChart τ A y).val 0 1) = (A,y) := by
  rw [upperChart_val _ _ _ hy]
  rfl

theorem upperChart_eq (δ : SL(2, F)) (hy : δ.val 0 1 ≠ 0) :
    upperChart δ.val.trace (δ.val 0 0) (δ.val 0 1) = δ := by
  have he : δ.val 0 0 * δ.val 1 1 - 1 = δ.val 1 0 * δ.val 0 1 := by
    have h := δ.property
    rw [Matrix.det_fin_two] at h
    linear_combination h
  apply Subtype.ext
  rw [upperChart_val _ _ _ hy, Matrix.trace_fin_two, add_sub_cancel_left, he,
    mul_div_cancel_right₀ _ hy]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem upperChart_continuousAt {τ : F} {p : F × F} (hy : p.2 ≠ 0) :
    ContinuousAt (fun q : F × (F × F) => upperChart q.1 q.2.1 q.2.2) (τ,p) := by
  apply Matrix.SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.continuousAt_iff.mpr
  let B := fun q : F × (F × F) =>
    !![q.2.1,q.2.2; (q.2.1 * (q.1 - q.2.1) - 1) / q.2.2, q.1 - q.2.1]
  have hb : ContinuousAt B (τ,p) := by
    apply continuousAt_pi.mpr
    intro i
    apply continuousAt_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [B] <;> fun_prop (disch := exact hy)
  apply hb.congr_of_eventuallyEq
  have hs : Continuous (fun q : F × (F × F) => q.2.2) := continuous_snd.comp continuous_snd
  filter_upwards [hs.continuousAt.eventually (eventually_ne_nhds hy)] with q hq
  exact upperChart_val _ _ _ hq

theorem upperChart_eventually_eq (τ : F) {f : SL(2, F) → ℂ} (hf : IsLocallyConstant f)
    (hc : HasCompactSupport f) (hu : ∀ δ : SL(2, F), δ.val 0 1 = 0 → f δ = 0) :
    ∀ᶠ t in 𝓝 τ, ∀ δ : SL(2, F), δ.val.trace = t →
      f δ = f (upperChart τ (δ.val 0 0) (δ.val 0 1)) := by
  let row := fun δ : SL(2, F) => (δ.val 0 0, δ.val 0 1)
  let K := row '' tsupport f
  have hk : IsCompact K := hc.image (show Continuous row by unfold row; fun_prop)
  have h₁ : ∀ᶠ t in 𝓝 τ, ∀ p ∈ K, f (upperChart t p.1 p.2) = f (upperChart τ p.1 p.2) := by
    apply hk.eventually_forall_of_forall_eventually
    rintro p ⟨δ,hδ,rfl⟩
    have hy : (row δ).2 ≠ 0 := by
      intro hy
      refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hδ
      filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp hf δ] with x hx
      exact hx.trans (hu δ hy)
    have ha := (IsLocallyConstant.iff_eventually_eq _).mp hf (upperChart τ (row δ).1 (row δ).2)
    have hq := upperChart_continuousAt (τ := τ) hy
    have hr : Continuous (fun q : F × (F × F) => (τ,q.2)) := continuous_const.prodMk continuous_snd
    have hr' := hr.continuousAt (x := (τ,row δ))
    filter_upwards [hq.eventually ha, hr'.eventually (hq.eventually ha)] with q h h'
    exact h.trans h'.symm
  filter_upwards [h₁] with t ht
  rintro δ rfl
  by_cases hy : δ.val 0 1 = 0
  · simp [hu δ hy, upperChart, hy, hu 1 (by rfl)]
  by_cases hm : row δ ∈ K
  · exact (congrArg f (upperChart_eq δ hy)).symm.trans (ht _ hm)
  have hd : δ ∉ tsupport f := fun h => hm ⟨_,h,rfl⟩
  have hb : upperChart τ (δ.val 0 0) (δ.val 0 1) ∉ tsupport f :=
    fun h => hm ⟨_, h, upperChart_row _ _ _ hy⟩
  rw [image_eq_zero_of_notMem_tsupport hd, image_eq_zero_of_notMem_tsupport hb]

/-- The two entries of the first row of the conjugate of the trace-zero generator. -/
def generatorRow (d : F) (x : SL(2, F)) : F × F :=
  (x.val 1 1 * x.val 1 0 - d * x.val 0 1 * x.val 0 0, normForm d (x.val 1 1, x.val 0 1))

theorem generatorRow_continuous (d : F) : Continuous (generatorRow d) := by
  unfold generatorRow normForm
  fun_prop

theorem generatorRow_ne_zero (d : F) [Fact (¬ IsSquare d)] (x : SL(2, F)) :
    (generatorRow d x).2 ≠ 0 := by
  intro h
  have he : (x.val 1 1, x.val 0 1) = (0 : F × F) := (normForm_eq_zero _).mp h
  have hx := x.property
  rw [Matrix.det_fin_two] at hx
  simp [show x.val 1 1 = 0 from congrArg Prod.fst he, show x.val 0 1 = 0 from congrArg Prod.snd he] at hx

theorem generatorRow_unipotent (d : F) (x : SL(2, F)) (s : F) :
    generatorRow d (x * lowerUnipotent s) =
      ((generatorRow d x).1 + s * (generatorRow d x).2, (generatorRow d x).2) := by
  simp only [generatorRow, normForm, Matrix.SpecialLinearGroup.coe_mul]
  simp [lowerUnipotent, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem generatorRow_ratio (d : F) [Fact (¬ IsSquare d)] (x : SL(2, F)) (s : F) :
    (generatorRow d (x * lowerUnipotent s)).1 / (generatorRow d (x * lowerUnipotent s)).2 =
      (generatorRow d x).1 / (generatorRow d x).2 + s := by
  simp only [generatorRow_unipotent, add_div, mul_div_cancel_right₀ _ (generatorRow_ne_zero d x)]

theorem embed_conjugate_row (w : Torus d) (x : SL(2, F)) :
    ((x⁻¹ * embed d w * x).val 0 0, (x⁻¹ * embed d w * x).val 0 1) =
      (w.val.val.re + w.val.val.im * (generatorRow d x).1, w.val.val.im * (generatorRow d x).2) := by
  have hx := x.property
  rw [Matrix.det_fin_two] at hx
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, embed_val,
    matrix_apply, generatorRow, normForm]
  simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  constructor
  · linear_combination w.val.val.re * hx
  · ring

end Langlands.Endoscopy.EllipticSL2
