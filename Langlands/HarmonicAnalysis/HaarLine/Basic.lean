import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.CompactlySupported
import Mathlib.LinearAlgebra.Contraction
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The complex line of Haar measures

For a locally compact group `H`, `Mes H` is the complex line spanned by the Haar measures
(Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, p. 35).
It is realized inside the algebraic dual of `C_c(H, ℂ)`: a left Haar measure `μ` gives the
integration functional `f ↦ ∫ f dμ`, and `Mes H` is the complex span of these functionals.
Each Haar measure gives a vector `vec H μ`, a coordinate isomorphism `coord H μ : Mes H ≃ ℂ`
and a dual vector; any two choices differ by Mathlib's `haarScalarFactor`. Tests and
distributions are tensored with the line and its dual, and the invariant pairing is computed
in the coordinates of any Haar measure.
-/

noncomputable section

namespace Langlands.HarmonicAnalysis.HaarLine

open MeasureTheory MeasureTheory.Measure TensorProduct
open scoped CompactlySupported NNReal

universe u v w

/-! ## Coordinates on a complex line -/

section SpanCoord

variable {L : Type v} [AddCommGroup L] [Module ℂ L]

/-- The coordinate isomorphism `L ≃ ℂ` of a complex vector space spanned by a nonzero vector
`e`: it sends `c • e` to `c`. -/
def spanCoord (e : L) (he : e ≠ 0) (hspan : ∀ x : L, ∃ c : ℂ, c • e = x) : L ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℂ L e)
    ⟨smul_left_injective ℂ he, hspan⟩).symm

variable (e : L) (he : e ≠ 0) (hspan : ∀ x : L, ∃ c : ℂ, c • e = x)

@[simp] theorem spanCoord_symm_apply (c : ℂ) : (spanCoord e he hspan).symm c = c • e := rfl

@[simp] theorem spanCoord_smul (c : ℂ) : spanCoord e he hspan (c • e) = c := by
  rw [← spanCoord_symm_apply e he hspan c, LinearEquiv.apply_symm_apply]

@[simp] theorem spanCoord_self : spanCoord e he hspan e = 1 := by
  simpa using spanCoord_smul e he hspan 1

@[simp] theorem spanCoord_smul_self (x : L) : spanCoord e he hspan x • e = x := by
  rw [← spanCoord_symm_apply e he hspan, LinearEquiv.symm_apply_apply]

end SpanCoord

/-! ## Haar integration functionals -/

section Functional

variable (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- Integration of compactly supported continuous complex functions against a measure that is
finite on compact sets. -/
def integralFunctional (μ : Measure H) [IsFiniteMeasureOnCompacts μ] :
    C_c(H, ℂ) →ₗ[ℂ] ℂ where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := by
    simp only [CompactlySupportedContinuousMap.add_apply]
    exact integral_add (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport)
      (g.continuous.integrable_of_hasCompactSupport g.hasCompactSupport)
  map_smul' c f := by
    simp only [CompactlySupportedContinuousMap.smul_apply, RingHom.id_apply]
    exact integral_smul c _

omit [Group H] [IsTopologicalGroup H] in
@[simp] theorem integralFunctional_apply (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    (f : C_c(H, ℂ)) : integralFunctional H μ f = ∫ x, f x ∂μ := rfl

variable {H}

/-- **Change of Haar measure for a test.** For left invariant measures finite on compact sets,
`∫ f dμ' = c(μ', μ) ∫ f dμ` for every `f ∈ C_c(H, ℂ)`, where `c(μ', μ)` is Mathlib's
`haarScalarFactor μ' μ`. -/
theorem integral_eq_haarScalarFactor_mul (μ' μ : Measure H) [IsHaarMeasure μ]
    [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ'] (f : C_c(H, ℂ)) :
    ∫ x, f x ∂μ' = (haarScalarFactor μ' μ : ℂ) * ∫ x, f x ∂μ := by
  have hf : Integrable f μ := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hf' : Integrable f μ' := f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport
  have hre := integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ' μ
    (f := fun x => (f x).re) (Complex.continuous_re.comp f.continuous)
    (f.hasCompactSupport.comp_left Complex.zero_re)
  have him := integral_isMulLeftInvariant_eq_smul_of_hasCompactSupport μ' μ
    (f := fun x => (f x).im) (Complex.continuous_im.comp f.continuous)
    (f.hasCompactSupport.comp_left Complex.zero_im)
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at hre him
  have h1 := integral_re hf'
  have h2 := integral_re hf
  have h3 := integral_im hf'
  have h4 := integral_im hf
  simp only [RCLike.re_to_complex, RCLike.im_to_complex] at h1 h2 h3 h4
  apply Complex.ext
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← h1, ← h2,
      hre]
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← h3, ← h4,
      him]

/-- The integration functionals of two left invariant measures differ by `haarScalarFactor`. -/
theorem integralFunctional_eq_smul (μ' μ : Measure H) [IsHaarMeasure μ]
    [IsFiniteMeasureOnCompacts μ'] [IsMulLeftInvariant μ'] :
    integralFunctional H μ' = (haarScalarFactor μ' μ : ℂ) • integralFunctional H μ := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.smul_apply, integralFunctional_apply, integralFunctional_apply, smul_eq_mul,
    integral_eq_haarScalarFactor_mul μ' μ f]

/-- A Haar measure integrates some compactly supported continuous function to a nonzero
number. -/
theorem exists_integral_ne_zero [LocallyCompactSpace H] (μ : Measure H) [IsHaarMeasure μ] :
    ∃ f : C_c(H, ℂ), ∫ x, f x ∂μ ≠ 0 := by
  obtain ⟨g, hgc, hg0, hg1⟩ := exists_continuous_nonneg_pos (1 : H)
  refine ⟨⟨⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩,
    hgc.comp_left Complex.ofReal_zero⟩, ?_⟩
  change ∫ x, (g x : ℂ) ∂μ ≠ 0
  rw [integral_complex_ofReal]
  exact_mod_cast (g.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero hgc hg0 hg1).ne'

end Functional

/-! ## The line `Mes H` -/

section Line

variable (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]

/-- **The line of Haar measures** `Mes(H)`: the complex span, inside the algebraic dual of
`C_c(H, ℂ)`, of the integration functionals of the left Haar measures on `H`. -/
def Mes : Submodule ℂ (C_c(H, ℂ) →ₗ[ℂ] ℂ) :=
  Submodule.span ℂ {φ | ∃ (μ : Measure H) (_ : μ.IsHaarMeasure), integralFunctional H μ = φ}

/-- The vector of `Mes H` carried by a Haar measure `μ`: integration against `μ`. -/
def vec (μ : Measure H) [μ.IsHaarMeasure] : Mes H :=
  ⟨integralFunctional H μ, Submodule.subset_span ⟨μ, inferInstance, rfl⟩⟩

omit [IsTopologicalGroup H] in
@[simp] theorem vec_apply (μ : Measure H) [μ.IsHaarMeasure] (f : C_c(H, ℂ)) :
    (vec H μ : C_c(H, ℂ) →ₗ[ℂ] ℂ) f = ∫ x, f x ∂μ := rfl

/-- **Transition law for vectors**: `vec μ' = c(μ', μ) • vec μ`. -/
theorem vec_eq_smul (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] :
    vec H μ' = (haarScalarFactor μ' μ : ℂ) • vec H μ :=
  Subtype.ext (integralFunctional_eq_smul μ' μ)

/-- Rescaling a Haar measure by a nonzero `c ≥ 0` rescales its vector by `c`. -/
theorem vec_nnreal_smul [LocallyCompactSpace H] (μ : Measure H) [μ.IsHaarMeasure] {c : ℝ≥0}
    (hc : c ≠ 0) :
    haveI : (c • μ).IsHaarMeasure := IsHaarMeasure.nnreal_smul μ hc
    vec H (c • μ) = (c : ℂ) • vec H μ := by
  have : (c • μ).IsHaarMeasure := IsHaarMeasure.nnreal_smul μ hc
  rw [vec_eq_smul H (c • μ) μ, haarScalarFactor_smul, haarScalarFactor_self, smul_eq_mul,
    mul_one]

/-- Every element of `Mes H` is a complex multiple of the vector of a given Haar measure. -/
theorem exists_smul_vec_eq (μ : Measure H) [μ.IsHaarMeasure] (x : Mes H) :
    ∃ c : ℂ, c • vec H μ = x := by
  have hle : Mes H ≤ ℂ ∙ integralFunctional H μ := by
    refine Submodule.span_le.mpr ?_
    rintro φ ⟨μ', hμ', rfl⟩
    exact Submodule.mem_span_singleton.mpr
      ⟨haarScalarFactor μ' μ, (integralFunctional_eq_smul μ' μ).symm⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hle x.property)
  exact ⟨c, Subtype.ext hc⟩

variable [LocallyCompactSpace H]

/-- The vector of a Haar measure is nonzero. -/
theorem vec_ne_zero (μ : Measure H) [μ.IsHaarMeasure] : vec H μ ≠ 0 := by
  intro h
  obtain ⟨f, hf⟩ := exists_integral_ne_zero μ
  apply hf
  have := congrArg (fun x : Mes H => (x : C_c(H, ℂ) →ₗ[ℂ] ℂ) f) h
  simpa using this

/-- **The coordinate of a Haar measure** `μ`: the linear isomorphism `Mes H ≃ ℂ` sending
`c • vec μ` to `c`. -/
def coord (μ : Measure H) [μ.IsHaarMeasure] : Mes H ≃ₗ[ℂ] ℂ :=
  spanCoord (vec H μ) (vec_ne_zero H μ) (exists_smul_vec_eq H μ)

@[simp] theorem coord_vec_self (μ : Measure H) [μ.IsHaarMeasure] : coord H μ (vec H μ) = 1 :=
  spanCoord_self _ _ _

@[simp] theorem coord_smul_vec (μ : Measure H) [μ.IsHaarMeasure] (c : ℂ) :
    coord H μ (c • vec H μ) = c :=
  spanCoord_smul _ _ _ c

@[simp] theorem coord_symm_apply (μ : Measure H) [μ.IsHaarMeasure] (c : ℂ) :
    (coord H μ).symm c = c • vec H μ := rfl

/-- Every `x ∈ Mes H` is `coord μ x • vec μ`. -/
@[simp] theorem coord_smul_vec_self (μ : Measure H) [μ.IsHaarMeasure] (x : Mes H) :
    coord H μ x • vec H μ = x :=
  spanCoord_smul_self _ _ _ x

/-- The coordinate of `vec μ'` in the coordinate of `μ` is `c(μ', μ)`. -/
theorem coord_vec (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] :
    coord H μ (vec H μ') = haarScalarFactor μ' μ := by
  rw [vec_eq_smul H μ' μ, coord_smul_vec]

/-- **Transition law for coordinates**: `coord μ x = c(μ', μ) * coord μ' x`. -/
theorem coord_eq_mul (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] (x : Mes H) :
    coord H μ x = haarScalarFactor μ' μ * coord H μ' x := by
  conv_lhs => rw [← coord_smul_vec_self H μ' x]
  rw [map_smul, coord_vec, smul_eq_mul, mul_comm]

/-- **One-dimensionality** of the line of Haar measures. -/
theorem finrank_mes : Module.finrank ℂ (Mes H) = 1 :=
  (coord H (haar : Measure H)).finrank_eq.trans (Module.finrank_self ℂ)

/-! ## The dual line -/

/-- The dual line `Mes(H)^*`. -/
abbrev Dual := Module.Dual ℂ (Mes H)

/-- The dual vector of a Haar measure: the coordinate functional of `μ`. -/
def dualVec (μ : Measure H) [μ.IsHaarMeasure] : Dual H := (coord H μ).toLinearMap

@[simp] theorem dualVec_apply (μ : Measure H) [μ.IsHaarMeasure] (x : Mes H) :
    dualVec H μ x = coord H μ x := rfl

theorem dualVec_vec_self (μ : Measure H) [μ.IsHaarMeasure] : dualVec H μ (vec H μ) = 1 := by
  simp

/-- A functional on `Mes H` is determined by its value at `vec μ`:
`λ x = coord μ x * λ (vec μ)`. -/
theorem dual_apply_eq (μ : Measure H) [μ.IsHaarMeasure] (l : Dual H) (x : Mes H) :
    l x = coord H μ x * l (vec H μ) := by
  conv_lhs => rw [← coord_smul_vec_self H μ x]
  rw [map_smul, smul_eq_mul]

theorem exists_smul_dualVec_eq (μ : Measure H) [μ.IsHaarMeasure] (l : Dual H) :
    ∃ c : ℂ, c • dualVec H μ = l :=
  ⟨l (vec H μ), LinearMap.ext fun x => by
    rw [LinearMap.smul_apply, dualVec_apply, smul_eq_mul, dual_apply_eq H μ l x, mul_comm]⟩

theorem dualVec_ne_zero (μ : Measure H) [μ.IsHaarMeasure] : dualVec H μ ≠ 0 := by
  intro h
  have := dualVec_vec_self H μ
  rw [h, LinearMap.zero_apply] at this
  exact zero_ne_one this

/-- The coordinate of the dual line attached to `μ`: `λ ↦ λ (vec μ)`. -/
def dualCoord (μ : Measure H) [μ.IsHaarMeasure] : Dual H ≃ₗ[ℂ] ℂ :=
  spanCoord (dualVec H μ) (dualVec_ne_zero H μ) (exists_smul_dualVec_eq H μ)

@[simp] theorem dualCoord_apply (μ : Measure H) [μ.IsHaarMeasure] (l : Dual H) :
    dualCoord H μ l = l (vec H μ) := by
  obtain ⟨c, rfl⟩ := exists_smul_dualVec_eq H μ l
  rw [dualCoord, spanCoord_smul, LinearMap.smul_apply, dualVec_vec_self, smul_eq_mul, mul_one]

@[simp] theorem dualCoord_dualVec_self (μ : Measure H) [μ.IsHaarMeasure] :
    dualCoord H μ (dualVec H μ) = 1 := by
  simp

/-- **Transition law for dual vectors**: `c(μ', μ) • dualVec μ' = dualVec μ`. -/
theorem smul_dualVec_eq (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] :
    (haarScalarFactor μ' μ : ℂ) • dualVec H μ' = dualVec H μ :=
  LinearMap.ext fun x => by
    rw [LinearMap.smul_apply, dualVec_apply, dualVec_apply, smul_eq_mul, coord_eq_mul H μ' μ]

omit [LocallyCompactSpace H] in
theorem haarScalarFactor_ne_zero (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] :
    (haarScalarFactor μ' μ : ℂ) ≠ 0 := by
  exact_mod_cast (haarScalarFactor_pos_of_isHaarMeasure μ' μ).ne'

/-- `dualVec μ' = c(μ', μ)⁻¹ • dualVec μ`. -/
theorem dualVec_eq_inv_smul (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] :
    dualVec H μ' = (haarScalarFactor μ' μ : ℂ)⁻¹ • dualVec H μ := by
  rw [← smul_dualVec_eq H μ' μ, smul_smul, inv_mul_cancel₀ (haarScalarFactor_ne_zero H μ' μ),
    one_smul]

/-- **Transition law for dual coordinates**: `dualCoord μ' λ = c(μ', μ) * dualCoord μ λ`. -/
theorem dualCoord_eq_mul (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure] (l : Dual H) :
    dualCoord H μ' l = haarScalarFactor μ' μ * dualCoord H μ l := by
  rw [dualCoord_apply, dualCoord_apply, vec_eq_smul H μ' μ, map_smul, smul_eq_mul]

/-- The dual line is one-dimensional. -/
theorem finrank_dual : Module.finrank ℂ (Dual H) = 1 :=
  (dualCoord H (haar : Measure H)).finrank_eq.trans (Module.finrank_self ℂ)

/-- The evaluation `Mes(H)^* ⊗ Mes(H) → ℂ`. -/
def eval : Dual H ⊗[ℂ] Mes H →ₗ[ℂ] ℂ := contractLeft ℂ (Mes H)

omit [IsTopologicalGroup H] [LocallyCompactSpace H] in
@[simp] theorem eval_tmul(l : Dual H) (x : Mes H) : eval H (l ⊗ₜ x) = l x :=
  contractLeft_apply l x

/-- In the coordinates of any Haar measure the evaluation is the product of the coordinates. -/
theorem eval_tmul_eq_mul (μ : Measure H) [μ.IsHaarMeasure] (l : Dual H) (x : Mes H) :
    eval H (l ⊗ₜ x) = dualCoord H μ l * coord H μ x := by
  rw [eval_tmul, dual_apply_eq H μ l x, dualCoord_apply, mul_comm]

/-! ## Tests and distributions with values in the lines -/

variable (V : Type v) [AddCommGroup V] [Module ℂ V] (D : Type w) [AddCommGroup D] [Module ℂ D]

/-- The coordinate isomorphism `V ⊗ Mes(H) ≃ V` of a Haar measure: `f ⊗ x ↦ coord μ x • f`. -/
def testCoord (μ : Measure H) [μ.IsHaarMeasure] : V ⊗[ℂ] Mes H ≃ₗ[ℂ] V :=
  (TensorProduct.congr (LinearEquiv.refl ℂ V) (coord H μ)).trans (TensorProduct.rid ℂ V)

@[simp] theorem testCoord_tmul (μ : Measure H) [μ.IsHaarMeasure] (f : V) (x : Mes H) :
    testCoord H V μ (f ⊗ₜ x) = coord H μ x • f := by
  simp [testCoord]

@[simp] theorem testCoord_symm_apply (μ : Measure H) [μ.IsHaarMeasure] (f : V) :
    (testCoord H V μ).symm f = f ⊗ₜ vec H μ := by
  apply (testCoord H V μ).injective
  rw [LinearEquiv.apply_symm_apply, testCoord_tmul, coord_vec_self, one_smul]

/-- **Transition law for tests**: `testCoord μ y = c(μ', μ) • testCoord μ' y`. -/
theorem testCoord_eq_smul (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (y : V ⊗[ℂ] Mes H) :
    testCoord H V μ y = (haarScalarFactor μ' μ : ℂ) • testCoord H V μ' y := by
  induction y using TensorProduct.inductionOn with
  | tmul f x => rw [testCoord_tmul, testCoord_tmul, coord_eq_mul H μ' μ, smul_smul]
  | add y z hy hz => rw [map_add, map_add, hy, hz, smul_add]

/-- The coordinate isomorphism `D ⊗ Mes(H)^* ≃ D` of a Haar measure:
`d ⊗ λ ↦ λ (vec μ) • d`. -/
def distCoord (μ : Measure H) [μ.IsHaarMeasure] : D ⊗[ℂ] Dual H ≃ₗ[ℂ] D :=
  (TensorProduct.congr (LinearEquiv.refl ℂ D) (dualCoord H μ)).trans (TensorProduct.rid ℂ D)

@[simp] theorem distCoord_tmul (μ : Measure H) [μ.IsHaarMeasure] (d : D) (l : Dual H) :
    distCoord H D μ (d ⊗ₜ l) = l (vec H μ) • d := by
  simp [distCoord]

@[simp] theorem distCoord_symm_apply (μ : Measure H) [μ.IsHaarMeasure] (d : D) :
    (distCoord H D μ).symm d = d ⊗ₜ dualVec H μ := by
  apply (distCoord H D μ).injective
  rw [LinearEquiv.apply_symm_apply, distCoord_tmul, dualVec_vec_self, one_smul]

/-- **Transition law for distributions**: `distCoord μ' x = c(μ', μ) • distCoord μ x`. -/
theorem distCoord_eq_smul (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (x : D ⊗[ℂ] Dual H) :
    distCoord H D μ' x = (haarScalarFactor μ' μ : ℂ) • distCoord H D μ x := by
  induction x using TensorProduct.inductionOn with
  | tmul d l =>
    rw [distCoord_tmul, distCoord_tmul, vec_eq_smul H μ' μ, map_smul, smul_eq_mul, smul_smul]
  | add y z hy hz => rw [map_add, map_add, hy, hz, smul_add]

variable {V D}

/-- **The invariant pairing** of `D ⊗ Mes(H)^*` with `V ⊗ Mes(H)` defined by a pairing
`P : D × V → ℂ`: `(d ⊗ λ, f ⊗ x) ↦ P d f * λ x`. No Haar measure is chosen. -/
def pairing (P : D →ₗ[ℂ] V →ₗ[ℂ] ℂ) : (D ⊗[ℂ] Dual H) →ₗ[ℂ] (V ⊗[ℂ] Mes H) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ
    (fun d l => TensorProduct.lift ((LinearMap.mul ℂ ℂ).compl₁₂ (P d) l))
    (fun d₁ d₂ l => TensorProduct.ext' fun f x => by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', map_add])
    (fun c d l => TensorProduct.ext' fun f x => by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', map_smul, smul_eq_mul, mul_assoc])
    (fun d l₁ l₂ => TensorProduct.ext' fun f x => by
      simp only [LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', mul_add])
    (fun c d l => TensorProduct.ext' fun f x => by
      simp only [LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', smul_eq_mul]
      ring))

omit [IsTopologicalGroup H] [LocallyCompactSpace H] in
@[simp] theorem pairing_tmul_tmul (P : D →ₗ[ℂ] V →ₗ[ℂ] ℂ) (d : D) (l : Dual H) (f : V)
    (x : Mes H) : pairing H P (d ⊗ₜ l) (f ⊗ₜ x) = P d f * l x := by
  simp [pairing, LinearMap.compl₁₂_apply]

/-- **Coordinate cancellation in the invariant pairing.** For every Haar measure `μ`, the
invariant pairing is computed by pairing the `μ`-coordinates of both arguments. Changing `μ`
multiplies the test coordinate by `c(μ', μ)⁻¹` and the distribution coordinate by `c(μ', μ)`
(`testCoord_eq_smul`, `distCoord_eq_smul`), and the factors cancel. -/
theorem pairing_eq_coord (P : D →ₗ[ℂ] V →ₗ[ℂ] ℂ) (μ : Measure H) [μ.IsHaarMeasure]
    (x : D ⊗[ℂ] Dual H) (y : V ⊗[ℂ] Mes H) :
    pairing H P x y = P (distCoord H D μ x) (testCoord H V μ y) := by
  induction x using TensorProduct.inductionOn with
  | add x₁ x₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, map_add, map_add,
      LinearMap.add_apply]
  | tmul d l =>
    induction y using TensorProduct.inductionOn with
    | add y₁ y₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, map_add]
    | tmul f x =>
      rw [pairing_tmul_tmul, distCoord_tmul, testCoord_tmul, map_smul, map_smul,
        LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, dual_apply_eq H μ l x]
      ring

/-- The pairing of coordinates does not depend on the Haar measure. -/
theorem pairing_coord_eq (P : D →ₗ[ℂ] V →ₗ[ℂ] ℂ) (μ μ' : Measure H) [μ.IsHaarMeasure]
    [μ'.IsHaarMeasure] (x : D ⊗[ℂ] Dual H) (y : V ⊗[ℂ] Mes H) :
    P (distCoord H D μ x) (testCoord H V μ y) = P (distCoord H D μ' x) (testCoord H V μ' y) := by
  rw [← pairing_eq_coord, ← pairing_eq_coord]

/-! ## Integration of tests -/

/-- **Integration on `C_c(H, ℂ) ⊗ Mes(H)`**: `f ⊗ x ↦ x(f)`. It is defined without choosing a
Haar measure. -/
def integrate : C_c(H, ℂ) ⊗[ℂ] Mes H →ₗ[ℂ] ℂ := TensorProduct.lift (Mes H).subtype.flip

omit [IsTopologicalGroup H] [LocallyCompactSpace H] in
@[simp] theorem integrate_tmul (f : C_c(H, ℂ)) (x : Mes H) :
    integrate H (f ⊗ₜ x) = (x : C_c(H, ℂ) →ₗ[ℂ] ℂ) f := rfl

omit [IsTopologicalGroup H] [LocallyCompactSpace H] in
theorem integrate_tmul_vec (μ : Measure H) [μ.IsHaarMeasure] (f : C_c(H, ℂ)) :
    integrate H (f ⊗ₜ vec H μ) = ∫ x, f x ∂μ := rfl

/-- In the coordinates of a Haar measure `μ`, `integrate` is integration against `μ`. -/
theorem integrate_eq (μ : Measure H) [μ.IsHaarMeasure] (y : C_c(H, ℂ) ⊗[ℂ] Mes H) :
    integrate H y = ∫ x, testCoord H (C_c(H, ℂ)) μ y x ∂μ := by
  change integrate H y = integralFunctional H μ (testCoord H (C_c(H, ℂ)) μ y)
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => rw [map_add, hy, hz, map_add, map_add]
  | tmul f x =>
    conv_lhs => rw [← coord_smul_vec_self H μ x]
    rw [testCoord_tmul, map_smul, integrate_tmul, Submodule.coe_smul, LinearMap.smul_apply,
      vec_apply, integralFunctional_apply]

omit [LocallyCompactSpace H] in
/-- **Change of Haar measure for a test** in the line: `f ⊗ vec μ' = c(μ', μ) • (f ⊗ vec μ)`
and the integrals agree accordingly. -/
theorem tmul_vec_eq_smul (μ' μ : Measure H) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (f : C_c(H, ℂ)) :
    f ⊗ₜ[ℂ] vec H μ' = (haarScalarFactor μ' μ : ℂ) • (f ⊗ₜ[ℂ] vec H μ) := by
  rw [vec_eq_smul H μ' μ, TensorProduct.tmul_smul]

end Line

end Langlands.HarmonicAnalysis.HaarLine
