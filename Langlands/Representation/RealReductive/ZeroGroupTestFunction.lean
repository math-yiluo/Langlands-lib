import Langlands.Representation.RealReductive.CompactCentreTraceTransfer
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.ZeroReductiveInnerType
import Langlands.Analysis.ContinuousCharacterReal

/-!
# Test functions and traces on `G` and on `⁰G`

Let `R : RealReductiveGroup 𝔸 G` be of inner type, `R₀ = R.zeroReductive hR` the real reductive
group `⁰G`, and `χ : A_G →* ℂˣ` a continuous character of the split component. This module
proves:

* `restrict_mem_testFunction`: the restriction to `⁰G` of `f ∈ TestFunction R χ` lies in
  `TestFunction R₀ 1`. Smoothness for the exponential charts of `R₀` follows from
  `R₀.exp Y = R.exp (ι Y)` (`coe_exp_zeroReductive`) with `ι` the linear inclusion of Lie
  algebras; compact support is transported by `zeroGroupHomeomorph`; and the covariance under
  the split component of `R₀` is empty since that group is trivial (`zeroReductive_splitComponent`).
* `extendTestFunction_mem_testFunction`, `existsUnique_restrict_eq`: every `φ ∈ TestFunction R₀ 1`
  is the restriction of exactly one `f ∈ TestFunction R χ`, namely `f(m a) = χ(a) φ(m)`. For
  smoothness, `g exp Y = (m exp₀(P₀ Y)) (a exp(P_a Y))` (`mul_exp_eq_mul`), where
  `Y = ι(P₀ Y) + P_a Y` is the decomposition `𝔤 = ⁰𝔤 ⊕ 𝔞_G` of
  `zeroLieInclusion_lieZeroProjection_add`; and `Z ↦ χ(exp Z)` on `𝔞_G` is smooth because a
  continuous homomorphism from a finite-dimensional real vector space to `ℂˣ` is the exponential
  of a linear form (`contDiff_of_continuous_of_map_add`, from
  `Langlands.ContinuousCharacterReal.exists_eq_exp` along a basis).
* `hasTraceOn_restrict_iff`: the integrated operators of `π` on `⁰G` for `μ₀.map Subtype.val`
  and of `π|⁰G` on `R₀.zeroGroup` for `μ₀` are the same, by `measurableEmbedding_zeroGroup_val`,
  so the two traces agree.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

/-- **A continuous homomorphism `(E, +) → (ℂ, ×)` on a finite-dimensional real normed space is
smooth**: along each vector `b i` of a basis it is `t ↦ exp (c_i t)`
(`Langlands.ContinuousCharacterReal.exists_eq_exp`), so it is `y ↦ ∏ exp (c_i y_i)`. -/
theorem contDiff_of_continuous_of_map_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → ℂ} (hc : Continuous ψ) (h0 : ψ 0 = 1)
    (hadd : ∀ x y, ψ (x + y) = ψ x * ψ y) : ContDiff ℝ ∞ ψ := by
  let b := Module.finBasis ℝ E
  have hk : ∀ i, ∃ c : ℂ, ∀ t : ℝ, ψ (t • b i) = Complex.exp (c * t) := fun i =>
    Langlands.ContinuousCharacterReal.exists_eq_exp
      (hc.comp (continuous_id.smul continuous_const)) (by simp only [zero_smul, h0])
      (fun s t => by simp only [add_smul, hadd])
  choose c hc' using hk
  have hsum : ∀ (s : Finset (Fin (Module.finrank ℝ E))) (x : Fin (Module.finrank ℝ E) → ℝ),
      ψ (∑ i ∈ s, x i • b i) = ∏ i ∈ s, ψ (x i • b i) := by
    intro s x
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, Finset.prod_empty, h0]
    | insert j s hj ih => rw [Finset.sum_insert hj, Finset.prod_insert hj, hadd, ih]
  have heq : ψ = fun y => ∏ i, Complex.exp (c i * (b.coord i y : ℂ)) := by
    funext y
    conv_lhs => rw [← b.sum_repr y]
    rw [hsum]
    exact Finset.prod_congr rfl fun i _ => hc' i _
  rw [heq]
  refine contDiff_prod fun i _ => Complex.contDiff_exp.comp (contDiff_const.mul ?_)
  exact Complex.ofRealCLM.contDiff.comp (LinearMap.toContinuousLinearMap (b.coord i)).contDiff

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

section Normed

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸

/-! ## The character `χ ∘ exp` of `𝔞_G` -/

/-- The function `Z ↦ χ(exp Z)` on the split component `𝔞_G` of the Lie algebra. -/
def splitCharacterExp (χ : R.splitComponent →* ℂˣ) (Z : R.lieSplitComponent) : ℂ :=
  (χ ⟨R.exp Z, R.exp_mem_splitComponent Z.2⟩ : ℂ)

/-- `Z ↦ χ(exp Z)` is smooth on `𝔞_G` for a continuous character `χ` of `A_G`. -/
theorem contDiff_splitCharacterExp (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ)) :
    ContDiff ℝ ∞ (R.splitCharacterExp χ) := by
  refine contDiff_of_continuous_of_map_add
    (hχ.comp ((R.continuous_exp.comp continuous_subtype_val).subtype_mk _)) ?_ ?_
  · have h1 : (⟨R.exp ((0 : R.lieSplitComponent) : R.lieAlgebra),
        R.exp_mem_splitComponent (0 : R.lieSplitComponent).2⟩ : R.splitComponent) = 1 :=
      Subtype.ext (by simp only [ZeroMemClass.coe_zero, R.exp_zero, OneMemClass.coe_one])
    change ((χ _ : ℂˣ) : ℂ) = 1
    rw [h1, map_one, Units.val_one]
  · intro Z Z'
    simp only [splitCharacterExp]
    rw [← Units.val_mul, ← map_mul]
    congr 2
    apply Subtype.ext
    exact R.exp_add_of_commute (R.commute_of_mem_lieSplitComponent Z.2 (Z' : R.lieAlgebra))

variable (hR : R.IsInnerType)

/-! ## Restriction of test functions -/

/-- The restriction to `⁰G` of a smooth function on `G` is smooth for the exponential charts of
`R.zeroReductive hR`. -/
theorem contMDiff_restrict {f : G → ℂ}
    (hf : letI := R.expChartedSpace; ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) :
    letI := (R.zeroReductive hR).expChartedSpace
    ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞
      (fun h : R.zeroGroup => f h) := by
  intro m
  rw [(R.zeroReductive hR).contMDiffAt_iff_contDiffAt_mul_exp]
  have hm := (R.contMDiffAt_iff_contDiffAt_mul_exp).mp (hf (m : G))
  have hι : ContDiff ℝ ∞ (fun Y : (R.zeroReductive hR).lieAlgebra => R.zeroLieInclusion hR Y) :=
    (LinearMap.toContinuousLinearMap (R.zeroLieInclusion hR).toLinearMap).contDiff
  have h := ContDiffAt.comp (0 : (R.zeroReductive hR).lieAlgebra)
    (by simpa only [map_zero] using hm) hι.contDiffAt
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
  simp only [Function.comp_apply, Subgroup.coe_mul, coe_exp_zeroReductive]

/-- **The restriction of `f ∈ C_c^∞(G, χ)` to `⁰G` lies in `C_c^∞(⁰G, 1)`.** -/
theorem restrict_mem_testFunction (χ : R.splitComponent →* ℂˣ) {f : G → ℂ}
    (hf : f ∈ TestFunction R χ) :
    (fun h : R.zeroGroup => f h) ∈ TestFunction (R.zeroReductive hR) 1 := by
  obtain ⟨hs, hc, -⟩ := hf
  refine ⟨R.contMDiff_restrict hR hs, hc.comp_homeomorph (R.zeroGroupHomeomorph hR), ?_⟩
  intro a g
  have ha : a = 1 := by
    have hb : (a : R.zeroGroup) ∈ (⊥ : Subgroup R.zeroGroup) := by
      rw [← R.zeroReductive_splitComponent hR]; exact a.2
    exact Subtype.ext (Subgroup.mem_bot.mp hb)
  subst ha
  simp

/-! ## Extension of test functions -/

/-- **Extension from `⁰G` to `G`**: `m a ↦ χ(a) φ(m)` for `m ∈ ⁰G`, `a ∈ A_G`. -/
def extendTestFunction (χ : R.splitComponent →* ℂˣ) (φ : R.zeroGroup → ℂ) : G → ℂ :=
  fun g => (χ (R.splitProjection hR g) : ℂ) * φ (R.zeroProjection hR g)

/-- The restriction of the extension of `φ` to `⁰G` is `φ`. -/
theorem extendTestFunction_restrict (χ : R.splitComponent →* ℂˣ) (φ : R.zeroGroup → ℂ) :
    (fun h : R.zeroGroup => R.extendTestFunction hR χ φ h) = φ := by
  funext h
  simp [extendTestFunction]

/-- `g exp Y = (m exp₀(P₀ Y)) (a exp(P_a Y))` for `g = m a`, `m ∈ ⁰G`, `a ∈ A_G`, where
`Y = ι(P₀ Y) + P_a Y` with `P₀ Y ∈ ⁰𝔤` and `P_a Y ∈ 𝔞_G`. -/
theorem mul_exp_eq_mul (g : G) (Y : R.lieAlgebra) :
    g * R.exp Y =
      ((R.zeroProjection hR g * (R.zeroReductive hR).exp (R.lieZeroProjection hR Y) :
          R.zeroGroup) : G) *
        ((R.splitProjection hR g * ⟨R.exp (R.lieSplitProjection Y),
          R.exp_mem_splitComponent (R.lieSplitProjection Y).2⟩ : R.splitComponent) : G) := by
  have hexp : R.exp Y = R.exp (R.zeroLieInclusion hR (R.lieZeroProjection hR Y)) *
      R.exp (R.lieSplitProjection Y) := by
    conv_lhs => rw [← R.zeroLieInclusion_lieZeroProjection_add hR Y]
    exact R.exp_add_of_commute
      (R.commute_of_mem_lieSplitComponent (R.lieSplitProjection Y).2 _).symm
  rw [Subgroup.coe_mul, Subgroup.coe_mul, coe_exp_zeroReductive, hexp]
  conv_lhs => rw [← R.zeroProjection_mul_splitProjection hR g]
  simp only [mul_assoc]
  congr 1
  rw [← mul_assoc, R.splitComponent_commute hR (R.splitProjection hR g)
    (R.exp (R.zeroLieInclusion hR (R.lieZeroProjection hR Y))), mul_assoc]

theorem extendTestFunction_mul_exp (χ : R.splitComponent →* ℂˣ) (φ : R.zeroGroup → ℂ) (g : G)
    (Y : R.lieAlgebra) :
    R.extendTestFunction hR χ φ (g * R.exp Y) =
      (χ (R.splitProjection hR g) : ℂ) * (R.splitCharacterExp χ (R.lieSplitProjection Y) *
        φ (R.zeroProjection hR g * (R.zeroReductive hR).exp (R.lieZeroProjection hR Y))) := by
  rw [R.mul_exp_eq_mul hR g Y]
  simp only [extendTestFunction]
  rw [R.zeroProjection_mul hR, R.splitProjection_mul hR]
  simp only [splitCharacterExp, map_mul, Units.val_mul, mul_assoc]

/-- The extension of a function smooth for the exponential charts of `R.zeroReductive hR` is
smooth for the exponential charts of `R`. -/
theorem contMDiff_extendTestFunction (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ)) {φ : R.zeroGroup → ℂ}
    (hφ : letI := (R.zeroReductive hR).expChartedSpace
      ContMDiff 𝓘(ℝ, (R.zeroReductive hR).lieAlgebra) 𝓘(ℝ, ℂ) ∞ φ) :
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (R.extendTestFunction hR χ φ) := by
  intro g
  rw [R.contMDiffAt_iff_contDiffAt_mul_exp]
  have hΦ := ((R.zeroReductive hR).contMDiffAt_iff_contDiffAt_mul_exp).mp
    (hφ (R.zeroProjection hR g))
  have hP₀ : ContDiff ℝ ∞ (fun Y : R.lieAlgebra => R.lieZeroProjection hR Y) :=
    (LinearMap.toContinuousLinearMap (R.lieZeroProjection hR)).contDiff
  have hPa : ContDiff ℝ ∞ (fun Y : R.lieAlgebra => R.lieSplitProjection Y) :=
    (LinearMap.toContinuousLinearMap R.lieSplitProjection).contDiff
  have h0 := ContDiffAt.comp (0 : R.lieAlgebra) (by simpa only [map_zero] using hΦ)
    hP₀.contDiffAt
  have h := contDiffAt_const (c := (χ (R.splitProjection hR g) : ℂ)).mul
    (((R.contDiff_splitCharacterExp χ hχ).comp hPa).contDiffAt.mul h0)
  refine h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun Y => ?_)
  simp only [Function.comp_apply]
  exact R.extendTestFunction_mul_exp hR χ φ g Y

/-- **The extension of `φ ∈ C_c^∞(⁰G, 1)` lies in `C_c^∞(G, χ)`.** -/
theorem extendTestFunction_mem_testFunction (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ)) {φ : R.zeroGroup → ℂ}
    (hφ : φ ∈ TestFunction (R.zeroReductive hR) 1) :
    R.extendTestFunction hR χ φ ∈ TestFunction R χ := by
  obtain ⟨hs, hc, -⟩ := hφ
  refine ⟨R.contMDiff_extendTestFunction hR χ hχ hs, ?_, fun a g => ?_⟩
  · rw [R.extendTestFunction_restrict hR χ φ]
    exact hc.comp_homeomorph (R.zeroGroupHomeomorph hR).symm
  · simp only [extendTestFunction, map_mul, zeroProjection_splitComponent,
      splitProjection_splitComponent, one_mul, Units.val_mul, mul_assoc]

include hR in
/-- A function in `C_c^∞(G, χ)` is determined by its restriction to `⁰G`:
`f(a m) = χ(a) f(m)`. -/
theorem eq_of_restrict_eq (χ : R.splitComponent →* ℂˣ) {f f' : G → ℂ}
    (hf : f ∈ TestFunction R χ) (hf' : f' ∈ TestFunction R χ)
    (h : (fun h : R.zeroGroup => f h) = fun h : R.zeroGroup => f' h) : f = f' := by
  funext g
  rw [← R.splitProjection_mul_zeroProjection hR g, hf.2.2, hf'.2.2]
  exact congrArg _ (congrFun h (R.zeroProjection hR g))

/-- **Every `φ ∈ C_c^∞(⁰G, 1)` is the restriction of exactly one `f ∈ C_c^∞(G, χ)`.** -/
theorem existsUnique_restrict_eq (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous fun a : R.splitComponent => (χ a : ℂ))
    (φ : TestFunction (R.zeroReductive hR) 1) :
    ∃! f : TestFunction R χ, (fun h : R.zeroGroup => f.val (h : G)) = φ.val := by
  refine ⟨⟨R.extendTestFunction hR χ φ.val,
    R.extendTestFunction_mem_testFunction hR χ hχ φ.2⟩,
    R.extendTestFunction_restrict hR χ φ.val, fun f' hf' => ?_⟩
  apply Subtype.ext
  refine R.eq_of_restrict_eq hR χ f'.2 (R.extendTestFunction_mem_testFunction hR χ hχ φ.2) ?_
  rw [hf', R.extendTestFunction_restrict hR χ φ.val]

end Normed

/-! ## Traces -/

variable (hR : R.IsInnerType)

/-- **Traces over `⁰G` and over `R₀.zeroGroup` agree**: the integrated operators of `π` on `⁰G`
for `μ₀.map Subtype.val` and of `π|⁰G` on `R₀.zeroGroup` for `μ₀` are the same operator, since
`Subtype.val : R₀.zeroGroup → ⁰G` is a measurable embedding. -/
theorem hasTraceOn_restrict_iff (π : HilbertRepresentation.{v, w} G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    [MeasurableSpace (R.zeroReductive hR).zeroGroup] [BorelSpace (R.zeroReductive hR).zeroGroup]
    (μ₀ : Measure (R.zeroReductive hR).zeroGroup) (f : G → ℂ) (c : ℂ) :
    HasTraceOn π.action R.zeroGroup (μ₀.map Subtype.val) f c ↔
      HasTraceOn (π.restrict R.zeroGroup).action (R.zeroReductive hR).zeroGroup μ₀
        (fun h : R.zeroGroup => f h) c := by
  have he := R.measurableEmbedding_zeroGroup_val hR
  unfold HasTraceOn HasIntegratedOperator
  refine exists_congr fun T => and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun x => ?_))
  rw [he.integrable_map_iff, he.integral_map]
  rfl

end Langlands.RealReductive.RealReductiveGroup
