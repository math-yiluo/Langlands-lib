import Langlands.Representation.Archimedean.CurveDerivativeParametrix
import Langlands.Shimura.Unitary.HarrisUnitarySmoothDifferential
import Langlands.Shimura.Unitary.HarrisUnitaryQuotientSmoothing
import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential
import Langlands.Geometry.Manifold.LinearLieGroup.ContinuousHaarDensity
import Langlands.Shimura.Unitary.HarrisUnitaryConstituentClosure

/-! # A uniform Sobolev bound on a compact quotient of the norm-one group

For a discrete subgroup `Δ` of the norm-one group `G¹` with compact quotient `Q = Δ \ G¹`, a Lie
action `π` on the smooth functions `S∞` that differentiates right translation, and a
square-integrable realization `L` with embedding `ι`, `exists_norm_le_sum_norm_smoothEmbedding`
gives finitely many words `w_j` in `𝔤¹` and constants `B_j` with
`|f(z)| ≤ ∑ⱼ B_j ‖ι(π(w_j) f)‖` for every smooth `f` and every point `z` of `Q`. See
`HarrisUnitarySmoothSobolev.md`. -/

noncomputable section

open MeasureTheory Filter Topology Set
open scoped ContDiff Matrix.Norms.Operator NNReal ENNReal CompactlySupported

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d
local notation "𝔤¹" => HarrisUnitaryLieAlgebra n I
local notation "𝔤₀" => HarrisUnitaryLieModel n I d
local notation "hU" => isExpLieAlgebra_of_isClosed G¹ (isClosed_harrisUnitaryGroup n I d)

local instance harrisUnitarySobolevLocallyCompactSpace :
    LocallyCompactSpace (HarrisUnitaryGroup n I d) := (hU).locallyCompactSpace
local instance harrisUnitarySobolevSecondCountableTopology :
    SecondCountableTopology (HarrisUnitaryGroup n I d) :=
  secondCountableTopology_subgroup _
local instance harrisUnitarySobolevGroupMeasurableSpace :
    MeasurableSpace (HarrisUnitaryGroup n I d) := borel _
local instance harrisUnitarySobolevGroupBorelSpace :
    BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩

/-- Applying the product of a word of operators is the right fold of the operators. -/
theorem list_prod_map_apply {V ι : Type*} [AddCommGroup V] [Module ℂ V]
    (D : ι → Module.End ℂ V) (l : List ι) (v : V) :
    (l.map D).prod v = l.foldr (fun i => D i) v := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.map_cons, List.prod_cons, Module.End.mul_apply, ih, List.foldr_cons]

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "q" => leftQuotientMap Δ

local instance harrisUnitarySobolevSubgroupMeasurableSpace : MeasurableSpace Δ := borel Δ
local instance harrisUnitarySobolevSubgroupBorelSpace : BorelSpace Δ := ⟨rfl⟩
local instance harrisUnitarySobolevQuotientMeasurableSpace :
    MeasurableSpace (LeftQuotient Δ) := borel _
local instance harrisUnitarySobolevQuotientBorelSpace :
    BorelSpace (LeftQuotient Δ) := ⟨rfl⟩
local instance harrisUnitarySobolevAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

/-! ## Smooth functions as continuous functions -/

/-- A smooth function on the quotient, as a continuous function. -/
def harrisUnitarySmoothToContinuous : S∞ →ₗ[ℂ] C(Q, ℂ) where
  toFun f := ⟨f.val, continuous_harrisUnitarySmoothQuotient Δ f⟩
  map_add' _ _ := ContinuousMap.ext fun _ => rfl
  map_smul' _ _ := ContinuousMap.ext fun _ => rfl

@[simp]
theorem harrisUnitarySmoothToContinuous_apply (f : S∞) (z : Q) :
    harrisUnitarySmoothToContinuous Δ f z = f.val z :=
  rfl

/-- Right translation of continuous functions on the quotient: `(R(g) v)(z) = v(z g)`. -/
def harrisUnitaryContinuousRightAction : G¹ →* (C(Q, ℂ) →L[ℂ] C(Q, ℂ)) where
  toFun g := ContinuousMap.compCLM (R := ℂ) ℂ (rightTranslate Δ g : C(Q, Q))
  map_one' := by
    ext v z
    change v (rightTranslate Δ 1 z) = v z
    rw [rightTranslate_one]
  map_mul' g k := by
    ext v z
    change v (rightTranslate Δ (g * k) z) = v (rightTranslate Δ k (rightTranslate Δ g z))
    rw [rightTranslate_mul]

@[simp]
theorem harrisUnitaryContinuousRightAction_apply (g : G¹) (v : C(Q, ℂ)) (z : Q) :
    harrisUnitaryContinuousRightAction Δ g v z = v (rightTranslate Δ g z) :=
  rfl

omit [Fintype I] in
/-- Right translation is jointly continuous in the group element and the point. -/
theorem continuous_rightTranslate_uncurry :
    Continuous (fun p : G¹ × Q => rightTranslate Δ p.1 p.2) := by
  have he : (fun p : G¹ × Q => rightTranslate Δ p.1 p.2) =
      fun p => MulOpposite.op p.1 • p.2 := by
    funext p
    obtain ⟨g, z⟩ := p
    induction z using Quotient.inductionOn with
    | h x => rfl
  rw [he]
  exact continuous_smul.comp
    ((MulOpposite.continuous_op.comp continuous_fst).prodMk continuous_snd)

/-- Right translation of continuous functions on the compact quotient is strongly continuous. -/
theorem continuous_harrisUnitaryContinuousRightAction (v : C(Q, ℂ)) :
    Continuous fun g => harrisUnitaryContinuousRightAction Δ g v := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact v.continuous.comp (continuous_rightTranslate_uncurry Δ)

/-- Along `t ↦ exp(t Y)`, the right translates of a smooth function are differentiable in the
uniform norm, with derivative the translates of `π(Y) f`. -/
theorem hasDerivAt_harrisUnitaryContinuousRightAction [CompactSpace Q]
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (Y : 𝔤₀) (f : S∞) (s : ℝ) :
    HasDerivAt (fun t : ℝ => harrisUnitaryContinuousRightAction Δ
        (harrisUnitaryExp n I d (t • Y)) (harrisUnitarySmoothToContinuous Δ f))
      (harrisUnitaryContinuousRightAction Δ (harrisUnitaryExp n I d (s • Y))
        (harrisUnitarySmoothToContinuous Δ (π (HarrisUnitaryLieAlgebra.mk (Y : M)) f))) s := by
  have hγ : ∀ s t : ℝ, harrisUnitaryExp n I d ((s + t) • Y) =
      harrisUnitaryExp n I d (s • Y) * harrisUnitaryExp n I d (t • Y) :=
    fun s t => (hU).expG_add_smul Y s t
  refine OneParameterParametrix.hasDerivAt_orbit_of_hasDerivAt_zero _
    (γ := fun t : ℝ => harrisUnitaryExp n I d (t • Y)) hγ ?_ s
  have hX : HarrisUnitaryLieAlgebra.mk (Y : M) ∈ harrisUnitaryRealForm n I d :=
    harrisUnitaryLieModelInclusion_mem_realForm Y
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsLittleO.of_bound fun ε hε => ?_
  filter_upwards [eventually_norm_rightTranslate_sub_le hπ hX f hε] with t ht
  simp only [zero_add, zero_smul, harrisUnitaryExp_zero, map_one, one_apply_eq_self]
  refine (ContinuousMap.norm_le _ (by positivity)).2 fun z => ?_
  have hz := ht z
  have hc : harrisUnitaryRealCurve (HarrisUnitaryLieAlgebra.mk (Y : M)) hX t =
      harrisUnitaryExp n I d (t • Y) := rfl
  rw [hc] at hz
  simpa only [ContinuousMap.sub_apply, ContinuousMap.smul_apply,
    harrisUnitaryContinuousRightAction_apply, harrisUnitarySmoothToContinuous_apply,
    Complex.real_smul, Real.norm_eq_abs] using hz

/-! ## The Sobolev bound -/

variable [DiscreteTopology Δ]

local instance harrisUnitarySobolevCountIsHaarMeasure :
    (Measure.count : Measure Δ).IsHaarMeasure where
  lt_top_of_isCompact _ h := Measure.count_apply_lt_top.mpr h.finite_of_discrete
  open_pos _ _ h := Measure.count_ne_zero h

/-- **Sobolev bound.** There are finitely many words `w_j` in `𝔤¹` and constants `B_j ≥ 0` such
that every smooth function satisfies `|f(z)| ≤ ∑ⱼ B_j ‖ι(π(w_j) f)‖` at every point `z` of the
compact quotient. -/
theorem exists_norm_le_sum_norm_smoothEmbedding [CompactSpace Q]
    {π : 𝔤¹ →ₗ⁅ℂ⁆ Module.End ℂ S∞} (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    (L : HarrisUnitaryQuotientL2 n I d Δ) :
    ∃ (N : ℕ) (word : Fin N → List 𝔤¹) (B : Fin N → ℝ), (∀ j, 0 ≤ B j) ∧
      ∀ (f : S∞) (z : Q),
        ‖f.val z‖ ≤ ∑ j, B j * ‖L.smoothEmbedding (((word j).map π).prod f)‖ := by
  classical
  have hΔ : IsClosed (Δ : Set G¹) := Subgroup.isClosed_of_discreteTopology (U := Δ)
  have : Countable Δ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have := L.finite
  let h := hU
  let b := Module.finBasis ℝ 𝔤₀
  obtain ⟨c, hc0, hcompat⟩ := exists_harrisUnitaryQuotientL2_isCompatible Δ L
  let μ : Measure G¹ := c • Measure.haar
  have : μ.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul _ hc0
  obtain ⟨ε, hε, hdens⟩ : ∃ ε > 0, ∀ K : (Fin (Module.finrank ℝ 𝔤₀) → ℝ) → ℂ, Continuous K →
      tsupport K ⊆ Metric.closedBall 0 ε → ∃ κ : G¹ → ℂ, Continuous κ ∧ HasCompactSupport κ ∧
        ∀ φ : G¹ → ℂ, Continuous φ → ∫ y, κ y * φ y ∂μ = ∫ t, K t * φ (h.prodExp (⇑b) t) :=
    @IsExpLieAlgebra.exists_continuous_density_prodExp _ _ _ _ _ _ _ h _ ⟨rfl⟩ μ ‹_› _ b
  let γ : Fin (Module.finrank ℝ 𝔤₀) → ℝ → G¹ := fun i s => harrisUnitaryExp n I d (s • b i)
  let X : Fin (Module.finrank ℝ 𝔤₀) → 𝔤¹ := fun i => HarrisUnitaryLieAlgebra.mk ((b i : 𝔤₀) : M)
  have hγc : ∀ i, Continuous (γ i) := fun i =>
    h.continuous_expG.comp (continuous_id.smul continuous_const)
  obtain ⟨N, word, K, hK, hid⟩ :=
    OneParameterParametrix.exists_sum_integral_curveProd_of_hasDerivAt
      (harrisUnitaryContinuousRightAction Δ) (continuous_harrisUnitaryContinuousRightAction Δ)
      (harrisUnitarySmoothToContinuous Δ) hε γ (fun i => π (X i)) hγc
      (fun i s t => h.expG_add_smul (b i) s t)
      (fun i w s => hasDerivAt_harrisUnitaryContinuousRightAction Δ hπ (b i) w s)
  choose κ hκc hκs hκ using fun j => hdens (K j) (hK j).1 (hK j).2
  let κc : Fin N → C_c(G¹, ℂ) := fun j => ⟨⟨κ j, hκc j⟩, hκs j⟩
  choose v hvc hvinner _ using fun j =>
    quotientConvolutionKernel Δ hΔ Measure.count μ L.measure hcompat (κc j)
  -- the kernel vectors are bounded, since they descend to the compact quotient
  have hbound : ∀ j, ∃ C, ∀ x, ‖v j x‖ ≤ C := by
    intro j
    have hinv : ∀ (δ : Δ) (x : G¹), ‖v j (δ.val * x)‖ = ‖v j x‖ := by
      intro δ x
      congr 1
      refine ext_inner_right ℂ fun φ => ?_
      rw [(hvinner j (δ.val * x) φ).2, (hvinner j x φ).2]
      refine integral_congr_ae (Eventually.of_forall fun a => ?_)
      have hq : q (δ.val * x * a) = q (x * a) := by
        change Quotient.mk _ (δ.val * x * a) = Quotient.mk _ (x * a)
        exact Quotient.sound (QuotientGroup.rightRel_apply.2 (by simp [mul_assoc]))
      change κc j a * φ (q (δ.val * x * a)) = κc j a * φ (q (x * a))
      rw [hq]
    let g : Q → ℝ := descend Δ (fun x => ‖v j x‖) hinv
    have hg : Continuous g :=
      (leftQuotient_isOpenQuotientMap Δ).isQuotientMap.continuous_iff.mpr (hvc j).norm
    refine ⟨‖(⟨g, hg⟩ : C(Q, ℝ))‖, fun x => ?_⟩
    have hx := ContinuousMap.norm_coe_le_norm (⟨g, hg⟩ : C(Q, ℝ)) (q x)
    have hgx : g (q x) = ‖v j x‖ := rfl
    rw [ContinuousMap.coe_mk, hgx, Real.norm_eq_abs, abs_norm] at hx
    exact hx
  choose C hC using hbound
  refine ⟨N, fun j => (word j).map X, fun j => max (C j) 0, fun j => le_max_right _ _,
    fun f z => ?_⟩
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  -- the words applied to `f`
  let u : Fin N → S∞ := fun j => (word j).foldr (fun i => π (X i)) f
  have hu : ∀ j, (((word j).map X).map π).prod f = u j := fun j => by
    rw [List.map_map]
    exact list_prod_map_apply _ _ _
  -- the parametrix, evaluated at the point
  have hKc : ∀ j, HasCompactSupport (K j) := fun j =>
    (isCompact_closedBall 0 ε).of_isClosed_subset (isClosed_tsupport _) (hK j).2
  have hint : ∀ j, Integrable (fun t => K j t • harrisUnitaryContinuousRightAction Δ
      (OneParameterParametrix.curveProd γ t) (harrisUnitarySmoothToContinuous Δ (u j))) := by
    intro j
    exact ((hK j).1.smul ((continuous_harrisUnitaryContinuousRightAction Δ _).comp
      (OneParameterParametrix.continuous_curveProd γ hγc))).integrable_of_hasCompactSupport
      (hKc j).smul_right
  have hpt : f.val (q x) = ∑ j, inner ℂ (v j x) (L.smoothEmbedding (u j)) := by
    have h1 := congrArg (ContinuousMap.evalCLM ℂ (q x)) (hid f)
    rw [map_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [← ContinuousLinearMap.integral_comp_comm _ (hint j)]
    let φ : G¹ → ℂ := fun y => (u j).val (q (x * y))
    have hφ : Continuous φ := (continuous_harrisUnitarySmoothQuotient Δ (u j)).comp
      ((leftQuotient_isOpenQuotientMap Δ).continuous.comp (continuous_const.mul continuous_id))
    have h2 : ∀ t, ContinuousMap.evalCLM ℂ (q x) (K j t •
        harrisUnitaryContinuousRightAction Δ (OneParameterParametrix.curveProd γ t)
          (harrisUnitarySmoothToContinuous Δ (u j))) = K j t * φ (h.prodExp (⇑b) t) := by
      intro t
      rfl
    simp only [h2]
    rw [← hκ j φ hφ, (hvinner j x _).2]
    have h3 := harrisUnitaryRightConvolution_congr Δ μ hcompat (κ j)
      (L.smoothEmbedding_apply (u j)).symm
    exact congrFun h3 x
  change ‖f.val (q x)‖ ≤ _
  rw [hpt]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [hu j]
  refine (norm_inner_le_norm _ _).trans ?_
  exact mul_le_mul_of_nonneg_right ((hC j x).trans (le_max_left _ _)) (norm_nonneg _)

end Langlands.Shimura
