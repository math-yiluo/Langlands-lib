import Langlands.Covering.KazhdanPatterson.KPTraceNormDensity
import Langlands.Analysis.FiniteDimensionalLocalVanishing

/-! # Small values along lifted Siegel rays -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open Langlands.Covering.CentralCover Langlands.Global.ArchimedeanGL
open Langlands.Automorphic.GroupSchemeFunctions Langlands.GroupScheme
open Langlands.QuotientIntegration Langlands.Analysis Langlands.TraceFormula
open GlobalClassFieldTheory.Reciprocity Filter _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints InfiniteAdelicGroupPoints RepresentationGrowth
open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped NNReal Classical CategoryTheory.MonObj
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "E" => C.datum.cocycle.Extension
local notation "π" => kpCoverProjection C.datum
local notation "S" => kpLinearScheme K (r+1)
local notation "Δ" => kpAutomorphicSubgroup C.datum C.rationalLift
local notation "q" => LeftCosetSpace.mk Δ
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "ρ" => (𝟙 S : MatrixRepresentation S (Fin (r+1)))

private local instance : LocallyOfFiniteType (S).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin (r+1))).smooth
  inferInstance

local notation "σ" => kpCoverRationalLift C.datum C.rationalLift
open AdelicSubgroupPoints AdelicSiegelFactors
local notation "H" => normOneSubgroup K S
local notation "Γ" => rationalNormOneSubgroup K S
local notation "Y" => NormOneRationalQuotient K S
local notation "p₁" => kpTraceNormProjection C.datum (Nat.succ_ne_zero r)
open scoped ENNReal
open PositiveRealTorus
open private trace_fibre from Langlands.Covering.KazhdanPatterson.KPTraceSiegelMajorant

/-- Lifted translates with the square root of the modulus removed. -/
def traceRayValues (t : ℕ → E) (δ : ℕ → ℝ) (f : E → ℂ) (l : ℕ) (x : E) : ℂ :=
  f (t l * x) / (Real.sqrt (δ l) : ℂ)

theorem isOpenMap_traceNormProjection :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    IsOpenMap p₁ := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  intro U hU
  have hp := (kpCoverProjection_isLocalHomeomorph C.datum C.levels C.proj).isOpenMap
  have h : π '' (p₁ ⁻¹' U) ∈ 𝓝 (1 : AdelicGroupPoints K S) := by
    rw [← map_one π]
    exact hp.image_mem_nhds hU
  have hv : Subtype.val ⁻¹' (π '' (p₁ ⁻¹' U)) ∈ 𝓝 (1 : H) := continuous_subtype_val.continuousAt h
  filter_upwards [hv] with y hy
  obtain ⟨x,hx,hxy⟩ := hy
  have h' : p₁ x = y := Subtype.ext
    ((kpTraceNormProjection_val C.datum _ x (hxy.symm ▸ y.property)).trans hxy)
  exact h' ▸ (show p₁ x ∈ U from hx)

/-- The normalized translates of a continuous genuine square-integrable vector
have small values locally on the entire covering group. -/
theorem traceRayValues_small :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (ν : Measure Q) (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν],
      ν ≠ 0 → ∀ z ∈ kpGenuineL2 ν hν C.ε.val, ∀ f : Q → ℂ, Continuous f → (z : Q → ℂ) =ᵐ[ν] f →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of K))) (i : T.toGrp ⟶ S)
      (nu : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of K))) (j : T₀ ⟶ T)
      (hsetup : IsSiegelAlgebraicSetup K S T i nu T₀ j) (a : intrinsicSubgroup K T₀),
      (∀ l : ℕ, a ^ l ∈ weakSimpleRootChamber K T₀ T j S i nu 1) →
      (∃ α : simpleRelativeRoots i nu, 0 < characterLog K T₀.toGrp a.val (j ≫ α.val)) →
    ∀ t : ℕ → E, (∀ l, π (t l) = (hsetup.positiveNormOneMap K S T i nu T₀ j (a ^ l)).val) →
    HasLocalSmallValues (C.traceRayValues t (fun l => siegelModulus K S T i nu T₀ j (a ^ l))
      (fun x => f (q x))) atTop := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  intro ν hν hfin hne z hz f hf he T i nu T₀ j hsetup a ha ha' t ht
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ C.s C.hs
    C.hcoeff C.hTor
  obtain ⟨p,_,hp,_⟩ := exists_kpTraceQuotientProjection C.datum C.levels C.proj C.rationalLift
    hσ (Nat.succ_ne_zero r) ν hne hν
  have hval := (C.traceNormDensity_spec ν hν hne z hz f hf he).1
  have hnorm (x : E) : C.traceNormDensity f (p₁ x).val = ‖f (q x)‖ ^ 2 := by
    obtain ⟨y,hy,hy'⟩ := trace_fibre C p hp (q x) (p₁ x) (hp x)
    rw [← hy',hval,hy]
  let b := fun l : ℕ => hsetup.positiveNormOneMap K S T i nu T₀ j (a ^ l)
  let δ := fun l : ℕ => siegelModulus K S T i nu T₀ j (a ^ l)
  have hδ (l) : 0 < δ l := Langlands.Global.siegelModulus_pos i nu j _
  let D := fun l (y : H) => ENNReal.ofReal (C.traceNormDensity f (b l * y : H).val)
  refine HasLocalSmallValues.of_integral Measure.haar C.isOpenMap_traceNormProjection
    (fun l y => D l y / ENNReal.ofReal (δ l)) ?_ ?_
  · intro l x
    have htp : p₁ (t l) = b l := Subtype.ext
      ((kpTraceNormProjection_val C.datum _ _ (show π (t l) ∈ H by rw [ht]; exact (b l).property)).trans (ht l))
    change ENNReal.ofReal (‖f (q (t l * x)) / (Real.sqrt (δ l) : ℂ)‖ ^ 2) = _
    dsimp only [D]
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,
      Real.sq_sqrt (hδ l).le, ENNReal.ofReal_div_of_pos (hδ l),← htp,← map_mul,hnorm]
  · intro W hW
    refine (C.traceNormDensity_rayTail ν hν hne z hz f hf he T i nu T₀ j hsetup a ha ha' W hW).congr ?_
    intro l
    change (∫⁻ y in W, D l y ∂(Measure.haar : Measure H)) / ENNReal.ofReal (δ l) = _
    simp only [div_eq_mul_inv]
    rw [lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (hδ l)))]

/-- If the unnormalized error is bounded on translates of each compact set,
local small values give compact uniform decay of the normalized main term
provided the translates of that term lie in a fixed finite-dimensional space. -/
theorem traceRayValues_tendstoUniformlyOn :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    ∀ (t : ℕ → E) (δ : ℕ → ℝ) (f g : E → ℂ),
    HasLocalSmallValues (C.traceRayValues t δ f) atTop →
    Tendsto (fun l => Real.sqrt (δ l)) atTop atTop → Continuous g →
    ∀ V : Submodule ℂ (E → ℂ), FiniteDimensional ℂ V →
    (∀ l, (fun x => g (t l * x)) ∈ V) →
    (∀ W : Set E, IsCompact W → ∃ M : ℝ, ∀ l, ∀ x ∈ W, ‖f (t l * x) - g (t l * x)‖ ≤ M) →
    ∀ W : Set E, IsCompact W → TendstoUniformlyOn (C.traceRayValues t δ g) 0 atTop W := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  have := (isFiniteCentralCovering_kpCoverProjection C.datum C.levels C.proj).locallyCompactSpace
  intro t δ f g hf hδ hg V hV hmem hb W hW
  have he : HasLocalSmallValues (C.traceRayValues t δ g) atTop := by
    apply hf.perturb
    intro U hU
    obtain ⟨M,hM⟩ := hb U hU
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [((tendsto_const_nhds (x := M)).div_atTop hδ).eventually (gt_mem_nhds hε)]
      with l hl x hx
    simp only [Pi.zero_apply, Pi.sub_apply, dist_zero_left, traceRayValues, ← sub_div,
      norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (hM l x hx) (Real.sqrt_nonneg _)).trans_lt hl
  refine he.tendstoUniformlyOn (fun l => (hg.comp (continuous_const.mul continuous_id)).div_const _)
    (Submodule.finiteDimensional_of_le (S₂ := V) (Submodule.span_le.mpr ?_)) hW
  rintro _ ⟨l,rfl⟩
  change C.traceRayValues t δ g l ∈ V
  convert V.smul_mem (Real.sqrt (δ l) : ℂ)⁻¹ (hmem l) using 1
  funext x
  simp only [traceRayValues, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

end Langlands.KazhdanPatterson.KPTraceCoverData
