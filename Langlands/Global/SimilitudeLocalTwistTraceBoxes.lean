import Langlands.Global.SimilitudeLocalSpecialUnitaryChart
import Langlands.Global.SimilitudeLocalTraceBoxes

/-! # Matching finite-place trace boxes under hermitian twisting -/

noncomputable section

open MeasureTheory Metric Module NumberField Set
open Langlands.Algebra Langlands.Global
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal Pointwise TensorProduct Topology Langlands.Shimura.AlgebraInvolution

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [FiniteDimensional ℚ B]
  (v : Global.FinitePlace ℚ)

local notation "K" => FiniteCompletion ℚ v
local notation "A" => K ⊗[ℚ] B

private local instance : TopologicalSpace A := moduleTopology K A
private local instance : Algebra ℚ K := inferInstance
private local instance : Algebra K A := inferInstance
private local instance : NontriviallyNormedField K := completionNormedField v
private local instance : CharZero K := Algebra.charZero_of_charZero ℚ K
private local instance : NormedRing A := leftRegularNormedRing (finBasis K A)
private local instance : NormedAlgebra K A := leftRegularNormedAlgebra (finBasis K A)
private local instance : IsUltrametricDist A := leftRegularNormedRing_ultrametric (finBasis K A)
private local instance : LocallyCompactSpace K :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
private local instance : ProperSpace K :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K
private local instance : SecondCountableTopology K := finiteCompletion_secondCountableTopology ℚ v

attribute [local instance 2000] LieRing.ofAssociativeRing

variable (σ : AlgebraInvolution ℚ B)

local notation "L" s:max => AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange s K)
local notation "G" s:max => AlgebraInvolution.similitudes (AlgebraInvolution.baseChange s K)
local notation "Z" s:max => AlgebraInvolution.rationalCentralSimilitudeLie s
local notation "S" s:max => AlgebraInvolution.rationalSpecialUnitaryLie s
local notation "D" s:max r:max => closedBall (0 : L s) r

private local instance (s : AlgebraInvolution ℚ B) : MeasurableSpace (L s) := borel _
private local instance (s : AlgebraInvolution ℚ B) : BorelSpace (L s) := ⟨rfl⟩
private local instance (s : AlgebraInvolution ℚ B) : MeasurableSpace (G s) := borel _
private local instance (s : AlgebraInvolution ℚ B) : BorelSpace (G s) := ⟨rfl⟩

section ChartImages

variable {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)

/-- The image of the central Lie ball in the finite-place similitude chart. -/
def localCentralTraceChartImage
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁) : Set (G σ) :=
  (σ.baseChange K).similitudeLieChartImage hr hr₁ e
    ((σ.baseChange K).similitudeLieSubmoduleBall ((Z σ).baseChange K) hr)

/-- The central trace box is compact. -/
theorem isCompact_localCentralTraceChartImage
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁) :
    IsCompact (σ.localCentralTraceChartImage v hr hr₁ e) := by
  let : ProperSpace (L σ) := FiniteDimensional.proper K (L σ)
  let P := (Z σ).baseChange K
  have hP : IsClosed (P : Set A) := P.closed_of_finiteDimensional
  have hball : IsCompact ((σ.baseChange K).similitudeLieSubmoduleBall P hr : Set (L σ)) :=
    (isCompact_closedBall _ _).inter_left (hP.preimage continuous_subtype_val)
  exact ((isClosed_closedBall.isClosedEmbedding_subtypeVal.isCompact_preimage hball).image
    e.continuous).image continuous_subtype_val

variable [Nontrivial B] [IsSimpleRing B]

/-- The image of the special unitary Lie ball in the finite-place similitude chart. -/
def localSpecialUnitaryTraceChartImage
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁) : Set (G σ) :=
  (σ.baseChange K).similitudeLieChartImage hr hr₁ e
    ((σ.baseChange K).similitudeLieSubmoduleBall ((S σ).baseChange K) hr)

/-- The image of the sum of the special unitary and central Lie balls. -/
def localSplitTraceChartImage
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁) : Set (G σ) :=
  let τ := σ.baseChange K
  let U : Set (L σ) := τ.similitudeLieSubmoduleBall ((S σ).baseChange K) hr
  let C : Set (L σ) := τ.similitudeLieSubmoduleBall ((Z σ).baseChange K) hr
  τ.similitudeLieChartImage hr hr₁ e (U + C)

/-- Trace measure and norm-multiplier formulas for a split exponential box. -/
structure IsLocalNormMultiplierTraceBox {T : Type*} [Group T]
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
    (f : G σ →* T) : Prop where
  haar : (σ.baseChange K).IsSimilitudeExponentialHaarChart hr hr₁ e
    (σ.localLieTraceHaar v) (σ.localSimilitudeTraceHaar v)
  kernel_iff : ∀ x : D σ r, f (e x).val = 1 ↔ (x.val : A) ∈ (S σ).baseChange K
  isOpen : IsOpen (σ.localSplitTraceChartImage v hr hr₁ e)
  eq_mul : σ.localSplitTraceChartImage v hr hr₁ e =
    σ.localSpecialUnitaryTraceChartImage v hr hr₁ e * σ.localCentralTraceChartImage v hr hr₁ e
  subset_ker : σ.localSpecialUnitaryTraceChartImage v hr hr₁ e ⊆ (f.ker : Set (G σ))
  injOn : InjOn f (σ.localCentralTraceChartImage v hr hr₁ e)
  measure_eq : σ.localSimilitudeTraceHaar v (σ.localSplitTraceChartImage v hr hr₁ e) =
    localSubspaceTraceVolume v (Z σ) σ.rationalCentralSimilitudeTraceForm_nondegenerate
      (closedBall (0 : A) r) *
    localSubspaceTraceVolume v (S σ) σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
      (closedBall (0 : A) r)

/-- A split exponential box whose chart preserves the ambient distance. -/
structure IsIsometricLocalNormMultiplierTraceBox {T : Type*} [Group T]
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
    (f : G σ →* T) : Prop extends σ.IsLocalNormMultiplierTraceBox v hr hr₁ e f where
  dist_eq : ∀ x y : D σ r, dist ((e x).val.1.1 : A) ((e y).val.1.1 : A) = dist x y

private theorem isLocalNormMultiplierTraceBox {T : Type*} [Group T]
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
    (f : G σ →* T)
    (he : (σ.baseChange K).IsSimilitudeExponentialHaarChart hr hr₁ e
      (σ.localLieTraceHaar v) (σ.localSimilitudeTraceHaar v))
    (hdist : ∀ x y : D σ r, dist ((e x).val.1.1 : A) ((e y).val.1.1 : A) = dist x y)
    (hconv : closedBall (0 : A) r ⊆ eball 0 (NormedSpace.expSeries K A).radius)
    (hker : ∀ x : D σ r, f (e x).val = 1 ↔ (x.val : A) ∈ (S σ).baseChange K) :
    σ.IsIsometricLocalNormMultiplierTraceBox v hr hr₁ e f := by
  let : CompleteSpace A := FiniteDimensional.complete K A
  obtain ⟨hopen, hmul, hsub, hinj⟩ := (σ.baseChange K).similitudeLieChartImage_split
    (σ.similitudeLieSumEquiv K) (σ.coe_similitudeLieSumEquiv K) hr hr₁ f e he.1
    (fun _ hz x => σ.commute_of_mem_baseChange_rationalCentralSimilitudeLie K hz x) hconv hker
  exact ⟨⟨he, hker, hopen, hmul, hsub, hinj,
    σ.measure_localTraceExponential_split v hr hr₁ e he⟩, hdist⟩

omit [Nontrivial B] [IsSimpleRing B] in
/-- The underlying unit of a central box point is the exponential of a central Lie vector. -/
theorem mem_localCentralTraceChartImage
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
    (he : ∀ x, ((e x).val.1.1 : A) = NormedSpace.exp (x.val : A))
    (g : G σ) (hg : g ∈ σ.localCentralTraceChartImage v hr hr₁ e) :
    ∃ z ∈ (Z σ).baseChange K, z ∈ closedBall (0 : A) r ∧
      (g.1.1 : A) = NormedSpace.exp z := by
  obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hg
  exact ⟨x.val, ((σ.baseChange K).mem_similitudeLieSubmoduleBall hr).mp hx |>.1,
    x.property, he x⟩

omit [Nontrivial B] in
/-- Every central Lie vector in the radius ball gives a point in the central trace box. -/
theorem exists_mem_localCentralTraceChartImage
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
    (he : ∀ x, ((e x).val.1.1 : A) = NormedSpace.exp (x.val : A))
    {z : A} (hz : z ∈ (Z σ).baseChange K) (hb : z ∈ closedBall (0 : A) r) :
    ∃ g ∈ σ.localCentralTraceChartImage v hr hr₁ e, (g.1.1 : A) = NormedSpace.exp z := by
  let τ := σ.baseChange K
  let x := σ.similitudeLieSumEquiv K (⟨z, hz⟩, 0)
  have hx : (x : A) = z := by simp [x]
  have hxball : x ∈ D σ r := by
    change (x : A) ∈ closedBall (0 : A) r
    rwa [hx]
  let xd : D σ r := ⟨x, hxball⟩
  have hmem := (τ.mem_similitudeLieSubmoduleBall hr).mpr ⟨hx.symm ▸ hz, hxball⟩
  exact ⟨(e xd).val, ⟨e xd, ⟨xd, hmem, rfl⟩, rfl⟩, (he xd).trans (congrArg NormedSpace.exp hx)⟩

variable (hσ : σ.IsSecondKind) (a : Bˣ) (ha : σ (a : B) = a)

local notation "σ'" => σ.hermitianTwist a ha

omit [Nontrivial B] in
private theorem image_localCentralTraceChartImage_eq
    (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
    (e' : D σ' r ≃ₜ ((σ').baseChange K).normSimilitudeCongruence hr.le hr₁)
    (he : ∀ x, ((e x).val.1.1 : A) = NormedSpace.exp (x.val : A))
    (he' : ∀ x, ((e' x).val.1.1 : A) = NormedSpace.exp (x.val : A)) :
    σ.rationalNormMultiplierMap hσ K '' σ.localCentralTraceChartImage v hr hr₁ e =
      σ.rationalTwistNormMultiplierMap hσ K a ha '' (σ').localCentralTraceChartImage v hr hr₁ e' := by
  have hZ := σ.rationalCentralSimilitudeLie_hermitianTwist a ha
  have hmap (z : A) (hz : z ∈ (Z σ).baseChange K) (g : G σ) (g' : G σ')
      (h : (g.1.1 : A) = NormedSpace.exp z) (h' : (g'.1.1 : A) = NormedSpace.exp z) :
      σ.rationalNormMultiplierMap hσ K g = σ.rationalTwistNormMultiplierMap hσ K a ha g' := by
    apply σ.rationalNormMultiplierMap_eq_twist_of_commute K a ha hσ g g'
      (Units.ext (h.trans h'.symm))
    rw [h]
    exact (σ.commute_of_mem_baseChange_rationalCentralSimilitudeLie K hz _).exp_left
  apply Set.Subset.antisymm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨z, hz, hb, h⟩ := σ.mem_localCentralTraceChartImage v hr hr₁ e he g hg
    obtain ⟨g', hg', h'⟩ := (σ').exists_mem_localCentralTraceChartImage v hr hr₁ e' he'
      (by simpa only [hZ] using hz) hb
    exact ⟨g', hg', (hmap z hz g g' h h').symm⟩
  · rintro _ ⟨g', hg', rfl⟩
    obtain ⟨z, hz, hb, h'⟩ := (σ').mem_localCentralTraceChartImage v hr hr₁ e' he' g' hg'
    rw [hZ] at hz
    obtain ⟨g, hg, h⟩ := σ.exists_mem_localCentralTraceChartImage v hr hr₁ e he hz hb
    exact ⟨g, hg, hmap z hz g g' h h'⟩

end ChartImages

variable [Nontrivial B] [IsSimpleRing B]
  (hσ : σ.IsSecondKind) (a : Bˣ) (ha : σ (a : B) = a)

local notation "σ'" => σ.hermitianTwist a ha

set_option maxHeartbeats 600000 in
/-- The original involution and its hermitian twist admit isometric trace charts with the same
central image in the norm-multiplier torus and the same central trace volume. -/
theorem exists_isometricLocalTwistTraceBoxes
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∃ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1)
      (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
      (e' : D σ' r ≃ₜ ((σ').baseChange K).normSimilitudeCongruence hr.le hr₁),
      σ.IsIsometricLocalNormMultiplierTraceBox v hr hr₁ e (σ.rationalNormMultiplierMap hσ K) ∧
      (σ').IsIsometricLocalNormMultiplierTraceBox v hr hr₁ e'
        (σ.rationalTwistNormMultiplierMap hσ K a ha) ∧
      σ.rationalNormMultiplierMap hσ K '' σ.localCentralTraceChartImage v hr hr₁ e =
        σ.rationalTwistNormMultiplierMap hσ K a ha '' (σ').localCentralTraceChartImage v hr hr₁ e' ∧
      localSubspaceTraceVolume v (Z σ) σ.rationalCentralSimilitudeTraceForm_nondegenerate
        (closedBall (0 : A) r) =
      localSubspaceTraceVolume v (Z σ') (σ').rationalCentralSimilitudeTraceForm_nondegenerate
        (closedBall (0 : A) r) := by
  classical
  let : CompleteSpace A := FiniteDimensional.complete K A
  let b := finBasis K A
  let p := Rat.HeightOneSpectrum.natGenerator v
  have hp := Rat.HeightOneSpectrum.prime_natGenerator v
  have hpv : (p : 𝓞 ℚ) ∈ v.asIdeal := by
    apply (Ideal.apply_mem_of_equiv_iff (f := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ))).mp
    rw [map_natCast]
    exact (Rat.HeightOneSpectrum.natGenerator_dvd_iff v).mp (dvd_refl p)
  have hpn := norm_natCast_adicCompletion_lt_one v hpv
  obtain ⟨ε, hε, hchart⟩ := σ.exists_localTraceExponentialHaar v b Λ hfg hspan
  obtain ⟨ε', hε', hchart'⟩ := (σ').exists_localTraceExponentialHaar v b Λ hfg hspan
  obtain ⟨θ, hθ, hsmall⟩ := smallExponentialSubalgebra (F := K) («A» := A)
  obtain ⟨δ, hδ, hker⟩ := Metric.mem_nhds_iff.mp
    (σ.eventually_rationalNormMultiplierMap_exp_mem_ker_iff K b hp.ne_zero hpn hσ)
  obtain ⟨δ', hδ', hker'⟩ := Metric.mem_nhds_iff.mp
    (σ.eventually_rationalTwistNormMultiplierMap_exp_mem_ker_iff K b hp.ne_zero hpn hσ a ha)
  let ρ := min 1 (min ε (min ε' (min θ (min δ δ'))))
  let r := ρ / 2
  have hρ : 0 < ρ := by simp [ρ, hε, hε', hθ, hδ, hδ']
  have hr : 0 < r := half_pos hρ
  have hrρ : r < ρ := half_lt_self hρ
  have hr₁ : r < 1 := hrρ.trans_le (min_le_left _ _)
  have hrCharts := hrρ.trans_le (min_le_right 1 _)
  obtain ⟨e, he⟩ := hchart r hr hr₁ (hrCharts.le.trans (min_le_left _ _))
  have hrTwist := hrCharts.trans_le (min_le_right ε _)
  obtain ⟨e', he'⟩ := hchart' r hr hr₁ (hrTwist.le.trans (min_le_left _ _))
  have hrSmall := hrTwist.trans_le (min_le_right ε' _)
  obtain ⟨hconv, hisometry⟩ := hsmall r hr (hrSmall.le.trans (min_le_left _ _))
  obtain ⟨E, hE⟩ := hisometry (⊤ : Subalgebra K A) (by simp)
  have hdist {x y : A} (hx : x ∈ closedBall (0 : A) r) (hy : y ∈ closedBall (0 : A) r) :
      dist (NormedSpace.exp x) (NormedSpace.exp y) = dist x y := by
    let X : (closedBall (0 : A) r ∩ ((⊤ : Subalgebra K A) : Set A) : Set A) :=
      ⟨x, hx, by simp⟩
    let Y : (closedBall (0 : A) r ∩ ((⊤ : Subalgebra K A) : Set A) : Set A) :=
      ⟨y, hy, by simp⟩
    have h : dist (E X : A) (E Y : A) = dist x y := E.dist_eq X Y
    rwa [hE X, hE Y, dist_sub_right] at h
  have hrKernels := hrSmall.trans_le (min_le_right θ _)
  refine ⟨r, hr, hr₁, e, e', ?_, ?_, ?_, ?_⟩
  · refine σ.isLocalNormMultiplierTraceBox v hr hr₁ e _ he ?_ hconv fun x =>
      (hker (closedBall_subset_ball (hrKernels.trans_le (min_le_left _ _)) x.2)) (e x).val (he.1 x)
    intro x y
    rw [show ((e x).val.1.1 : A) = _ from he.1 x, show ((e y).val.1.1 : A) = _ from he.1 y]
    exact hdist x.2 y.2
  · refine (σ').isLocalNormMultiplierTraceBox v hr hr₁ e' _ he' ?_ hconv fun x =>
      (hker' (closedBall_subset_ball (hrKernels.trans_le (min_le_right _ _)) x.2)) (e' x).val (he'.1 x)
    intro x y
    rw [show ((e' x).val.1.1 : A) = _ from he'.1 x, show ((e' y).val.1.1 : A) = _ from he'.1 y]
    exact hdist x.2 y.2
  · exact σ.image_localCentralTraceChartImage_eq v hr hr₁ hσ a ha e e' he.1 he'.1
  · exact localSubspaceTraceVolume_congr v
      (σ.rationalCentralSimilitudeLie_hermitianTwist a ha).symm _ _ _

/-- The original involution and its hermitian twist admit trace boxes with the same
central image in the norm-multiplier torus and the same central trace volume. -/
theorem exists_localTwistTraceBoxes
    (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∃ (r : ℝ) (hr : 0 < r) (hr₁ : r < 1)
      (e : D σ r ≃ₜ (σ.baseChange K).normSimilitudeCongruence hr.le hr₁)
      (e' : D σ' r ≃ₜ ((σ').baseChange K).normSimilitudeCongruence hr.le hr₁),
      σ.IsLocalNormMultiplierTraceBox v hr hr₁ e (σ.rationalNormMultiplierMap hσ K) ∧
      (σ').IsLocalNormMultiplierTraceBox v hr hr₁ e' (σ.rationalTwistNormMultiplierMap hσ K a ha) ∧
      σ.rationalNormMultiplierMap hσ K '' σ.localCentralTraceChartImage v hr hr₁ e =
        σ.rationalTwistNormMultiplierMap hσ K a ha '' (σ').localCentralTraceChartImage v hr hr₁ e' ∧
      localSubspaceTraceVolume v (Z σ) σ.rationalCentralSimilitudeTraceForm_nondegenerate
        (closedBall (0 : A) r) =
      localSubspaceTraceVolume v (Z σ') (σ').rationalCentralSimilitudeTraceForm_nondegenerate
        (closedBall (0 : A) r) := by
  obtain ⟨r, hr, hr₁, e, e', he, he', himage, hvolume⟩ :=
    σ.exists_isometricLocalTwistTraceBoxes v hσ a ha Λ hfg hspan
  exact ⟨r, hr, hr₁, e, e', he.toIsLocalNormMultiplierTraceBox,
    he'.toIsLocalNormMultiplierTraceBox, himage, hvolume⟩

end Langlands.Shimura.AlgebraInvolution
