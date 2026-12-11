import Langlands.Global.SimilitudeCofiniteNormMultiplier
import Langlands.Global.SimilitudeFiniteCylinderTopology
import Langlands.Global.SimilitudeInnerTwistTraceHaar
import Langlands.Global.SimilitudeLocalTwistTraceBoxes

/-! # Finite trace cylinders with matching norm-multiplier images -/

noncomputable section

open Filter Function Metric Module NumberField Set
open Langlands.Algebra Langlands.Global Langlands.HarmonicAnalysis.UnitConjugation
open scoped Pointwise TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  [Nontrivial B] [IsSimpleRing B]

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "A" v:max => (K v ⊗[ℚ] B)
local notation "L" σ:max v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange σ (K v))
local notation "G" σ:max v:max => AlgebraInvolution.similitudes (AlgebraInvolution.baseChange σ (K v))
local notation "D" σ:max v:max r:max => closedBall (0 : L σ v) r
local notation "K₁" σ:max Λ:max v:max =>
  (AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
    (localCompletedOrder Λ v) 1 : Set (G σ v))

private local instance (v : V) : TopologicalSpace (A v) := moduleTopology (K v) _
private local instance (v : V) : Algebra ℚ (K v) := inferInstance
private local instance (v : V) : Algebra (K v) (A v) := inferInstance
private local instance (v : V) : NontriviallyNormedField (K v) := completionNormedField v
private local instance (v : V) : CharZero (K v) := Algebra.charZero_of_charZero ℚ (K v)
private local instance (v : V) : NormedRing (A v) :=
  leftRegularNormedRing (finBasis (K v) (A v))
private local instance (v : V) : NormedAlgebra (K v) (A v) :=
  leftRegularNormedAlgebra (finBasis (K v) (A v))
private local instance (v : V) : IsUltrametricDist (A v) :=
  leftRegularNormedRing_ultrametric (finBasis (K v) (A v))
private local instance (v : V) : LocallyCompactSpace (K v) :=
  AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace ℚ v
private local instance (v : V) : ProperSpace (K v) :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace (K v)

attribute [local instance 2000] LieRing.ofAssociativeRing

section Local

variable (σ : AlgebraInvolution ℚ B) (v : V) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
  (e : D σ v r ≃ₜ (σ.baseChange (K v)).normSimilitudeCongruence hr.le hr₁)

omit [IsSimpleRing B] in
private theorem isCompact_similitudeLieSubmoduleBall (P : Submodule (K v) (A v)) :
    IsCompact ((σ.baseChange (K v)).similitudeLieSubmoduleBall P hr : Set (L σ v)) := by
  let : ProperSpace (L σ v) := FiniteDimensional.proper (K v) (L σ v)
  change IsCompact ((Subtype.val ⁻¹' (P : Set (A v))) ∩ D σ v r)
  exact (isCompact_closedBall _ _).inter_left
    (P.closed_of_finiteDimensional.preimage continuous_subtype_val)

omit [IsSimpleRing B] in
/-- The image of the sum of the special unitary and central Lie balls is compact. -/
theorem isCompact_localSplitTraceChartImage :
    IsCompact (σ.localSplitTraceChartImage v hr hr₁ e) := by
  unfold localSplitTraceChartImage similitudeLieChartImage
  exact (isClosed_closedBall.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((σ.isCompact_similitudeLieSubmoduleBall v hr _).add
      (σ.isCompact_similitudeLieSubmoduleBall v hr _))).image
    (Homeomorph.continuous e) |>.image continuous_subtype_val

variable {T : Type*} [Group T] {f : G σ v →* T}

/-- The split trace box and its central factor have the same norm-multiplier image. -/
theorem IsIsometricLocalNormMultiplierTraceBox.image_eq_central
    (h : σ.IsIsometricLocalNormMultiplierTraceBox v hr hr₁ e f) :
    f '' σ.localSplitTraceChartImage v hr hr₁ e =
      f '' σ.localCentralTraceChartImage v hr hr₁ e := by
  rw [h.eq_mul, Set.image_mul]
  have hunit : f '' σ.localSpecialUnitaryTraceChartImage v hr hr₁ e = 1 := by
    let x : D σ v r := ⟨0, mem_closedBall_self hr.le⟩
    have hx : (e x).val ∈ σ.localSpecialUnitaryTraceChartImage v hr hr₁ e := by
      refine ⟨e x, ⟨x, (σ.baseChange (K v)).mem_similitudeLieSubmoduleBall hr |>.mpr
        ⟨?_, x.property⟩, rfl⟩, rfl⟩
      exact ((σ.rationalSpecialUnitaryLie).baseChange (K v)).zero_mem
    ext z
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact Set.mem_singleton_iff.mpr (h.subset_ker hg)
    · intro hz
      exact ⟨(e x).val, hx, (h.subset_ker hx).trans (Set.mem_singleton_iff.mp hz).symm⟩
  rw [hunit, one_mul]

end Local

section Twist

variable (σ : AlgebraInvolution ℚ B) (hσ : σ.IsSecondKind) (a : Bˣ) (ha : σ (a : B) = a)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "f" v:max => AlgebraInvolution.rationalNormMultiplierMap σ hσ (K v)
local notation "f'" v:max => AlgebraInvolution.rationalTwistNormMultiplierMap σ hσ (K v) a ha

/-- Split charts with a common radius, central image, and central trace volume. -/
structure LocalTwistTraceBoxPair (v : V) where
  radius : ℝ
  pos : 0 < radius
  lt_one : radius < 1
  chart : D σ v radius ≃ₜ (σ.baseChange (K v)).normSimilitudeCongruence pos.le lt_one
  twistChart : D τ v radius ≃ₜ ((τ).baseChange (K v)).normSimilitudeCongruence pos.le lt_one
  box : σ.IsIsometricLocalNormMultiplierTraceBox v pos lt_one chart (f v)
  twistBox : (τ).IsIsometricLocalNormMultiplierTraceBox v pos lt_one twistChart (f' v)
  centralImage_eq : f v '' σ.localCentralTraceChartImage v pos lt_one chart =
    f' v '' (τ).localCentralTraceChartImage v pos lt_one twistChart
  centralMass_eq :
    localSubspaceTraceVolume v σ.rationalCentralSimilitudeLie
        σ.rationalCentralSimilitudeTraceForm_nondegenerate (closedBall (0 : A v) radius) =
      localSubspaceTraceVolume v (τ).rationalCentralSimilitudeLie
        (τ).rationalCentralSimilitudeTraceForm_nondegenerate (closedBall (0 : A v) radius)

/-- The local charts and finite exceptional set for matching two finite adelic cylinders.
At the places outside the exceptional set, the order levels have equal trace mass and
equal norm-multiplier image. -/
structure FiniteTwistTraceCylinders (Λ : Subring B) where
  exceptional : Finset V
  charts : ∀ v : V, σ.LocalTwistTraceBoxPair hσ a ha v
  orderImage_eq : ∀ v ∉ exceptional, f v '' K₁ σ Λ v = f' v '' K₁ τ Λ v
  baseMass_eq : ∀ v ∉ exceptional,
    (τ).localSimilitudeTraceBaseMass Λ v = σ.localSimilitudeTraceBaseMass Λ v

variable {σ hσ a ha} {Λ : Subring B} (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

/-- The local levels of the original finite adelic cylinder. -/
def FiniteTwistTraceCylinders.levels (v : V) : Set (σ.Points (K v)) :=
  σ.finiteCylinderLevels Λ C.exceptional (fun w =>
    let P := C.charts w
    σ.localSplitTraceChartImage w P.pos P.lt_one P.chart) v

/-- The local levels of the twisted finite adelic cylinder. -/
def FiniteTwistTraceCylinders.twistLevels (v : V) : Set ((τ).Points (K v)) :=
  (τ).finiteCylinderLevels Λ C.exceptional (fun w =>
    let P := C.charts w
    (τ).localSplitTraceChartImage w P.pos P.lt_one P.twistChart) v

theorem FiniteTwistTraceCylinders.levels_eq_of_mem {v : V} (hv : v ∈ C.exceptional) :
    let P := C.charts v
    C.levels v = σ.localSplitTraceChartImage v P.pos P.lt_one P.chart := by
  unfold levels finiteCylinderLevels
  rw [ite_eq_left hv]

theorem FiniteTwistTraceCylinders.twistLevels_eq_of_mem {v : V} (hv : v ∈ C.exceptional) :
    let P := C.charts v
    C.twistLevels v = (τ).localSplitTraceChartImage v P.pos P.lt_one P.twistChart := by
  unfold twistLevels finiteCylinderLevels
  rw [ite_eq_left hv]

theorem FiniteTwistTraceCylinders.levels_eq_of_notMem {v : V} (hv : v ∉ C.exceptional) :
    C.levels v = K₁ σ Λ v := by
  unfold levels finiteCylinderLevels
  rw [ite_eq_right hv]

theorem FiniteTwistTraceCylinders.twistLevels_eq_of_notMem {v : V} (hv : v ∉ C.exceptional) :
    C.twistLevels v = K₁ τ Λ v := by
  unfold twistLevels finiteCylinderLevels
  rw [ite_eq_right hv]

theorem FiniteTwistTraceCylinders.image_levels_eq (v : V) :
    f v '' C.levels v = f' v '' C.twistLevels v := by
  by_cases hv : v ∈ C.exceptional
  · let P := C.charts v
    rw [C.levels_eq_of_mem hv, C.twistLevels_eq_of_mem hv,
      P.box.image_eq_central, P.twistBox.image_eq_central]
    exact P.centralImage_eq
  · rw [C.levels_eq_of_notMem hv, C.twistLevels_eq_of_notMem hv]
    exact C.orderImage_eq v hv

variable (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)

include hfg hspan

/-- The finite adelic trace cylinders have the same norm-multiplier image. -/
theorem FiniteTwistTraceCylinders.image_eq :
    σ.rationalNormMultiplierMap hσ (FiniteAdeles ℚ) '' σ.finiteLocalCylinder C.levels =
      σ.rationalTwistNormMultiplierMap hσ (FiniteAdeles ℚ) a ha '' (τ).finiteLocalCylinder C.twistLevels := by
  apply σ.image_finiteLocalCylinder_eq_of_local hσ a ha hfg hspan
  · filter_upwards [C.exceptional.eventually_cofinite_notMem] with v hv
    rw [C.levels_eq_of_notMem hv]
  · filter_upwards [C.exceptional.eventually_cofinite_notMem] with v hv
    rw [C.twistLevels_eq_of_notMem hv]
  · exact C.image_levels_eq

theorem FiniteTwistTraceCylinders.isCompact_isOpen :
    IsCompact (σ.finiteLocalCylinder C.levels) ∧ IsOpen (σ.finiteLocalCylinder C.levels) :=
  σ.isCompact_isOpen_finiteLocalCylinder Λ hfg hspan C.exceptional _ fun v _ =>
    let P := C.charts v
    ⟨σ.isCompact_localSplitTraceChartImage v P.pos P.lt_one P.chart, P.box.isOpen⟩

theorem FiniteTwistTraceCylinders.isCompact_isOpen_twist :
    IsCompact ((τ).finiteLocalCylinder C.twistLevels) ∧ IsOpen ((τ).finiteLocalCylinder C.twistLevels) :=
  (τ).isCompact_isOpen_finiteLocalCylinder Λ hfg hspan C.exceptional _ fun v _ =>
    let P := C.charts v
    ⟨(τ).isCompact_localSplitTraceChartImage v P.pos P.lt_one P.twistChart, P.twistBox.isOpen⟩

variable (σ hσ a ha Λ) in
/-- There are matching trace cylinders for any finitely generated spanning order. -/
theorem nonempty_finiteTwistTraceCylinders :
    Nonempty (σ.FiniteTwistTraceCylinders hσ a ha Λ) := by
  classical
  have hcharts (v : V) : Nonempty (σ.LocalTwistTraceBoxPair hσ a ha v) := by
    obtain ⟨r, hr, hr₁, e, e', he, he', hi, hm⟩ :=
      σ.exists_isometricLocalTwistTraceBoxes v hσ a ha Λ hfg hspan
    exact ⟨⟨r, hr, hr₁, e, e', he, he', hi, hm⟩⟩
  let good (v : V) := f v '' K₁ σ Λ v = f' v '' K₁ τ Λ v ∧
    (τ).localSimilitudeTraceBaseMass Λ v = σ.localSimilitudeTraceBaseMass Λ v
  have hgood : ∀ᶠ v : V in cofinite, good v :=
    (σ.eventually_rationalNormMultiplierMap_image_localCompletedOrder_one
      hσ a ha Λ hfg hspan).and
      (σ.eventually_localSimilitudeTraceBaseMass_eq_hermitianTwist hσ a ha Λ hfg hspan)
  let bad := (eventually_cofinite.mp hgood).toFinset
  have hout (v : V) (hv : v ∉ bad) : good v :=
    not_not.mp fun h => hv ((eventually_cofinite.mp hgood).mem_toFinset.mpr h)
  exact ⟨⟨bad, fun v => Classical.choice (hcharts v), fun v hv => (hout v hv).1,
    fun v hv => (hout v hv).2⟩⟩

end Twist

end Langlands.Shimura.AlgebraInvolution
