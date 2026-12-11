import Langlands.Analysis.Local.CompactKernelSectionHaar
import Langlands.Global.SimilitudeFiniteTwistTraceCylinders
import Langlands.Global.SimilitudeLocalSpecialUnitaryTraceHaar

/-! # Transport of local kernel trace Haar under an integral inner equivalence -/

noncomputable section

open Filter Function MeasureTheory MeasureTheory.Measure Metric Module NumberField Set
  TopologicalSpace
open Langlands.Algebra Langlands.Global Langlands.Global.FiniteAlgebraAdelicCoordinates
open Langlands.Haar Langlands.HarmonicAnalysis.UnitConjugation
open scoped ENNReal Pointwise TensorProduct Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.AlgebraInvolution

private theorem haar_eq_of_compactOpen {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ ν : Measure G) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
    {J : Subgroup G} (hJc : IsCompact (J : Set G)) (hJo : IsOpen (J : Set G))
    (h : μ J = ν J) : μ = ν := by
  let K : PositiveCompacts G := ⟨⟨J, hJc⟩, hJo.interior_eq.symm ▸ ⟨1, J.one_mem⟩⟩
  let : LocallyCompactSpace G := K.locallyCompactSpace_of_group
  exact (haarMeasure_unique μ K).trans
    ((congrArg (· • haarMeasure K) h).trans (haarMeasure_unique ν K).symm)

private def kernelEquivOfCompEq {G G' T : Type*} [Group G] [Group G'] [Group T]
    [TopologicalSpace G] [TopologicalSpace G'] (E : G' ≃ₜ* G)
    {p : G →* T} {p' : G' →* T} (hE : ∀ g, p (E g) = p' g) :
    p'.ker ≃ₜ* p.ker where
  toFun g := ⟨E g.val, (hE g.val).trans g.property⟩
  invFun g := ⟨E.symm g.val, (hE (E.symm g.val)).symm.trans
    ((congrArg p (E.apply_symm_apply g.val)).trans g.property)⟩
  left_inv g := Subtype.ext (E.symm_apply_apply g.val)
  right_inv g := Subtype.ext (E.apply_symm_apply g.val)
  map_mul' x y := Subtype.ext (_root_.map_mul E x.val y.val)
  continuous_toFun := (E.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (E.symm.continuous.comp continuous_subtype_val).subtype_mk _

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
  [IsSimpleRing B]

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "A" v:max => (K v ⊗[ℚ] B)
local notation "G" σ:max v:max => AlgebraInvolution.similitudes (AlgebraInvolution.baseChange σ (K v))
local notation "L" σ:max v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange σ (K v))
local notation "Z" σ:max => AlgebraInvolution.rationalCentralSimilitudeLie σ
local notation "O₁" σ:max Λ:max v:max =>
  AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
    (localCompletedOrder Λ v) 1

private local instance (v : V) : TopologicalSpace (A v) := moduleTopology (K v) _
private local instance (v : V) : Algebra ℚ (K v) := inferInstance
private local instance (v : V) : NontriviallyNormedField (K v) := completionNormedField v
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
private local instance (v : V) : SecondCountableTopology (K v) :=
  finiteCompletion_secondCountableTopology ℚ v

attribute [local instance 2000] LieRing.ofAssociativeRing

private local instance (σ : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (G σ v) := borel _
private local instance (σ : AlgebraInvolution ℚ B) (v : V) : BorelSpace (G σ v) := ⟨rfl⟩
private local instance (v : V) (P : Submodule (K v) (A v)) : MeasurableSpace P := borel _
private local instance (v : V) (P : Submodule (K v) (A v)) : BorelSpace P := ⟨rfl⟩
private local instance (σ : AlgebraInvolution ℚ B) (v : V) (T : Type*) [Group T]
    (p : (σ.baseChange (K v)).similitudes →* T) : MeasurableSpace p.ker := borel _
private local instance (σ : AlgebraInvolution ℚ B) (v : V) (T : Type*) [Group T]
    (p : (σ.baseChange (K v)).similitudes →* T) : BorelSpace p.ker := ⟨rfl⟩

private theorem measure_localKernelSectionProduct (σ : AlgebraInvolution ℚ B) (v : V)
    {T : Type*} [Group T] {p : (σ.baseChange (K v)).similitudes →* T}
    {r : ℝ} {hr : 0 < r} {hr₁ : r < 1}
    {e : closedBall (0 : L σ v) r ≃ₜ (σ.baseChange (K v)).normSimilitudeCongruence hr.le hr₁}
    (h : σ.IsLocalNormMultiplierTraceBox v hr hr₁ e p) :
    let J := ((σ.baseChange (K v)).normSimilitudeKernelCongruence p hr hr₁).toSubgroup
    σ.localSimilitudeTraceHaar v
        (kernelSectionProduct p (σ.localCentralTraceChartImage v hr hr₁ e) J) =
      localSubspaceTraceVolume v (Z σ) σ.rationalCentralSimilitudeTraceForm_nondegenerate
        (closedBall (0 : A v) r) *
      σ.localSpecialUnitaryTraceHaar v p hr hr₁ e h.kernel_iff J := by
  dsimp only
  have hsubset :
      σ.localSpecialUnitaryTraceChartImage v hr hr₁ e ⊆ Set.range (Subtype.val : p.ker → G σ v) :=
    fun x hx => ⟨⟨x, h.subset_ker hx⟩, rfl⟩
  have hJ : Subtype.val ''
      (((σ.baseChange (K v)).normSimilitudeKernelCongruence p hr hr₁).toSubgroup : Set p.ker) =
        σ.localSpecialUnitaryTraceChartImage v hr hr₁ e := by
    rw [show (((σ.baseChange (K v)).normSimilitudeKernelCongruence p hr hr₁).toSubgroup :
      Set p.ker) = _ from
      (σ.preimage_localSpecialUnitaryTraceChartImage v p hr hr₁ e h.kernel_iff).symm]
    exact image_preimage_eq_of_subset hsubset
  rw [kernelSectionProduct, hJ, ← h.eq_mul, h.measure_eq]
  exact congrArg (_ * ·) (σ.measure_localSpecialUnitaryTraceHaar v p hr hr₁ e h.kernel_iff).symm

variable {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind} {a : Bˣ} {ha : σ (a : B) = a}

local notation "τ" => σ.hermitianTwist a ha
local notation "p" v:max => AlgebraInvolution.rationalNormMultiplierMap σ hσ (K v)
local notation "p'" v:max => AlgebraInvolution.rationalTwistNormMultiplierMap σ hσ (K v) a ha

variable {v : V}

/-- Local special unitary trace Haar from the original chart of a pair. -/
def LocalTwistTraceBoxPair.kernelHaar (P : σ.LocalTwistTraceBoxPair hσ a ha v) :
    Measure (p v).ker :=
  σ.localSpecialUnitaryTraceHaar v (p v) P.pos P.lt_one P.chart P.box.kernel_iff

/-- Local special unitary trace Haar from the twisted chart of a pair. -/
def LocalTwistTraceBoxPair.twistKernelHaar (P : σ.LocalTwistTraceBoxPair hσ a ha v) :
    Measure (p' v).ker :=
  (τ).localSpecialUnitaryTraceHaar v (p' v) P.pos P.lt_one P.twistChart P.twistBox.kernel_iff

variable (P : σ.LocalTwistTraceBoxPair hσ a ha v)

theorem LocalTwistTraceBoxPair.isHaarMeasure_kernelHaar : P.kernelHaar.IsHaarMeasure :=
  σ.isHaarMeasure_localSpecialUnitaryTraceHaar v _ P.pos P.lt_one P.chart P.box.kernel_iff

theorem LocalTwistTraceBoxPair.isHaarMeasure_twistKernelHaar : P.twistKernelHaar.IsHaarMeasure :=
  (τ).isHaarMeasure_localSpecialUnitaryTraceHaar v _ P.pos P.lt_one P.twistChart P.twistBox.kernel_iff

variable
  (he : ∀ x, σ.cofiniteHermitianTwistIntertwiner hσ a ha v
      ((σ.hermitianTwist a ha).baseChange (K v) x) =
    σ.baseChange (K v) (σ.cofiniteHermitianTwistIntertwiner hσ a ha v x))

private def localTwistPointsEquiv : G τ v ≃ₜ* G σ v :=
  σ.cofiniteHermitianTwistPointsEquiv hσ a ha v he

local notation "E" => localTwistPointsEquiv he
local notation "C" => σ.localCentralTraceChartImage v P.pos P.lt_one P.chart
local notation "C'" =>
  localCentralTraceChartImage v (σ.hermitianTwist a ha) P.pos P.lt_one P.twistChart

private theorem image_centralTraceBox : E '' C' = C := by
  let e := σ.cofiniteHermitianTwistIntertwiner hσ a ha v
  let u := Units.map (evalTensor v).toMonoidHom (σ.cofiniteHermitianTwistFactor hσ a ha)
  have hfix {z : A v} (hz : z ∈ (Z σ).baseChange (K v)) (g : G τ v)
      (hg : (g.1.1 : A v) = NormedSpace.exp z) :
      ((E g).1.1 : A v) = NormedSpace.exp z := by
    change ((pointsHomeomorphOfEquiv (τ) σ e he g).1.1 : A v) = _
    rw [pointsHomeomorphOfEquiv_unit, hg]
    change (u : A v) * NormedSpace.exp z * (↑u⁻¹ : A v) = _
    have hc := (σ.commute_of_mem_baseChange_rationalCentralSimilitudeLie (K v) hz
      (u : A v)).exp_left
    rw [← hc.eq, mul_assoc, Units.mul_inv, mul_one]
  have hZ := σ.rationalCentralSimilitudeLie_hermitianTwist a ha
  apply Set.Subset.antisymm
  · rintro _ ⟨g, hg, rfl⟩
    obtain ⟨z, hz, hb, hv⟩ :=
      (τ).mem_localCentralTraceChartImage v P.pos P.lt_one P.twistChart P.twistBox.haar.1 g hg
    rw [hZ] at hz
    obtain ⟨x, hx, hxv⟩ :=
      σ.exists_mem_localCentralTraceChartImage v P.pos P.lt_one P.chart P.box.haar.1 hz hb
    have hEx : E g = x :=
      (σ.baseChange (K v)).underlyingUnit_injective (algebraMap (K v) (A v)).injective
        (Units.ext ((hfix hz g hv).trans hxv.symm))
    rwa [hEx]
  · intro x hx
    obtain ⟨z, hz, hb, hxv⟩ :=
      σ.mem_localCentralTraceChartImage v P.pos P.lt_one P.chart P.box.haar.1 x hx
    obtain ⟨g, hg, hgv⟩ :=
      (τ).exists_mem_localCentralTraceChartImage v P.pos P.lt_one P.twistChart P.twistBox.haar.1
        (by simpa only [hZ] using hz) hb
    exact ⟨g, hg,
      (σ.baseChange (K v)).underlyingUnit_injective (algebraMap (K v) (A v)).injective
        (Units.ext ((hfix hz g hgv).trans hxv.symm))⟩

variable (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
  (hΛ : ∀ x, σ.cofiniteHermitianTwistIntertwiner hσ a ha v x ∈ localCompletedOrder Λ v ↔
    x ∈ localCompletedOrder Λ v)

include he hfg hspan hΛ

private theorem map_localSimilitudeTraceHaar_eq
    (hmass : (τ).localSimilitudeTraceBaseMass Λ v = σ.localSimilitudeTraceBaseMass Λ v) :
    ((τ).localSimilitudeTraceHaar v).map E = σ.localSimilitudeTraceHaar v := by
  let μ := σ.localSimilitudeTraceHaar v
  let μ' := (τ).localSimilitudeTraceHaar v
  let : T2Space (G σ v) := σ.points_t2Space (K v)
  let : SecondCountableTopology (G σ v) := Shimura.KottwitzLocal.points_secondCountableTopology σ (K v)
  let : μ.IsHaarMeasure := (σ.localSimilitudeTraceHaar_spec v).1
  let : μ'.IsHaarMeasure := ((τ).localSimilitudeTraceHaar_spec v).1
  let : (μ'.map E).IsHaarMeasure := (E).isHaarMeasure_map μ'
  obtain ⟨hOc, hOo⟩ := σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan
    (N := 1) one_ne_zero v
  have hOc' := ((τ).isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan
    (N := 1) one_ne_zero v).1
  apply haar_eq_of_compactOpen _ _ hOc hOo
  have hEm : Measurable (E : G τ v → G σ v) := (E).continuous.measurable
  rw [Measure.map_apply hEm hOo.measurableSet]
  have hpre : E ⁻¹' (O₁ σ Λ v : Set (G σ v)) = O₁ τ Λ v :=
    Set.ext (σ.cofiniteHermitianTwistPointsEquiv_mem_order_one hσ a ha v he Λ hΛ)
  rw [hpre]
  change (μ' (O₁ τ Λ v)).toNNReal = (μ (O₁ σ Λ v)).toNNReal at hmass
  have h := congrArg (fun t : NNReal => (t : ENNReal)) hmass
  simpa only [ENNReal.coe_toNNReal hOc'.measure_ne_top, ENNReal.coe_toNNReal hOc.measure_ne_top]
    using h

set_option maxHeartbeats 1400000 in
/-- At an order-preserving place with matching ambient trace mass, the order
intersections of the two kernels have the same special unitary trace mass. -/
theorem LocalTwistTraceBoxPair.orderKernelMass_eq
    (hmass : (τ).localSimilitudeTraceBaseMass Λ v = σ.localSimilitudeTraceBaseMass Λ v) :
    P.twistKernelHaar ((O₁ τ Λ v).subgroupOf (p' v).ker) =
      P.kernelHaar ((O₁ σ Λ v).subgroupOf (p v).ker) := by
  let F : (p' v).ker ≃ₜ* (p v).ker :=
    kernelEquivOfCompEq E (σ.rationalNormMultiplierMap_cofiniteHermitianTwistPointsEquiv
      hσ a ha v he)
  let J := ((σ.baseChange (K v)).normSimilitudeKernelCongruence (p v) P.pos P.lt_one).toSubgroup
  let J' := ((τ).baseChange (K v)).normSimilitudeKernelCongruence (p' v) P.pos P.lt_one
  let J₁ : Subgroup (p v).ker := J'.toSubgroup.map F.toMonoidHom
  let μ := σ.localSimilitudeTraceHaar v
  let μ' := (τ).localSimilitudeTraceHaar v
  let ν := P.kernelHaar
  let ν' := P.twistKernelHaar
  let ZK := (Z σ).baseChange (K v)
  let q := localSubspaceTraceVolume v σ.rationalCentralSimilitudeLie
    σ.rationalCentralSimilitudeTraceForm_nondegenerate (closedBall (0 : A v) P.radius)
  let γ := localSubspaceTraceHaar v σ.rationalCentralSimilitudeLie
    σ.rationalCentralSimilitudeTraceForm_nondegenerate
  let : γ.IsAddHaarMeasure := (localSubspaceTraceHaar_spec v _ _).1
  let : ProperSpace ZK := FiniteDimensional.proper (K v) ZK
  have hq₀ : q ≠ 0 := (measure_closedBall_pos γ (0 : ZK) P.pos).ne'
  have hqtop : q ≠ ∞ := (isCompact_closedBall (0 : ZK) P.radius).measure_ne_top
  let : T2Space (G σ v) := σ.points_t2Space (K v)
  let : SecondCountableTopology (G σ v) := Shimura.KottwitzLocal.points_secondCountableTopology σ (K v)
  let : SecondCountableTopology (p v).ker := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : μ.IsHaarMeasure := (σ.localSimilitudeTraceHaar_spec v).1
  let : ν.IsHaarMeasure := P.isHaarMeasure_kernelHaar
  let : ν'.IsHaarMeasure := P.isHaarMeasure_twistKernelHaar
  let : (ν'.map F).IsHaarMeasure := F.isHaarMeasure_map ν'
  have hμ : μ'.map E = μ := map_localSimilitudeTraceHaar_eq he Λ hfg hspan hΛ hmass
  have hC := image_centralTraceBox P he
  have hCc := σ.isCompact_localCentralTraceChartImage v P.pos P.lt_one P.chart
  have hJc : IsCompact (J : Set (p v).ker) :=
    σ.isCompact_normSimilitudeKernelCongruence v _ P.pos P.lt_one P.chart P.box.kernel_iff
  have hJo : IsOpen (J : Set (p v).ker) :=
    ((σ.baseChange (K v)).normSimilitudeKernelCongruence (p v) P.pos P.lt_one).isOpen
  have hJ'c : IsCompact (J' : Set (p' v).ker) :=
    (τ).isCompact_normSimilitudeKernelCongruence v _ P.pos P.lt_one P.twistChart P.twistBox.kernel_iff
  have hJ₁set : (J₁ : Set (p v).ker) = F '' (J' : Set (p' v).ker) := rfl
  have hJ₁c : IsCompact (J₁ : Set (p v).ker) := hJ₁set ▸ hJ'c.image F.continuous
  have hJ₁o : IsOpen (J₁ : Set (p v).ker) := hJ₁set ▸ F.isOpenMap _ J'.isOpen
  have hJm : ν J ≠ 0 := (hJo.measure_pos ν ⟨1, J.one_mem⟩).ne'
  have hJt : ν J ≠ ∞ := hJc.measure_ne_top
  have hJvol : μ (kernelSectionProduct (p v) C J) = q * ν J :=
    measure_localKernelSectionProduct σ v P.box.toIsLocalNormMultiplierTraceBox
  have hJ'vol : μ' (kernelSectionProduct (p' v) C' J'.toSubgroup) = q * ν' J' := by
    rw [show q = _ from P.centralMass_eq]
    exact measure_localKernelSectionProduct (τ) v P.twistBox.toIsLocalNormMultiplierTraceBox
  have himage : E '' kernelSectionProduct (p' v) C' J'.toSubgroup =
      kernelSectionProduct (p v) C J₁ := by
    change _ = (Subtype.val '' (F '' (J' : Set (p' v).ker))) * C
    rw [kernelSectionProduct, Set.image_mul, hC, Set.image_image, Set.image_image]
    rfl
  have hJ₁vol : μ (kernelSectionProduct (p v) C J₁) = q * ν' J' := by
    have hm : MeasurableSet (kernelSectionProduct (p v) C J₁) :=
      ((hJ₁c.image continuous_subtype_val).mul hCc).measurableSet
    have hEm : Measurable (E : G τ v → G σ v) := (E).continuous.measurable
    rw [← hμ, Measure.map_apply hEm hm, ← himage,
      preimage_image_eq _ (E).injective, hJ'vol]
  have hcross := measure_kernelSectionProduct_cross (p v) μ ν hCc P.box.injOn
    J J₁ hJc hJo hJ₁c hJ₁o
  rw [hJvol, hJ₁vol, mul_assoc, mul_assoc, ENNReal.mul_right_inj hq₀ hqtop,
    mul_comm (ν' J') (ν J), ENNReal.mul_right_inj hJm hJt] at hcross
  have hFm : Measurable (F : (p' v).ker → (p v).ker) := F.continuous.measurable
  have hνmass : (ν'.map F) J₁ = ν J₁ := by
    rw [Measure.map_apply hFm hJ₁o.measurableSet]
    change ν' (F ⁻¹' (F '' (J' : Set (p' v).ker))) = _
    rw [preimage_image_eq _ F.injective, hcross]
  have hν : ν'.map F = ν := haar_eq_of_compactOpen _ _ hJ₁c hJ₁o hνmass
  have hOo := (σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan
    (N := 1) one_ne_zero v).2.preimage
      (continuous_subtype_val : Continuous (Subtype.val : (p v).ker → G σ v))
  have hOm : MeasurableSet ((O₁ σ Λ v).subgroupOf (p v).ker : Set (p v).ker) :=
    hOo.measurableSet
  have hOpre :
      F ⁻¹' ((O₁ σ Λ v).subgroupOf (p v).ker : Set (p v).ker) =
        (O₁ τ Λ v).subgroupOf (p' v).ker :=
    Set.ext fun g => σ.cofiniteHermitianTwistPointsEquiv_mem_order_one hσ a ha v he Λ hΛ g.val
  change ν' _ = ν _
  rw [← hν, Measure.map_apply hFm hOm, hOpre]

end Langlands.Shimura.AlgebraInvolution
