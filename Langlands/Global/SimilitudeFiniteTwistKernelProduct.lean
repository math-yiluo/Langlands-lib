import Langlands.Global.SimilitudeCofiniteKernelTraceHaar
import Langlands.Global.SimilitudeFiniteKernelTraceProduct

/-! # Finite trace cylinders and their norm-multiplier kernel fibers -/

noncomputable section

open Filter MeasureTheory Metric Module NumberField Set
open Langlands.Algebra Langlands.Global Langlands.HarmonicAnalysis.UnitConjugation
open Langlands.QuotientIntegration
open scoped BigOperators ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B] [IsSimpleRing B]

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "A" v:max => (K v ⊗[ℚ] B)
local notation "Af" => FiniteAdeles ℚ
local notation "G" σ:max v:max => AlgebraInvolution.similitudes (AlgebraInvolution.baseChange σ (K v))
local notation "L" σ:max v:max =>
  AlgebraInvolution.similitudeLieAlgebra (AlgebraInvolution.baseChange σ (K v))
local notation "O" σ:max Λ:max v:max =>
  AlgebraInvolution.orderCongruenceSubgroup (AlgebraInvolution.baseChange σ (K v))
    (localCompletedOrder Λ v) 1

private local instance (priority := high) (v : V) : Algebra ℚ (K v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (NumberField.RingOfIntegers ℚ) ℚ v
private local instance (v : V) : TopologicalSpace (A v) := moduleTopology (K v) _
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
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ

attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance] finiteAdelicBorel

private local instance (σ : AlgebraInvolution ℚ B) (v : V) : MeasurableSpace (G σ v) := borel _
private local instance (σ : AlgebraInvolution ℚ B) (v : V) : BorelSpace (G σ v) := ⟨rfl⟩
private local instance (v : V) (P : Submodule (K v) (A v)) : MeasurableSpace P := borel _
private local instance (v : V) (P : Submodule (K v) (A v)) : BorelSpace P := ⟨rfl⟩
private local instance {H T : Type*} [Group H] [Group T] [TopologicalSpace H]
    (p : H →* T) : MeasurableSpace p.ker := borel _
private local instance {H T : Type*} [Group H] [Group T] [TopologicalSpace H]
    (p : H →* T) : BorelSpace p.ker := ⟨rfl⟩

variable (σ : AlgebraInvolution ℚ B)

private def localCentralTraceBallMass (v : V) (r : ℝ) : ℝ≥0∞ :=
  localSubspaceTraceVolume v σ.rationalCentralSimilitudeLie
    σ.rationalCentralSimilitudeTraceForm_nondegenerate (closedBall (0 : A v) r)

private theorem localCentralTraceBallMass_ne_zero_ne_top (v : V) {r : ℝ} (hr : 0 < r) :
    σ.localCentralTraceBallMass v r ≠ 0 ∧ σ.localCentralTraceBallMass v r ≠ ∞ := by
  let Z := σ.rationalCentralSimilitudeLie
  let μ := localSubspaceTraceHaar v Z σ.rationalCentralSimilitudeTraceForm_nondegenerate
  let : μ.IsAddHaarMeasure := (localSubspaceTraceHaar_spec v Z _).1
  let : ProperSpace (Z.baseChange (K v)) := FiniteDimensional.proper (K v) _
  change μ (closedBall 0 r) ≠ 0 ∧ μ (closedBall 0 r) ≠ ∞
  exact ⟨(measure_closedBall_pos μ 0 hr).ne', (isCompact_closedBall _ _).measure_ne_top⟩

section SingleCylinder

variable {T : Type*} [Group T] {Tᵥ : V → Type*} [∀ v, Group (Tᵥ v)]
  (p : σ.FiniteAdelicPoints →* T) (pᵥ : ∀ v : V, σ.Points (K v) →* Tᵥ v)
  (hker : ∀ (v : V) (x : p.ker), pᵥ v (σ.finiteLocalMap v x.val) = 1)
  (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
  (hc : IsClosed (p.ker : Set σ.FiniteAdelicPoints))
  (s : Finset V) (r : V → ℝ) (hr : ∀ v, 0 < r v) (hr₁ : ∀ v, r v < 1)
  (e : ∀ v : V, closedBall (0 : L σ v) (r v) ≃ₜ
    (σ.baseChange (K v)).normSimilitudeCongruence (hr v).le (hr₁ v))
  (he : ∀ v : V, σ.IsLocalNormMultiplierTraceBox v (hr v) (hr₁ v) (e v) (pᵥ v))

set_option quotPrecheck false in
local notation "νᵥ" => fun v : V =>
  AlgebraInvolution.localSpecialUnitaryTraceHaar σ v (pᵥ v) (hr v) (hr₁ v) (e v) (he v).kernel_iff
local notation "J" v:max => Subgroup.subgroupOf (O σ Λ v) (MonoidHom.ker (pᵥ v))

private def finiteTraceKernelHaar : Measure p.ker :=
  σ.finiteKernelOrderHaar p pᵥ hker Λ hfg hspan hc (∏ v : s, (νᵥ) v (SetLike.coe (J v)))

set_option maxHeartbeats 1300000 in
private theorem finiteTraceKernelHaar_properties
    (hcᵥ : ∀ v : V, IsClosed ((pᵥ v).ker : Set (σ.Points (K v))))
    (hdetect : ∀ g : σ.FiniteAdelicPoints,
      (∀ v : V, pᵥ v (σ.finiteLocalMap v g) = 1) → g ∈ p.ker)
    {factor : V → ℝ≥0} {μ : Measure σ.FiniteAdelicPoints}
    (hμ : σ.IsCongruenceTamagawaFiniteProduct Λ σ.localSimilitudeTraceHaar factor 1 μ)
    (hbase : ∀ v ∉ s, factor v * σ.localSimilitudeTraceBaseMass Λ v = 1) :
    let ν := σ.finiteTraceKernelHaar p pᵥ hker Λ hfg hspan hc s r hr hr₁ e he
    let D := σ.finiteLocalCylinder (σ.finiteCylinderLevels Λ s
      (fun v => σ.localSplitTraceChartImage v (hr v) (hr₁ v) (e v)))
    ν.IsHaarMeasure ∧ ∀ g ∈ D,
      let mass := ν (rightCosetFiber p.ker D g)
      mass ≠ 0 ∧ mass ≠ ∞ ∧ μ D = (∏ v ∈ s, (factor v : ℝ≥0∞) *
        σ.localCentralTraceBallMass v (r v)) * mass := by
  classical
  intro ν D
  let : ∀ v : V, ((νᵥ) v).IsHaarMeasure := fun v =>
    σ.isHaarMeasure_localSpecialUnitaryTraceHaar v (pᵥ v) (hr v) (hr₁ v) (e v) (he v).kernel_iff
  obtain ⟨hpos, hfin⟩ :=
    σ.finiteKernelOrderMass_prod_ne_zero_ne_top pᵥ Λ hfg hspan hcᵥ s (νᵥ)
  refine ⟨σ.isHaarMeasure_finiteKernelOrderHaar p pᵥ hker Λ hfg hspan hc _ hpos hfin, ?_⟩
  intro g hg
  let U := σ.finiteCylinderLevels Λ s
    (fun v => σ.localSplitTraceChartImage v (hr v) (hr₁ v) (e v))
  let W := σ.finiteCylinderLocalKernelLevel pᵥ Λ s r hr hr₁
  let Jₛ (v : V) := (σ.baseChange (K v)).normSimilitudeKernelCongruence (pᵥ v) (hr v) (hr₁ v)
  have hW (v : V) (hv : v ∈ s) : W v = (Jₛ v).toSubgroup := by
    simp only [W, finiteCylinderLocalKernelLevel, ite_eq_left hv, Jₛ]
  have hWbase (v : V) (hv : v ∉ s) : W v = J v := by
    simp only [W, finiteCylinderLocalKernelLevel, ite_eq_right hv]
  have hWo (v : V) : IsOpen (W v : Set (pᵥ v).ker) := by
    by_cases hv : v ∈ s
    · rw [hW v hv]
      exact (Jₛ v).isOpen'
    · rw [hWbase v hv]
      exact (σ.isCompact_isOpen_localKernelOrder pᵥ Λ hfg hspan v (hcᵥ v)).2
  have hWc (v : V) (hv : v ∈ s) : IsCompact (W v : Set (pᵥ v).ker) := by
    rw [hW v hv]
    exact σ.isCompact_normSimilitudeKernelCongruence v (pᵥ v) (hr v) (hr₁ v) (e v) (he v).kernel_iff
  have hmass : ν (rightCosetFiber p.ker D g) = ∏ v ∈ s, (νᵥ) v (SetLike.coe (W v)) := by
    rw [σ.rightCosetFiber_finiteCylinderLevels p pᵥ hker Λ s r hr hr₁ e he hg]
    rw [← Finset.prod_coe_sort (s := s) (f := fun v => (νᵥ) v (SetLike.coe (W v)))]
    exact σ.measure_finiteKernelOrderHaar_cylinder p pᵥ hker Λ hfg hspan hc hcᵥ hdetect s (νᵥ)
      W hWo hWbase
  refine ⟨hmass.trans_ne (Finset.prod_ne_zero_iff.mpr fun v _ =>
    ((hWo v).measure_pos ((νᵥ) v) ⟨1, (W v).one_mem⟩).ne'), hmass.trans_ne
    (ENNReal.prod_ne_top fun v hv => ((hWc v hv).measure_lt_top (μ := (νᵥ) v)).ne), ?_⟩
  have hUbox (v : V) : IsCompact (σ.localSplitTraceChartImage v (hr v) (hr₁ v) (e v)) ∧
      IsOpen (σ.localSplitTraceChartImage v (hr v) (hr₁ v) (e v)) :=
    ⟨σ.isCompact_localSplitTraceChartImage v (hr v) (hr₁ v) (e v), (he v).isOpen⟩
  have hUbase (v : V) (hv : v ∉ s) : U v = (O σ Λ v : Set (G σ v)) := by
    simp only [U, finiteCylinderLevels, ite_eq_right hv]
  have hU (v : V) : IsCompact (U v) ∧ IsOpen (U v) := by
    by_cases hv : v ∈ s
    · simpa only [U, finiteCylinderLevels, ite_eq_left hv] using hUbox v
    · rw [hUbase v hv]
      exact σ.isCompact_isOpen_localCompletedOrderCongruence Λ hfg hspan (N := 1) one_ne_zero v
  obtain ⟨hDc, hDo⟩ := σ.isCompact_isOpen_finiteLocalCylinder Λ hfg hspan s _ (fun v _ => hUbox v)
  obtain ⟨m, hm, hμD⟩ := hμ.2.2.2.2.2 U hU
    (s.eventually_cofinite_notMem.mono hUbase) hDc hDo
  have hprod : HasProd (fun v => factor v * (σ.localSimilitudeTraceHaar v (U v)).toNNReal)
      (∏ v ∈ s, factor v * (σ.localSimilitudeTraceHaar v (U v)).toNNReal) :=
    hasProd_prod_of_ne_finset_one fun v hv => by
      rw [hUbase v hv]
      exact hbase v hv
  change μ D = _ at hμD
  rw [hμD, hm.unique hprod, div_one, ENNReal.ofNNReal_finsetProd, hmass, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v hv
  let mᵥ := σ.localSimilitudeTraceHaar v
  let : mᵥ.IsHaarMeasure := (σ.localSimilitudeTraceHaar_spec v).1
  have hcompact : IsCompact (X := G σ v) (U v) := (hU v).1
  have htop : mᵥ (U v) ≠ ∞ := hcompact.measure_ne_top
  rw [ENNReal.coe_mul]
  change (factor v : ℝ≥0∞) * ((mᵥ (U v)).toNNReal : ℝ≥0∞) = _
  rw [ENNReal.coe_toNNReal htop, hW v hv]
  simp only [mᵥ, U, finiteCylinderLevels, ite_eq_left hv, (he v).measure_eq, Jₛ,
    localCentralTraceBallMass, mul_assoc]
  exact congrArg (fun x => (factor v : ℝ≥0∞) * (σ.localCentralTraceBallMass v (r v) * x))
    (σ.measure_localSpecialUnitaryTraceHaar v (pᵥ v) (hr v) (hr₁ v) (e v) (he v).kernel_iff).symm

end SingleCylinder

section Twist

variable (hσ : σ.IsSecondKind) (a : Bˣ) (ha : σ (a : B) = a)
  (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "p" v:max => AlgebraInvolution.rationalNormMultiplierMap σ hσ (K v)
local notation "p'" v:max => AlgebraInvolution.rationalTwistNormMultiplierMap σ hσ (K v) a ha
local notation "pF" => AlgebraInvolution.rationalFiniteNormMultiplierMap σ hσ
local notation "pF'" => AlgebraInvolution.rationalTwistFiniteNormMultiplierMap σ hσ a ha

include hfg hspan in
set_option maxHeartbeats 1000000 in
/-- The exceptional set can also contain all places where the kernel order masses differ. -/
theorem exists_finiteTwistTraceCylinders_orderKernelMass_eq :
    ∃ C : σ.FiniteTwistTraceCylinders hσ a ha Λ, ∀ v ∉ C.exceptional,
      (C.charts v).twistKernelHaar ((O τ Λ v).subgroupOf (p' v).ker) =
        (C.charts v).kernelHaar ((O σ Λ v).subgroupOf (p v).ker) := by
  classical
  obtain ⟨C⟩ := σ.nonempty_finiteTwistTraceCylinders hσ a ha Λ hfg hspan
  have hgood := σ.cofiniteHermitianTwistIntertwiner_eventually hσ a ha Λ hfg hspan
  let bad := (eventually_cofinite.mp hgood).toFinset
  refine ⟨{ exceptional := C.exceptional ∪ bad
            charts := C.charts
            orderImage_eq := fun v hv => C.orderImage_eq v fun h => hv (Finset.mem_union_left _ h)
            baseMass_eq := fun v hv => C.baseMass_eq v fun h => hv (Finset.mem_union_left _ h) }, ?_⟩
  intro v hv
  have hbad : v ∉ bad := fun h => hv (Finset.mem_union_right _ h)
  have h := not_not.mp fun h => hbad ((eventually_cofinite.mp hgood).mem_toFinset.mpr h)
  exact (C.charts v).orderKernelMass_eq h.1 Λ hfg hspan h.2
    (C.baseMass_eq v fun h => hv (Finset.mem_union_left _ h))

variable {σ hσ a ha Λ}
  (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

private theorem finiteKernel_closed : IsClosed ((pF).ker : Set σ.FiniteAdelicPoints) :=
  σ.isClosed_rationalNormMultiplierMap_ker hσ (finBasis ℚ B) Af

private theorem twistFiniteKernel_closed : IsClosed ((pF').ker : Set (τ).FiniteAdelicPoints) :=
  σ.isClosed_rationalTwistNormMultiplierMap_ker hσ (finBasis ℚ B) Af a ha

omit [Nontrivial B] in
private theorem finiteKernel_components (v : V) (x : (pF).ker) :
    (p v) (σ.finiteLocalMap v x.val) = 1 :=
  (σ.mem_rationalFiniteNormMultiplierMap_ker_iff hσ x.val).mp x.property v

omit [Nontrivial B] in
private theorem twistFiniteKernel_components (v : V) (x : (pF').ker) :
    (p' v) ((τ).finiteLocalMap v x.val) = 1 :=
  (σ.mem_rationalTwistFiniteNormMultiplierMap_ker_iff hσ a ha x.val).mp x.property v

/-- Kernel Haar whose order cylinder has the product of the exceptional order masses. -/
def FiniteTwistTraceCylinders.kernelHaar : Measure (pF).ker :=
  σ.finiteTraceKernelHaar pF (fun v => p v) finiteKernel_components Λ hfg hspan finiteKernel_closed
    C.exceptional (fun v => (C.charts v).radius) (fun v => (C.charts v).pos)
    (fun v => (C.charts v).lt_one) (fun v => (C.charts v).chart) (fun v => (C.charts v).box.toIsLocalNormMultiplierTraceBox)

/-- The corresponding normalization for the twisted finite adelic kernel. -/
def FiniteTwistTraceCylinders.twistKernelHaar : Measure (pF').ker :=
  (τ).finiteTraceKernelHaar pF' (fun v => p' v) twistFiniteKernel_components Λ hfg hspan
    twistFiniteKernel_closed C.exceptional (fun v => (C.charts v).radius) (fun v => (C.charts v).pos)
    (fun v => (C.charts v).lt_one) (fun v => (C.charts v).twistChart) (fun v => (C.charts v).twistBox.toIsLocalNormMultiplierTraceBox)

/-- The product of the central trace ball masses and convergence factors at the
exceptional places. -/
def FiniteTwistTraceCylinders.centralMassFactor (factor : V → ℝ≥0) : ℝ≥0∞ :=
  ∏ v ∈ C.exceptional, (factor v : ℝ≥0∞) * σ.localCentralTraceBallMass v (C.charts v).radius

theorem FiniteTwistTraceCylinders.centralMassFactor_ne_zero_ne_top {factor : V → ℝ≥0}
    (hfactor : ∀ v ∈ C.exceptional, factor v ≠ 0) :
    C.centralMassFactor factor ≠ 0 ∧ C.centralMassFactor factor ≠ ∞ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun v hv => mul_ne_zero (ENNReal.coe_ne_zero.mpr (hfactor v hv))
    (σ.localCentralTraceBallMass_ne_zero_ne_top v (C.charts v).pos).1,
  ENNReal.prod_ne_top fun v _ => ENNReal.mul_ne_top ENNReal.coe_ne_top
    (σ.localCentralTraceBallMass_ne_zero_ne_top v (C.charts v).pos).2⟩

set_option maxHeartbeats 1300000 in
/-- On matched finite cylinders the same central factor relates ambient mass to
kernel fiber mass for the original group and the twist. -/
theorem FiniteTwistTraceCylinders.measure_eq_centralMassFactor_mul_kernelHaar
    {factor : V → ℝ≥0} {μ : Measure σ.FiniteAdelicPoints} {μ' : Measure (τ).FiniteAdelicPoints}
    (hμ : σ.IsCongruenceTamagawaFiniteProduct Λ σ.localSimilitudeTraceHaar factor 1 μ)
    (hμ' : (τ).IsCongruenceTamagawaFiniteProduct Λ (τ).localSimilitudeTraceHaar factor 1 μ')
    (hbase : ∀ v ∉ C.exceptional, factor v * σ.localSimilitudeTraceBaseMass Λ v = 1) :
    let D := σ.finiteLocalCylinder C.levels
    let D' := (τ).finiteLocalCylinder C.twistLevels
    let ν := C.kernelHaar hfg hspan
    let ν' := C.twistKernelHaar hfg hspan
    ν.IsHaarMeasure ∧ ν'.IsHaarMeasure ∧
      (∀ g ∈ D, let mass := ν (rightCosetFiber (pF).ker D g)
        mass ≠ 0 ∧ mass ≠ ∞ ∧ μ D = C.centralMassFactor factor * mass) ∧
      (∀ g ∈ D', let mass := ν' (rightCosetFiber (pF').ker D' g)
        mass ≠ 0 ∧ mass ≠ ∞ ∧ μ' D' = C.centralMassFactor factor * mass) := by
  obtain ⟨hν, horig⟩ := σ.finiteTraceKernelHaar_properties pF (fun v => p v) finiteKernel_components
    Λ hfg hspan finiteKernel_closed C.exceptional (fun v => (C.charts v).radius)
    (fun v => (C.charts v).pos) (fun v => (C.charts v).lt_one) (fun v => (C.charts v).chart)
    (fun v => (C.charts v).box.toIsLocalNormMultiplierTraceBox)
    (fun v => σ.isClosed_rationalNormMultiplierMap_ker hσ (finBasis ℚ B) (K v))
    (fun g => (σ.mem_rationalFiniteNormMultiplierMap_ker_iff hσ g).mpr) hμ hbase
  obtain ⟨hν', htwist⟩ := (τ).finiteTraceKernelHaar_properties pF' (fun v => p' v)
    twistFiniteKernel_components Λ hfg hspan twistFiniteKernel_closed C.exceptional
    (fun v => (C.charts v).radius) (fun v => (C.charts v).pos) (fun v => (C.charts v).lt_one)
    (fun v => (C.charts v).twistChart) (fun v => (C.charts v).twistBox.toIsLocalNormMultiplierTraceBox)
    (fun v => σ.isClosed_rationalTwistNormMultiplierMap_ker hσ (finBasis ℚ B) (K v) a ha)
    (fun g => (σ.mem_rationalTwistFiniteNormMultiplierMap_ker_iff hσ a ha g).mpr) hμ'
    (fun v hv => (congrArg (factor v * ·) (C.baseMass_eq v hv)).trans (hbase v hv))
  have hcentral : (∏ v ∈ C.exceptional, (factor v : ℝ≥0∞) *
      (τ).localCentralTraceBallMass v (C.charts v).radius) = C.centralMassFactor factor := by
    apply Finset.prod_congr rfl
    intro v _
    exact congrArg ((factor v : ℝ≥0∞) * ·) (C.charts v).centralMass_eq.symm
  rw [hcentral] at htwist
  exact ⟨hν, hν', horig, htwist⟩

end Twist

end Langlands.Shimura.AlgebraInvolution
