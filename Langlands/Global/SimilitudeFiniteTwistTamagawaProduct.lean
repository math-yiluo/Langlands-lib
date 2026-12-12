import Langlands.Global.SimilitudeFiniteKernelProductExistence
import Langlands.Global.SimilitudeFiniteTwistKernelProduct

/-! # The common finite trace product scale for Hermitian twists -/

noncomputable section

open MeasureTheory Metric Module NumberField Set
open Langlands.Algebra Langlands.Global Langlands.Global.FiniteAlgebraAdelicCoordinates
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped BigOperators ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]

local notation "V" => Langlands.Global.FinitePlace ℚ
local notation "K" v:max => FiniteCompletion ℚ v
local notation "A" v:max => (K v ⊗[ℚ] B)
local notation "Af" => FiniteAdeles ℚ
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

private local instance {G T : Type*} [Group G] [Group T] [TopologicalSpace G]
    (p : G →* T) : MeasurableSpace p.ker := borel _
private local instance {G T : Type*} [Group G] [Group T] [TopologicalSpace G]
    (p : G →* T) : BorelSpace p.ker := ⟨rfl⟩

section Splitting

variable (σ : AlgebraInvolution ℚ B)
  {T : Type*} [Group T] {Tᵥ : V → Type*} [∀ v, Group (Tᵥ v)]
  (p : σ.FiniteAdelicPoints →* T) (pᵥ : ∀ v : V, σ.Points (K v) →* Tᵥ v)
  (hker : ∀ (v : V) (x : p.ker), pᵥ v (σ.finiteLocalMap v x.val) = 1)
  (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
  (hc : IsClosed (p.ker : Set σ.FiniteAdelicPoints))

local notation "J" v:max => Subgroup.subgroupOf (O σ Λ v) (MonoidHom.ker (pᵥ v))
local notation "JSet" v:max => SetLike.coe (J v)
local notation "H" c:max => AlgebraInvolution.finiteKernelOrderHaar σ p pᵥ hker Λ hfg hspan hc c

set_option maxHeartbeats 850000 in
private theorem isTamagawaFiniteProduct_smul_finiteKernelOrderHaar
    (hcᵥ : ∀ v : V, IsClosed ((pᵥ v).ker : Set (σ.Points (K v))))
    (hdetect : ∀ g : σ.FiniteAdelicPoints,
      (∀ v : V, pᵥ v (σ.finiteLocalMap v g) = 1) → g ∈ p.ker)
    (s : Finset V) (ν : ∀ v : V, Measure (pᵥ v).ker) [∀ v : V, (ν v).IsHaarMeasure]
    {M : ℝ≥0} (hM : 0 < M) (hprod : HasProd (fun v : ((↑s : Set V)ᶜ : Set V) =>
      (ν v (JSet v)).toNNReal) M) :
    KottwitzGlobal.IsTamagawaFiniteProduct (fun v => σ.finiteLocalKernelContinuousMap p pᵥ hker v)
      (fun v => JSet v) ν (fun _ => 1) 1 ((M : ℝ≥0∞) • H (∏ v : s, ν v (JSet v))) := by
  have hJfin (v : V) : ν v (JSet v) ≠ ∞ :=
    ((σ.isCompact_isOpen_localKernelOrder pᵥ Λ hfg hspan v (hcᵥ v)).1.measure_lt_top (μ := ν v)).ne
  let b := ∏ v ∈ s, (ν v (JSet v)).toNNReal
  have hb : (b : ℝ≥0∞) = ∏ v : s, ν v (JSet v) := by
    change (↑(∏ v ∈ s, (ν v (JSet v)).toNNReal) : ℝ≥0∞) = _
    rw [← Finset.prod_coe_sort, ENNReal.ofNNReal_finsetProd]
    exact Finset.prod_congr rfl fun v _ => ENNReal.coe_toNNReal (hJfin v)
  have hbpos : 0 < b := by
    refine pos_iff_ne_zero.mpr fun hzero => ?_
    exact (σ.finiteKernelOrderMass_prod_ne_zero_ne_top pᵥ Λ hfg hspan hcᵥ s ν).1
      (hb.symm.trans (by simp [hzero]))
  have hfull : HasProd (fun v : V => (ν v (JSet v)).toNNReal) (b * M) :=
    (s.hasProd _).mul_compl hprod
  have hsmul : H (↑(b * M) : ℝ≥0∞) = (M : ℝ≥0∞) • H (∏ v : s, ν v (JSet v)) := by
    simp only [finiteKernelOrderHaar, ENNReal.coe_mul, hb, smul_smul, mul_comm]
  rw [← hsmul]
  exact σ.isTamagawaFiniteProduct_finiteKernelOrderHaar p pᵥ hker Λ hfg hspan hc hcᵥ hdetect
    ν (mul_pos hbpos hM) hfull

end Splitting

section Twist

variable [IsSimpleRing B] {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind}
  {a : Bˣ} {ha : σ (a : B) = a} {Λ : Subring B}
  (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "p" v:max => AlgebraInvolution.rationalNormMultiplierMap σ hσ (K v)
local notation "p'" v:max => AlgebraInvolution.rationalTwistNormMultiplierMap σ hσ (K v) a ha
local notation "pF" => AlgebraInvolution.rationalFiniteNormMultiplierMap σ hσ
local notation "pF'" => AlgebraInvolution.rationalTwistFiniteNormMultiplierMap σ hσ a ha
local notation "J" v:max => Subgroup.subgroupOf (O σ Λ v) (MonoidHom.ker (p v))
local notation "J'" v:max => Subgroup.subgroupOf (O τ Λ v) (MonoidHom.ker (p' v))

/-- Local trace Haar mass of the kernel order level. -/
def FiniteTwistTraceCylinders.localKernelOrderMass (v : V) : ℝ≥0 :=
  ((C.charts v).kernelHaar (J v)).toNNReal

/-- Local trace Haar mass of the twisted kernel order level. -/
def FiniteTwistTraceCylinders.twistLocalKernelOrderMass (v : V) : ℝ≥0 :=
  ((C.charts v).twistKernelHaar (J' v)).toNNReal

theorem exists_finiteTwistTraceCylinders_localKernelOrderMass_eq
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤) :
    ∃ C : σ.FiniteTwistTraceCylinders hσ a ha Λ,
      ∀ v ∉ C.exceptional, C.twistLocalKernelOrderMass v = C.localKernelOrderMass v := by
  obtain ⟨C, hC⟩ := σ.exists_finiteTwistTraceCylinders_orderKernelMass_eq hσ a ha Λ hfg hspan
  exact ⟨C, fun v hv => congrArg ENNReal.toNNReal (hC v hv)⟩

set_option quotPrecheck false in
local notation "hk" => fun v (x : (pF).ker) =>
  (AlgebraInvolution.mem_rationalFiniteNormMultiplierMap_ker_iff σ hσ x.val).mp x.property v
set_option quotPrecheck false in
local notation "hk'" => fun v (x : (pF').ker) =>
  (AlgebraInvolution.mem_rationalTwistFiniteNormMultiplierMap_ker_iff σ hσ a ha x.val).mp x.property v

set_option maxHeartbeats 1300000 in
/-- The product over the places outside the exceptional set is a common scale
from the finite kernel reference measures to both full local trace products. -/
theorem FiniteTwistTraceCylinders.isTamagawaFiniteProduct_smul_kernelHaar
    (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (hmatch : ∀ v ∉ C.exceptional,
      C.twistLocalKernelOrderMass v = C.localKernelOrderMass v)
    {M : ℝ≥0} (hM : 0 < M)
    (hprod : HasProd (fun v : ((↑C.exceptional : Set V)ᶜ : Set V) => C.localKernelOrderMass v) M) :
    KottwitzGlobal.IsTamagawaFiniteProduct
      (fun v => σ.finiteLocalKernelContinuousMap pF (fun v => p v) hk v)
      (fun v => (J v : Set (p v).ker)) (fun v => (C.charts v).kernelHaar)
      (fun _ => 1) 1 ((M : ℝ≥0∞) • C.kernelHaar hfg hspan) ∧
    KottwitzGlobal.IsTamagawaFiniteProduct
      (fun v => (τ).finiteLocalKernelContinuousMap pF' (fun v => p' v) hk' v)
      (fun v => (J' v : Set (p' v).ker)) (fun v => (C.charts v).twistKernelHaar)
      (fun _ => 1) 1 ((M : ℝ≥0∞) • C.twistKernelHaar hfg hspan) := by
  let : ∀ v : V, (C.charts v).kernelHaar.IsHaarMeasure :=
    fun v => (C.charts v).isHaarMeasure_kernelHaar
  let : ∀ v : V, (C.charts v).twistKernelHaar.IsHaarMeasure :=
    fun v => (C.charts v).isHaarMeasure_twistKernelHaar
  have hmass : (fun v : ((↑C.exceptional : Set V)ᶜ : Set V) => C.localKernelOrderMass v) =
      (fun v : ((↑C.exceptional : Set V)ᶜ : Set V) => C.twistLocalKernelOrderMass v) :=
    funext fun v => (hmatch v v.property).symm
  have hprod' := hmass ▸ hprod
  constructor
  · exact σ.isTamagawaFiniteProduct_smul_finiteKernelOrderHaar pF (fun v => p v) hk Λ hfg hspan
      (σ.isClosed_rationalNormMultiplierMap_ker hσ (finBasis ℚ B) Af)
      (fun v => σ.isClosed_rationalNormMultiplierMap_ker hσ (finBasis ℚ B) (K v))
      (fun g => (σ.mem_rationalFiniteNormMultiplierMap_ker_iff hσ g).mpr)
      C.exceptional (fun v => (C.charts v).kernelHaar) hM hprod
  · exact (τ).isTamagawaFiniteProduct_smul_finiteKernelOrderHaar pF' (fun v => p' v) hk' Λ hfg hspan
      (σ.isClosed_rationalTwistNormMultiplierMap_ker hσ (finBasis ℚ B) Af a ha)
      (fun v => σ.isClosed_rationalTwistNormMultiplierMap_ker hσ (finBasis ℚ B) (K v) a ha)
      (fun g => (σ.mem_rationalTwistFiniteNormMultiplierMap_ker_iff hσ a ha g).mpr)
      C.exceptional (fun v => (C.charts v).twistKernelHaar) hM hprod'

end Twist

end Langlands.Shimura.AlgebraInvolution
