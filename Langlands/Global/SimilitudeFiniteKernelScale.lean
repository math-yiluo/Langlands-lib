import Langlands.Global.SimilitudeCofiniteEuler
import Langlands.Global.SimilitudeFiniteTwistTamagawaProduct

noncomputable section

open MeasureTheory Metric Module NumberField Set
open Langlands.Algebra Langlands.Global Langlands.Global.FiniteAlgebraAdelicCoordinates
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped BigOperators ENNReal NNReal TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
open Filter
open scoped Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.AlgebraInvolution

private theorem hasProd_pos_of_cofinite {ι : Type*} (f g : ι → ℝ≥0)
    (hf : ∀ i, 0 < f i) (h : ∀ᶠ i in cofinite, f i = g i)
    (hg : ∀ U : Set ι, ∃ M : ℝ≥0, 0 < M ∧ HasProd (fun i : U => g i) M)
    (U : Set ι) : ∃ M : ℝ≥0, 0 < M ∧ HasProd (fun i : U => f i) M := by
  classical
  have hU : ∀ᶠ i : U in cofinite, f i = g i := Subtype.val_injective.tendsto_cofinite.eventually h
  let s := (eventually_cofinite.mp hU).toFinset
  let W := ((↑s : Set U)ᶜ : Set U)
  let j : W → ι := fun i => i.val.val
  let e := Equiv.ofInjective j (Subtype.val_injective.comp Subtype.val_injective)
  obtain ⟨M, hM, hp⟩ := hg (Set.range j)
  have he : (fun i : W => f i.val) = (fun i : Set.range j => g i) ∘ e := by
    funext i
    by_contra hi
    exact i.property ((eventually_cofinite.mp hU).mem_toFinset.mpr hi)
  refine ⟨(∏ i ∈ s, f i) * M, mul_pos (Finset.prod_pos fun i _ => hf i) hM,
    (s.hasProd (fun i : U => f i)).mul_compl ?_⟩
  change HasProd (fun i : W => f i.val) M
  rw [he]
  exact e.hasProd_iff.mpr hp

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

variable [IsSimpleRing B] {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind}
  {a : Bˣ} {ha : σ (a : B) = a} {Λ : Subring B}
  (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "p" v:max => AlgebraInvolution.rationalNormMultiplierMap σ hσ (K v)
local notation "p'" v:max => AlgebraInvolution.rationalTwistNormMultiplierMap σ hσ (K v) a ha
local notation "pF" => AlgebraInvolution.rationalFiniteNormMultiplierMap σ hσ
local notation "pF'" => AlgebraInvolution.rationalTwistFiniteNormMultiplierMap σ hσ a ha
local notation "J" v:max => Subgroup.subgroupOf (O σ Λ v) (MonoidHom.ker (p v))

variable (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)

include hfg hspan in
theorem FiniteTwistTraceCylinders.localKernelOrderMass_pos (v : V) :
    0 < C.localKernelOrderMass v := by
  let : (C.charts v).kernelHaar.IsHaarMeasure := (C.charts v).isHaarMeasure_kernelHaar
  obtain ⟨hc, ho⟩ := σ.isCompact_isOpen_localKernelOrder (fun v => p v) Λ hfg hspan v
    (σ.isClosed_rationalNormMultiplierMap_ker hσ (finBasis ℚ B) (K v))
  exact ENNReal.toNNReal_pos (ho.measure_pos (C.charts v).kernelHaar
    ⟨1, (J v).one_mem⟩).ne' hc.measure_lt_top.ne

set_option maxHeartbeats 1000000 in
include hfg hspan in
theorem FiniteTwistTraceCylinders.hasProd_pos_localKernelOrderMass (U : Set V) :
    ∃ M : ℝ≥0, 0 < M ∧ HasProd (fun v : U => C.localKernelOrderMass v) M := by
  let d := CentralSimple.reducedDegree (RationalCenter B) B
  have hd : 0 < d := CentralSimple.reducedDegree_pos _ _
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hdim : finrank (RationalCenter B) B = (n+1) * (n+1) := by
    rw [show n + 1 = d from hn.symm]
    exact CentralSimple.finrank_eq_reducedDegree_mul_self _ _
  refine hasProd_pos_of_cofinite _ _ (C.localKernelOrderMass_pos hfg hspan) ?_
    (σ.hasProd_pos_kernelEulerVolume (n+1)) U
  filter_upwards [eventually_measure_localKernelOrderLevel_one (σ := σ) (hσ := hσ)
    (a := a) (ha := ha) Λ hfg hspan hdim,
    σ.eventually_normalizedResidueOrder_eq_kernelEulerVolume hσ Λ n] with v hv he
  obtain ⟨D, hD⟩ := hv
  exact (congrArg ENNReal.toNNReal (hD (C.charts v))).trans
    ((ENNReal.toNNReal_coe _).trans (he D))

/-- The factor restoring the local kernel masses outside the exceptional set. -/
def FiniteTwistTraceCylinders.kernelProductScale : ℝ≥0 :=
  ∏' v : ((↑C.exceptional : Set V)ᶜ : Set V), C.localKernelOrderMass v

include hfg hspan in
theorem FiniteTwistTraceCylinders.kernelProductScale_spec :
    0 < C.kernelProductScale ∧ HasProd (fun v : ((↑C.exceptional : Set V)ᶜ : Set V) =>
      C.localKernelOrderMass v) C.kernelProductScale := by
  obtain ⟨M, hM, hp⟩ := C.hasProd_pos_localKernelOrderMass hfg hspan (↑C.exceptional : Set V)ᶜ
  unfold kernelProductScale
  rw [hp.tprod_eq]
  exact ⟨hM, hp⟩

local notation "J'" v:max => Subgroup.subgroupOf (O τ Λ v) (MonoidHom.ker (p' v))

set_option quotPrecheck false in
local notation "hk" => fun v (x : (pF).ker) =>
  (AlgebraInvolution.mem_rationalFiniteNormMultiplierMap_ker_iff σ hσ x.val).mp x.property v
set_option quotPrecheck false in
local notation "hk'" => fun v (x : (pF').ker) =>
  (AlgebraInvolution.mem_rationalTwistFiniteNormMultiplierMap_ker_iff σ hσ a ha x.val).mp x.property v

set_option maxHeartbeats 1300000 in
/-- The same positive scale restores the full finite trace products on both kernels. -/
theorem FiniteTwistTraceCylinders.isTamagawaFiniteProduct_kernelProductScale
    (hmatch : ∀ v ∉ C.exceptional,
      C.twistLocalKernelOrderMass v = C.localKernelOrderMass v) :
    KottwitzGlobal.IsTamagawaFiniteProduct
      (fun v => σ.finiteLocalKernelContinuousMap pF (fun v => p v) hk v)
      (fun v => (J v : Set (p v).ker)) (fun v => (C.charts v).kernelHaar)
      (fun _ => 1) 1 ((C.kernelProductScale : ℝ≥0∞) • C.kernelHaar hfg hspan) ∧
    KottwitzGlobal.IsTamagawaFiniteProduct
      (fun v => (τ).finiteLocalKernelContinuousMap pF' (fun v => p' v) hk' v)
      (fun v => (J' v : Set (p' v).ker)) (fun v => (C.charts v).twistKernelHaar)
      (fun _ => 1) 1 ((C.kernelProductScale : ℝ≥0∞) • C.twistKernelHaar hfg hspan) := by
  obtain ⟨hpos, hp⟩ := C.kernelProductScale_spec hfg hspan
  exact C.isTamagawaFiniteProduct_smul_kernelHaar hfg hspan hmatch hpos hp

end Langlands.Shimura.AlgebraInvolution
