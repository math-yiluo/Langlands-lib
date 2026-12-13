import Langlands.Global.SimilitudeLocalBasisKernel
import Langlands.Global.SimilitudeFullTraceBasis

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

open Langlands.Global.RationalLattice
section Finite
variable (σ : AlgebraInvolution ℚ B)
  {T : Type*} [Group T] {Tᵥ : V → Type*} [∀ v, Group (Tᵥ v)]
  (p : σ.FiniteAdelicPoints →* T) (pᵥ : ∀ v : V, σ.Points (K v) →* Tᵥ v)
  (hker : ∀ (v : V) (x : p.ker), pᵥ v (σ.finiteLocalMap v x.val) = 1)
  (Λ : Subring B) (hfg : Λ.toAddSubgroup.FG) (hspan : Submodule.span ℚ (Λ : Set B) = ⊤)
  (hc : IsClosed (p.ker : Set σ.FiniteAdelicPoints))

local notation "J" v:max => Subgroup.subgroupOf (O σ Λ v) (MonoidHom.ker (pᵥ v))
local notation "JSet" v:max => SetLike.coe (J v)
local notation "H" c:max => AlgebraInvolution.finiteKernelOrderHaar σ p pᵥ hker Λ hfg hspan hc c

variable [IsSimpleRing B]

/-- Finite adelic Haar whose cylinder masses are products of local kernel
volumes in a single rational Lie basis, with no convergence factors. -/
def IsSpecialUnitaryBasisFiniteProduct {n : ℕ} (β : Basis (Fin n) ℚ σ.rationalSpecialUnitaryLie)
    (ν : Measure p.ker) : Prop :=
  ν.IsHaarMeasure ∧ ∃ η : ∀ v : V, Measure (pᵥ v).ker,
    (∀ v, σ.IsLocalSpecialUnitaryBasisHaar v (pᵥ v) β (η v)) ∧
    KottwitzGlobal.IsTamagawaFiniteProduct (fun v => σ.finiteLocalKernelContinuousMap p pᵥ hker v)
      (fun v => JSet v) η (fun _ => 1) 1 ν

omit [IsSimpleRing B] in
private theorem isHaarMeasure_smul_orderProduct
    (hcᵥ : ∀ v : V, IsClosed ((pᵥ v).ker : Set (σ.Points (K v))))
    (s : Finset V) (ν : ∀ v : V, Measure (pᵥ v).ker) [∀ v : V, (ν v).IsHaarMeasure]
    {M : ℝ≥0} (hM : 0 < M) :
    (M • H (∏ v : s, ν v (JSet v))).IsHaarMeasure := by
  obtain ⟨hpos, hfin⟩ := σ.finiteKernelOrderMass_prod_ne_zero_ne_top pᵥ Λ hfg hspan hcᵥ s ν
  let : (H (∏ v : s, ν v (JSet v))).IsHaarMeasure :=
    σ.isHaarMeasure_finiteKernelOrderHaar p pᵥ hker Λ hfg hspan hc _ hpos hfin
  exact Measure.IsHaarMeasure.nnreal_smul _ hM.ne'

end Finite

variable [IsSimpleRing B] {σ : AlgebraInvolution ℚ B} {hσ : σ.IsSecondKind}
  {a : Bˣ} {ha : σ (a : B) = a} {Λ : Subring B}
  (C : σ.FiniteTwistTraceCylinders hσ a ha Λ)

local notation "τ" => AlgebraInvolution.hermitianTwist σ a ha
local notation "p" v:max => AlgebraInvolution.rationalNormMultiplierMap σ hσ (K v)
local notation "p'" v:max => AlgebraInvolution.rationalTwistNormMultiplierMap σ hσ (K v) a ha
local notation "pF" => AlgebraInvolution.rationalFiniteNormMultiplierMap σ hσ
local notation "pF'" => AlgebraInvolution.rationalTwistFiniteNormMultiplierMap σ hσ a ha

set_option quotPrecheck false in
local notation "hk" => fun v (x : (pF).ker) =>
  (AlgebraInvolution.mem_rationalFiniteNormMultiplierMap_ker_iff σ hσ x.val).mp x.property v
set_option quotPrecheck false in
local notation "hk'" => fun v (x : (pF').ker) =>
  (AlgebraInvolution.mem_rationalTwistFiniteNormMultiplierMap_ker_iff σ hσ a ha x.val).mp x.property v

variable (hΛ : σ.IsStableOrder Λ)

set_option maxHeartbeats 2300000 in
/-- For matched cylinders both full special unitary measures are products
with local basis normalization, in any two rational Lie bases. -/
theorem FiniteTwistTraceCylinders.exists_basisFiniteProduct
    {n n' : ℕ} (β : Basis (Fin n) ℚ σ.rationalSpecialUnitaryLie)
    (β' : Basis (Fin n') ℚ (τ).rationalSpecialUnitaryLie)
    (hmatch : ∀ v ∉ C.exceptional, C.twistLocalKernelOrderMass v = C.localKernelOrderMass v) :
    ∃ (ν : Measure (pF).ker) (ν' : Measure (pF').ker),
      σ.IsSpecialUnitaryBasisFiniteProduct pF (fun v => p v) hk Λ β ν ∧
      (τ).IsSpecialUnitaryBasisFiniteProduct pF' (fun v => p' v) hk' Λ β' ν' ∧
      specialUnitaryBasisProduct (finBasis ℚ B) (hσ := hσ) β ν =
        C.fullSpecialUnitaryTraceHaar (finBasis ℚ B) hΛ ∧
      twistSpecialUnitaryBasisProduct (finBasis ℚ B) (hσ := hσ) (a := a) (ha := ha) β' ν' =
        C.fullTwistSpecialUnitaryTraceHaar (finBasis ℚ B) hΛ := by
  have hd := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero β).mp
    σ.rationalSpecialUnitaryLieTraceForm_nondegenerate
  have hd' := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero β').mp
    (τ).rationalSpecialUnitaryLieTraceForm_nondegenerate
  have hM := (C.kernelProductScale_spec hΛ.fg hΛ.span).1
  obtain ⟨h, h'⟩ := C.isTamagawaFiniteProduct_kernelProductScale hΛ.fg hΛ.span hmatch
  refine ⟨_, _, ?_, ?_, C.specialUnitaryBasisProduct_eq_fullTrace (finBasis ℚ B) hΛ β,
    C.twistSpecialUnitaryBasisProduct_eq_fullTrace (finBasis ℚ B) hΛ β'⟩
  · let : ∀ v : V, (C.charts v).kernelHaar.IsHaarMeasure :=
      fun v => (C.charts v).isHaarMeasure_kernelHaar
    let : (C.kernelProductScale • C.kernelHaar hΛ.fg hΛ.span).IsHaarMeasure :=
      σ.isHaarMeasure_smul_orderProduct pF (fun v => p v) hk Λ hΛ.fg hΛ.span
        (σ.isClosed_rationalNormMultiplierMap_ker hσ (finBasis ℚ B) Af)
        (fun v => σ.isClosed_rationalNormMultiplierMap_ker hσ (finBasis ℚ B) (K v))
        C.exceptional (fun v => (C.charts v).kernelHaar) hM
    refine ⟨Measure.IsHaarMeasure.nnreal_smul _ (realRationalGramFactor_pos hd).ne',
      _, ?_, h.smul_inv_rationalGramFactor hd⟩
    exact fun v => σ.isLocalSpecialUnitaryBasisHaar_smul v (p v) _ _ β _ (C.charts v).box
  · let : ∀ v : V, (C.charts v).twistKernelHaar.IsHaarMeasure :=
      fun v => (C.charts v).isHaarMeasure_twistKernelHaar
    let : (C.kernelProductScale • C.twistKernelHaar hΛ.fg hΛ.span).IsHaarMeasure :=
      (τ).isHaarMeasure_smul_orderProduct pF' (fun v => p' v) hk' Λ hΛ.fg hΛ.span
        (σ.isClosed_rationalTwistNormMultiplierMap_ker hσ (finBasis ℚ B) Af a ha)
        (fun v => σ.isClosed_rationalTwistNormMultiplierMap_ker hσ (finBasis ℚ B) (K v) a ha)
        C.exceptional (fun v => (C.charts v).twistKernelHaar) hM
    refine ⟨Measure.IsHaarMeasure.nnreal_smul _ (realRationalGramFactor_pos hd').ne',
      _, ?_, h'.smul_inv_rationalGramFactor hd'⟩
    exact fun v => (τ).isLocalSpecialUnitaryBasisHaar_smul v (p' v) _ _ β' _ (C.charts v).twistBox

end Langlands.Shimura.AlgebraInvolution
