import Langlands.Covering.KazhdanPatterson.KPJointLinearOperator
import Langlands.Covering.KazhdanPatterson.KPJointProductOperator
import Langlands.Covering.KazhdanPatterson.KPLinearAmbientProjection

/-! # The two factors of the ordinary action -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 650000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula
variable {K : Type} [Field K] [NumberField K]
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of K)
local notation "hGL" => isConnectedReductive_generalLinear K (Fin 2)
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option quotPrecheck false
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
open scoped NNReal
open KTheory
attribute [local instance] trivialCoefficientAction
local notation "N" => AdelicGL.determinantNormOne K (1 + 1)
local notation "A" => AdelicGL K 2
local notation "e" => adelicHomeomorph K 2
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero 1))
local notation "R" => kpTraceLinearAction K 1
local notation "π" => canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

variable [T2Space (AdelicGL K 2)] [SecondCountableTopology (AdelicGL.determinantNormOne K (1 + 1))] [LocallyCompactSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (1 + 1))] [BorelSpace (AdelicGL.determinantNormOne K (1 + 1))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (δ₀ : Measure (AdelicGL.determinantNormOne K (1 + 1))) [δ₀.IsHaarMeasure]
    {a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    (hk : Continuous (kpJointFullLinearTest a f)) (hK : HasCompactSupport (kpJointFullLinearTest a f))

private local instance : T2Space N := Topology.IsEmbedding.subtypeVal.t2Space
private local instance : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology

open KPArchRadial ArchimedeanGL ArchimedeanUnitary
local notation "I" => InfiniteAdelicGL K 2
local notation "B" => FiniteAdelicGL K 2
local notation "q" => linearAssembly K 2
local notation "σ" => canonicalL2BoundedRightAction hGL
private local instance : MeasurableSpace A := borel _
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : SecondCountableTopology A := (e).symm.toHomeomorph.secondCountableTopology
private local instance : SecondCountableTopology I := infiniteGL_secondCountableTopology K 2
private local instance : SecondCountableTopology B := (finiteHomeomorph K 2).symm.toHomeomorph.secondCountableTopology

variable [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    [MeasurableSpace (FiniteAdelicGL K 2)] [BorelSpace (FiniteAdelicGL K 2)]
    (β : Measure (InfiniteAdelicGL K 2)) [β.IsHaarMeasure]
    (ν : Measure (FiniteAdelicGL K 2)) [ν.IsHaarMeasure]

/-- Archimedean integration for general integrable joint sources. -/
def kpJointLinearArch (g : I → ℂ) (hg : Integrable g β) : H →L[ℂ] H :=
  integratedIsometricAction β ((σ).comp ((e).symm.toMonoidHom.comp (AdelicGL.ofInfinite K 2)))
    (fun _ => norm_canonicalL2RightAction hGL _)
    (fun x => ((continuous_canonicalL2RightAction_orbit hGL x).comp
      ((e).symm.continuous.comp (AdelicGL.ofInfinite K 2).continuous)).aestronglyMeasurable) g hg

omit [T2Space (AdelicGL K 2)] [SecondCountableTopology (AdelicGL.determinantNormOne K (1 + 1))]
    [LocallyCompactSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [BorelSpace (AdelicGL.determinantNormOne K (1 + 1))]
    [MeasurableSpace (FiniteAdelicGL K 2)] [BorelSpace (FiniteAdelicGL K 2)] in
theorem kpJointLinearArch.kernel (ψ : SmoothCompactKernel K 2) (hψ : Integrable ψ.val.val β) :
    kpJointLinearArch β ψ.val.val hψ =
      integratedKernel β (kpAmbientArchAction K 1) (kpAmbientArchAction_unitary K 1) ψ := by
  rfl

/-- Finite adelic integration on the canonical automorphic space. -/
def kpJointLinearFinite (g : B → ℂ) (hg : Integrable g ν) : H →L[ℂ] H :=
  integratedIsometricAction ν ((σ).comp ((e).symm.toMonoidHom.comp (AdelicGL.ofFinite K 2)))
    (fun _ => norm_canonicalL2RightAction hGL _)
    (fun x => ((continuous_canonicalL2RightAction_orbit hGL x).comp
      ((e).symm.continuous.comp (AdelicGL.ofFinite K 2).continuous)).aestronglyMeasurable) g hg

/-- Conversion from the product of the linear actions to the split normalization. -/
def kpJointLinearScale : ℂ := (q).splitScale d α 1 δ₀ β ν Measure.haar

theorem kpJointLinearScale_ne_zero : kpJointLinearScale α δ₀ β ν ≠ 0 :=
  (q).splitScale_ne_zero d α 1 δ₀ β ν Measure.haar one_ne_zero

private theorem integral_action_ext {G E : Type*} [Group G] [MeasurableSpace G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {vol : Measure G} {ρ τ : G →* E →L[ℂ] E} {g : G → ℂ} {hg : Integrable g vol}
    {hn : ∀ y x, ‖ρ y x‖ = ‖x‖} {hn' : ∀ y x, ‖τ y x‖ = ‖x‖}
    {hm : ∀ x, AEStronglyMeasurable (fun y => ρ y x) vol}
    {hm' : ∀ x, AEStronglyMeasurable (fun y => τ y x) vol}
    (he : ∀ y x, ρ y x = τ y x) :
    integratedIsometricAction vol ρ hn hm g hg = integratedIsometricAction vol τ hn' hm' g hg := by
  have h : ρ = τ := MonoidHom.ext fun y => ContinuousLinearMap.ext (he y)
  subst τ
  rfl

set_option maxHeartbeats 12500000 in
theorem kpJointLinearOperator.product (ha : Integrable (a ∘ jointCoordinates K) β)
    (hb : Integrable (finiteLinearTensor f) ν) :
    kpJointLinearOperator α δ₀ hk hK = kpJointLinearScale α δ₀ β ν •
      (kpJointLinearFinite ν (finiteLinearTensor f) hb * kpJointLinearArch β (a ∘ jointCoordinates K) ha) := by
  refine Eq.trans ((kpJointFullLinearTest.factors a f).split_operator d α 1 δ₀ β ν Measure.haar R
    kpTraceLinearAction.norm kpTraceLinearAction.continuous hk hK ha hb) ?_
  refine congrArg (kpJointLinearScale α δ₀ β ν • ·) ?_
  refine congrArg₂ (· * ·) ?_ ?_
  · unfold kpJointLinearFinite
    exact integral_action_ext fun y x => kpTraceLinearAction.split ((q).finite y) x
  · unfold kpJointLinearArch
    exact integral_action_ext fun y x => kpTraceLinearAction.split ((q).arch y) x

end Langlands.KazhdanPatterson
