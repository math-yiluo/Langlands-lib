import Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationStatement
import Langlands.Covering.KazhdanPatterson.KPArchCharacterDensityStatement
import Langlands.Covering.KazhdanPatterson.KPArchMatchedCharacterStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketDetectionStatement

/-! # Detection of an ordinary summand from comparisons on the regular locus -/
noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation CompletionPadic
open Langlands.Unramified Langlands.Correspondence
open RankTwoMoments Langlands.BaseChange
open OperatorDeterminantSlice

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

open Langlands.HarmonicAnalysis Langlands.Archimedean
open scoped _root_.InnerProductSpace Manifold ContDiff Classical

open Langlands.Global.ArchimedeanGL KPArchRadial JacquetLanglands KTheory NumberField
attribute [local instance] trivialCoefficientAction
set_option backward.isDefEq.respectTransparency false

/-- A regular word comparison detects a contributing ordinary summand if the
isolated covering sums have densities. Its regular trace factorization then
suffices for comparison on all squares. -/
def KPArchRegularPacketStatement : Prop :=
  KPRankTwoLocalResidualStatement →
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let p := kpPureArchimedeanProjection C.datum
  let j := kpPureArchimedeanInl C.datum
  let U := (infiniteAdelicGLRealReductive K 2).maximalCompact.comap p
  letI : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ] [T2Space Γ] [LocallyCompactSpace Γ]
    [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ]
    (ν : Measure Γ) [ν.IsHaarMeasure],
  let T := ManifoldTestFunction 𝓘(ℝ, E) Γ
  let B := fun s : T => kpArchTestSquare ν j C.ε.val s
  let anti := fun b : T => ∀ a x, b.val (j a * x) = (C.ε.val a : ℂ)⁻¹ * b.val x
  let matchPair := fun (b : T) (g : SmoothCompactKernel K 2) => anti b ∧
    (∀ x ∈ tsupport b.val, ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 (p x) v)) ∧
    g.val.val = kpArchRegularPullback C b.val
  ∀ (V : Finset (Global.FinitePlace K)),
  let W := {v // v ∉ V}
  let H := CanonicalL2 K 1
  let π₀ := canonicalAction K 1
  ∀ A : Set (Submodule ℂ H), (∀ P ∈ A, IsIrreducibleSubrepresentation π₀ P) →
    A.Pairwise (fun P Q => P ⟂ Q) → (sSup A).topologicalClosure = discretePart π₀ →
  ∀ (_w₀ : W) (D I F : Type) (i₀ : I) (i : I → D) (z : D → W → Pair) (y : W → Pair),
    (∀ w, Hermitian (y w)) →
  ∀ (d : I → ℝ) (a : F → I → ℂ) (P : I → T → ℂ),
    (∀ k, KPManifoldTraceFactor 𝓘(ℝ, E) ν (fun t => P k (B t))) →
    (∃ (f : F) (c : I → ℕ), c i₀ ≠ 0 ∧ ∀ k, a f k = (c k : ℂ)) →
  let weight := fun (r : ℝ) f b k => if d k = r then a f k * P k b else 0
  (∀ r f, ∃ Θ : Γ → ℂ, LocallyIntegrable Θ ν ∧
    ∀ b : T, anti b → HasSum (weight r f b) (∫ x, b.val x * Θ x ∂ν)) →
  ∀ L : ℝ → F → SmoothCompactKernel K 2 → (H →L[ℂ] H),
    (∀ r f b g, matchPair b g →
      OutsideFixed (K := K) V (L r f g) ∧ IsTraceClass (ordinaryDiscrete (K := K) (L r f g)) ∧
      ∃ (w : D → ℂ) (S : List (W × ℕ × ℤ) → ℂ),
        KPDiscreteWordSum z w S ∧ KPDiscreteWordFibre z w y i ∧ (∀ k, w (i k) = weight r f b k) ∧
        LineTrace (fun l => S l - operatorTrace (ordinaryDiscrete (K := K)
          (ordinaryWordOperator (K := K) V l * L r f g)))) →
  ∃ R ∈ A, OutsideEigen (K := K) R y ∧
    (∃ D' : IsobaricData K, KPHasIsobaricParameters (V := V) D' (fun w => Eigenvalues.ofTuple (y w))) ∧
    KPCommonLinearSpectrum K Unit ∧
    (∃ f b g, matchPair b g ∧ 0 < (kpDiscreteTraceWeight A (L (d i₀) f g) R).re) ∧
    ∀ (e : ℝ) (u : ℂ) (q : F → ℂ) (π : IrreducibleUnitaryHilbertRepresentation.{0,0} Γ U),
    let Q := fun b => operatorTrace (π.integratedAction 𝓘(ℝ, E) ν b)
    ‖u‖ = 1 → KPManifoldTraceFactor 𝓘(ℝ, E) ν (fun t => Q (B t)) →
    (∀ r f b g, matchPair b g → kpDiscreteTraceWeight A (L r f g) R =
      if e = r then u * q f * Q b else 0) →
    KPDiscreteSquareComparison W I Unit F (fun f => Sum.elim (a f) (fun _ => q f))

end Langlands.KazhdanPatterson
