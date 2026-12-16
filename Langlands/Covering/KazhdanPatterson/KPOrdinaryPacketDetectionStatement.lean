import Langlands.Covering.KazhdanPatterson.KPDiscreteWordDetectionStatement
import Langlands.Covering.KazhdanPatterson.KPOrdinaryPacketSupportStatement
import Langlands.Covering.KazhdanPatterson.KPLinearResidualLocal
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

/-- Detect an actual ordinary summand by integral product tests. Factoring
its compression weight suffices for the signed square comparison. -/
def KPOrdinaryPacketDetectionStatement : Prop :=
  KPRankTwoLocalResidualStatement →
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (V : Finset (FinitePlace K)),
  let W := {v // v ∉ V}
  let π := canonicalAction K 1
  ∀ A : Set (Submodule ℂ (CanonicalL2 K 1)), (∀ P ∈ A, IsIrreducibleSubrepresentation π P) →
    A.Pairwise (fun P Q => P ⟂ Q) → (sSup A).topologicalClosure = discretePart π →
  ∀ (_w₀ : W) (C I : Type) (i₀ : I) (i : I → C) (z : C → W → Pair) (y : W → Pair),
    (∀ w, Hermitian (y w)) →
  ∀ (H Z : ↥V → Type) [∀ v, Group (H v)] [∀ v, Group (Z v)] [∀ v, Finite (Z v)]
    [∀ v, TopologicalSpace (H v)] [∀ v, IsTopologicalGroup (H v)] [∀ v, T2Space (H v)]
    [∀ v, LocallyCompactSpace (H v)] [∀ v, TotallyDisconnectedSpace (H v)]
    [∀ v, MeasurableSpace (H v)] [∀ v, BorelSpace (H v)]
    (m : ∀ v, Measure (H v)) [∀ v, (m v).IsHaarMeasure]
    (j : ∀ v, Z v →* H v) (ε : ∀ v, Z v →* ℂˣ)
    (U : I → ↥V → Type) [∀ k v, AddCommGroup (U k v)] [∀ k v, Module ℂ (U k v)]
    (ρ : ∀ k v, Representation ℂ (H v) (U k v)) (hρ : ∀ k v, IsAdmissible (ρ k v)),
    (∀ v, (ρ i₀ v).IsIrreducible) → (∀ k v a x, ρ k v (j v a) x = (ε v a : ℂ) • x) →
  let F := {f : ∀ v, SchwartzBruhat (H v) // ∀ v a x, f v (j v a * x) = (ε v a : ℂ)⁻¹ * f v x}
  let p := fun (f : F) (k : I) => ∏ v, Character.distribution (m v) (ρ k v) (hρ k v) (f.val v)
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type) [TopologicalSpace M] (J : ModelWithCorners ℝ E M)
    (G : Type) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
    [ChartedSpace M G] [LieGroup J ∞ G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure],
  let Test := ManifoldTestFunction J G
  ∀ (d : I → ℝ) (P : I → Test → ℂ), (∀ k, KPManifoldTraceFactor J ν (P k)) →
  ∀ B : ℝ → F → Test → (CanonicalL2 K 1 →L[ℂ] CanonicalL2 K 1),
    (∀ r f t, let L := B r f t
      OutsideFixed (K := K) V L ∧ IsTraceClass (ordinaryDiscrete (K := K) L) ∧
      ∃ (a : C → ℂ) (T : List (W × ℕ × ℤ) → ℂ),
        KPDiscreteWordSum z a T ∧ KPDiscreteWordFibre z a y i ∧
        (∀ k, a (i k) = if d k = r then p f k * P k t else 0) ∧
        LineTrace (fun l => T l - operatorTrace
          (ordinaryDiscrete (K := K) (ordinaryWordOperator (K := K) V l * L)))) →
  ∃ R ∈ A, OutsideEigen (K := K) R y ∧
    (∃ D : IsobaricData K, KPHasIsobaricParameters (V := V) D (fun w => Eigenvalues.ofTuple (y w))) ∧
    KPCommonLinearSpectrum K Unit ∧
    (∃ f t, 0 < (kpDiscreteTraceWeight A (B (d i₀) f t) R).re) ∧
    ∀ (e : ℝ) (u : ℂ) (q : F → ℂ) (Q : Test → ℂ), ‖u‖ = 1 → KPManifoldTraceFactor J ν Q →
      (∀ r f t, kpDiscreteTraceWeight A (B r f t) R = if e = r then u * q f * Q t else 0) →
      KPDiscreteSquareComparison W I Unit F (fun f => Sum.elim (p f) (fun _ => q f))

end Langlands.KazhdanPatterson
