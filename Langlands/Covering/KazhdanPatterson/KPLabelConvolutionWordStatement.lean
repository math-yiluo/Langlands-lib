import Langlands.Covering.KazhdanPatterson.KPJointCoverTame
import Langlands.Covering.KazhdanPatterson.KPLabelRestrictedActionStatement

/-! # Outside Hecke words in a covering convolution -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 320000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open Langlands.Archimedean Langlands.UnitaryOccurrence KPArchRadial KPTraceCoverData
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical Manifold ContDiff
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Insertion on the adelic cover changes only the specified local factors and
commutes with taking the integrated operator in the prescribed word order. -/
def KPLabelConvolutionWordStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let Y := kpFiniteAdelicCover C.datum
  let Z := C.datum.cocycle.Extension
  ∀ (V : Finset (FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n),
  let τ := fun v : FinitePlace K => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
  ∀ u : ∀ v : V, (τ v.val).Extension → ℂ,
    (∀ v a x, u v (inl (τ v.val) a * x) =
      ((kpFinitePlaceCoefficientCharacter hζ v.val C.ε.val C.ε.property).val a : ℂ)⁻¹ * u v x) →
  let t := kpJointFiniteCover C V u
  ∀ (b : Γ → ℂ) (k : Z → ℂ), Continuous k → HasCompactSupport k →
    (∀ a x, k (inl C.datum.cocycle a * x) = (C.ε.val a : ℂ)⁻¹ * k x) →
    (∀ (g : Γ) (y : Y), k (g.val * y.val) = b g * finiteCoverTensor C.datum C.ε.val⁻¹ t y) →
  let W := {v // v ∉ V}
  let G := fun w : W => (τ w.val).Extension
  let S := fun w : W => C.tameSplit w.val (hv w)
  letI : ∀ w, TopologicalSpace (G w) := fun w => (S w).topology
  haveI : ∀ w, IsTopologicalGroup (G w) := fun w => (S w).isTopologicalGroup
  haveI : ∀ w, SecondCountableTopology (G w) := fun w => localSplit_secondCountableTopology _ (S w)
  ∀ [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)] (m : ∀ w, Measure (G w))
    [∀ w, (m w).IsHaarMeasure] (U : ∀ w, OpenSubgroup (G w))
    (hU : ∀ w, IsCompact (U w : Set (G w)))
    (F : ∀ w, Fin 3 → Hecke.HeckeAlgebra.Corner (m w) (U w) (hU w)),
  let j := fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
  let i := fun w : W => ⇑(C.traceLocalEquiv w.val)
  let L := W × Fin 3 × Bool
  ∀ l : List L,
  let k' := kpTraceInsertWord (X := fun s : L => G s.1) (fun s => m s.1) (fun s => ⇑(j s.1))
    (fun s => ⇑(kpTraceWordTest (m := 1) m U hU F s)) l k
  let t' := kpJointWordCover C (G := G) m U hU F i l t
  Continuous k' ∧ HasCompactSupport k' ∧
    (∀ a x, k' (inl C.datum.cocycle a * x) = (C.ε.val a : ℂ)⁻¹ * k' x) ∧
    (∀ (g : Γ) (y : Y), k' (g.val * y.val) = b g * finiteCoverTensor C.datum C.ε.val⁻¹ t' y) ∧
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν],
    let hc := fun w : W => C.continuous_twisted_orbit w.val (S w) ν hν hfin
    let I := kpTraceCoverIntegral C.datum C.levels C.proj C.rationalLift hν
    ∀ x, kpDiscreteWordOperator (m := 1) (G := G) hν m j hc U hU F l (I k x) = I k' x

end Langlands.KazhdanPatterson
