import Langlands.Covering.KazhdanPatterson.KPFiniteTestProduct
import Langlands.Covering.KazhdanPatterson.KPDiscreteHeckeTrace

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 2400000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Analysis Langlands.TraceFormula
open Langlands.HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν
open Langlands.Analysis.OperatorIdeals RestrictedTensor

variable {X : Submodule ℂ (Lp ℂ 2 ν)}

/-- The bounded right translations restricted to an invariant subspace. -/
def kpSummandAction (hX : ∀ a, ∀ x ∈ X, kpL2RightAction ν hν a x ∈ X) : D.cocycle.Extension →* (X →L[ℂ] X) where
  toFun a := ((kpL2RightTranslate ν hν a).toContinuousLinearMap.comp X.subtypeL).codRestrict X
    (fun x => hX a x x.property)
  map_one' := ContinuousLinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_one π) x.val)
  map_mul' a b := ContinuousLinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun (map_mul π a b) x.val)

variable (hX : ∀ a, ∀ x ∈ X, kpL2RightAction ν hν a x ∈ X)
local notation "σX" => kpSummandAction hν hX

section Local

variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {j : G →* D.cocycle.Extension}

theorem IsKPL2RightTranslationIsotypic.occurrencesSeparate [CompleteSpace X]
    (hi : IsKPL2RightTranslationIsotypic ν hν ρ j X) : OccurrencesSeparate σX j ρ := by
  intro B B' h
  let L := (B - B') ∘L X.orthogonalProjectionOnto
  have hker : X ≤ LinearMap.ker L.toLinearMap := by
    refine hi.2.trans (Submodule.topologicalClosure_minimal _ ?_ L.isClosed_ker)
    refine iSup_le fun T => iSup_le fun hT => ?_
    rintro _ ⟨w, rfl⟩
    let J := T.codRestrict X hT.1
    have hj : IsOccurrence σX j ρ J := fun g x => Subtype.ext (hT.2 g x)
    change B (X.orthogonalProjectionOnto (T w)) - B' (X.orthogonalProjectionOnto (T w)) = 0
    change B (X.orthogonalProjectionOnto (J w).val) - B' (X.orthogonalProjectionOnto (J w).val) = 0
    simp [h J hj]
  ext1 x
  have hx : B (X.orthogonalProjectionOnto x.val) - B' (X.orthogonalProjectionOnto x.val) = 0 :=
    hker x.property
  simpa using sub_eq_zero.mp hx

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G] (μ : Measure G) [μ.IsHaarMeasure] (ι : G →* D.cocycle.Extension)
  (hc : ∀ x, Continuous fun g => kpL2RightAction ν hν (ι g) x)

omit [IsTopologicalGroup G] in
theorem kpLocalHeckeOperator_onto [CompleteSpace X] (f : SchwartzBruhat G) (x : H) :
    X.orthogonalProjectionOnto (kpLocalHeckeOperator hν μ ι hc f x) =
      heckeOperator μ σX ι (fun a y => (kpL2RightTranslate ν hν a).norm_map y.val)
        (fun y => (hc y.val).subtype_mk _) f (X.orthogonalProjectionOnto x) := by
  apply Subtype.ext
  change X.starProjection (kpLocalHeckeOperator hν μ ι hc f x) = X.subtypeL _
  rw [kpLocalHeckeOperator_projection hν μ ι hc f X hX]
  change _ = X.subtypeL (∫ g, f g • σX (ι g) (X.orthogonalProjectionOnto x) ∂μ)
  have hi := IsotypicTrace.testFunction_orbit_integrable ((σX).comp ι) μ
    (fun y => (hc y.val).subtype_mk _) f (X.orthogonalProjectionOnto x)
  refine Eq.trans ?_ (X.subtypeL.integral_comp_comm hi)
  change (∫ g, f g • π (ι g) (X.starProjection x) ∂μ) = _
  congr 1

end Local

variable {S : Type} [Fintype S] [DecidableEq S] {G : S → Type} [∀ p, Group (G p)]
  [∀ p, TopologicalSpace (G p)] [∀ p, IsTopologicalGroup (G p)]
  [∀ p, MeasurableSpace (G p)] [∀ p, BorelSpace (G p)] [∀ p, SecondCountableTopology (G p)]
  (μ : ∀ p, Measure (G p)) [∀ p, (μ p).IsHaarMeasure] (j : ∀ p, G p →* D.cocycle.Extension)
  (hc : ∀ p x, Continuous fun g => kpL2RightAction ν hν (j p g) x)

/-- Apply finite local tests to the range of a bounded automorphic operator. -/
def kpDiscreteTestProduct (L : H →L[ℂ] H) (f : ∀ p, SchwartzBruhat (G p)) : H →L[ℂ] H :=
  (Finset.univ.toList.map fun p => kpLocalHeckeOperator hν (μ p) (j p) (hc p) (f p)).prod ∘L L

local notation "hnX" => fun a (y : X) => (kpL2RightTranslate ν hν a).norm_map y.val
local notation "hcX" => fun p (y : X) => (hc p y.val).subtype_mk (fun g => hX (j p g) y y.property)

omit [∀ p, IsTopologicalGroup (G p)] [DecidableEq S] in
theorem kpDiscreteTestProduct_compression [CompleteSpace X] (L : H →L[ℂ] H)
    (f : ∀ p, SchwartzBruhat (G p)) :
    X.orthogonalProjectionOnto ∘L kpDiscreteTestProduct hν μ j hc L f ∘L X.subtypeL =
      kpFiniteTestProduct μ σX j hnX hcX f ∘L (X.orthogonalProjectionOnto ∘L L ∘L X.subtypeL) := by
  have h (l : List S) (x : H) :
      X.orthogonalProjectionOnto ((l.map fun p => kpLocalHeckeOperator hν (μ p) (j p) (hc p) (f p)).prod x) =
      (l.map fun p => heckeOperator (μ p) σX (j p) hnX ((hcX) p) (f p)).prod
        (X.orthogonalProjectionOnto x) := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
      rw [kpLocalHeckeOperator_onto hν hX, ih]
  exact ContinuousLinearMap.ext fun x => h Finset.univ.toList (L x.val)

variable [∀ p, T2Space (G p)] [∀ p, LocallyCompactSpace (G p)]
  [∀ p, TotallyDisconnectedSpace (G p)] {V : S → Type} [∀ p, AddCommGroup (V p)]
  [∀ p, Module ℂ (V p)] {ρ : ∀ p, Representation ℂ (G p) (V p)}

/-- The factor on a summand is independent of every finite test. -/
theorem exists_kpDiscreteTraceWeight_factor {B : Set (Submodule ℂ H)}
    (hB : ∀ Y ∈ B, IsIrreducibleSubrepresentation π Y) (hx : X ∈ B)
    (hρ : ∀ p, IsAdmissible (ρ p)) (hirr : ∀ p, (ρ p).IsIrreducible)
    (hi : ∀ p, IsKPL2RightTranslationIsotypic ν hν (ρ p) (j p) X)
    (hcomm : ∀ p q, p ≠ q → ∀ g h, Commute (j p g) (j q h))
    (L : H →L[ℂ] H) (hL : ∀ p g x, L (π (j p g) x) = π (j p g) (L x))
    (ht : ∀ f, IsTraceClass (kpDiscreteTestProduct hν μ j hc L f)) :
    ∃ a : ℂ, ∀ f, kpDiscreteTraceWeight B (kpDiscreteTestProduct hν μ j hc L f) X =
      a * ∏ p, Character.distribution (μ p) (ρ p) (hρ p) (f p) := by
  have : CompleteSpace X := (hB X hx).1.completeSpace_coe
  have hiX := (hB X hx).2.2.1
  let τ := kpSummandAction hν hiX
  let M := X.orthogonalProjectionOnto ∘L L ∘L X.subtypeL
  have hm (p : S) (g : G p) : M ∘L τ (j p g) = τ (j p g) ∘L M := by
    ext1 x
    apply Subtype.ext
    change X.starProjection (L (π (j p g) x.val)) = π (j p g) (X.starProjection (L x.val))
    rw [hL, starProjection_map_comm π (fun a z => (kpL2RightTranslate ν hν a).norm_map z) hiX]
  have hs (p : S) := IsKPL2RightTranslationIsotypic.occurrencesSeparate hν hiX (hi p)
  have htc (f : ∀ p, SchwartzBruhat (G p)) := isTraceClass_compression X _ (ht f)
  simp only [kpDiscreteTestProduct_compression hν hiX] at htc
  obtain ⟨a, ha⟩ := exists_kpFiniteTestProduct_trace μ τ j
    (fun g y => (kpL2RightTranslate ν hν g).norm_map y.val)
    (fun p y => (hc p y.val).subtype_mk _) hρ hirr hs
    (fun p q hpq g h => (hcomm p q hpq g h).map τ) M hm htc
  refine ⟨a, fun f => ?_⟩
  rw [kpDiscreteTraceWeight_eq hB _ hx, kpDiscreteTestProduct_compression hν hiX]
  exact ha f

end Langlands.KazhdanPatterson
