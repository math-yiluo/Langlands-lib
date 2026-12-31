import Langlands.Covering.KazhdanPatterson.KPLeviSectionFamily
import Langlands.Covering.KazhdanPatterson.KPLeviJointTrace
import Langlands.Covering.KazhdanPatterson.KPFiniteTateFactor

/-! # Proper Levi traces from adelic realizations of fixed sections -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 25000
set_option synthInstance.maxHeartbeats 8000
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Filter Langlands.Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic Langlands.Unramified
open KPSphericalCuspidalFamily
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ}
  (C : KPTraceCoverData hζ (r+1) c) (V : Finset (Global.FinitePlace K))
local notation "Good" => {v // v ∉ V}

/-- Every finite place outside the exceptional set is tame and has the required
levels simultaneously for every block rank. -/
def IsUniformOutside : Prop :=
  ∀ v : Good, Sum.inl v.val ∈ kpNumberFieldTamePlaces (K := K) n ∧ C.HasUniformLevels v.val

theorem eventually_uniformOutside : ∀ᶠ U in atTop, C.IsUniformOutside U := by
  classical
  have hi : Tendsto (Sum.inl : Global.FinitePlace K → KTheory.NumberFieldPlace K) cofinite cofinite :=
    Sum.inl_injective.tendsto_cofinite
  have hf := eventually_cofinite.mp ((hi.eventually (eventually_kpNumberFieldTamePlaces n)).and
    C.eventually_uniformLevels)
  filter_upwards [eventually_finset_atTop_subset hf.toFinset] with U hU
  exact fun v => of_not_not fun h => v.property (hU (hf.mem_toFinset.mpr h))

namespace AdelicUnitaryAction
variable {C V} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : C.AdelicUnitaryAction H) (hV : C.IsUniformOutside V)

/-- Realized vectors from arbitrary proper standard Levi summands. Each defining
section must be spherical at once at all places outside `V`. -/
def sectionVectors : Set H :=
  {y | ∃ (D : C.LeviSectionFamily) (_ : D.IsDiscreteProper)
      (P : KPSectionRealization π.action D.space) (x : P.space),
    P.realize x = y ∧ ∀ (v : Good) a, (∀ g, Commute a (C.twistedEmbedding v.val g)) →
      D.IsFixedSection v.val (hV v).1 (P.slice (C.twistedEmbedding v.val) x a)}

variable [CompleteSpace H]
section Realize
open GeneralLinear.Iwasawa (IsUniformizingElement)
open CompletionPadic PadicField.TopologicalData Langlands.Analysis Covering.GenuineAutomorphic
open Langlands.Correspondence
set_option quotPrecheck false
variable (v : Global.FinitePlace K) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Gv" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension

set_option allowUnsafeReducibility true in
attribute [local irreducible] kpFinitePlaceTwistedCocycle tameSplit LeviSummand.IsSectionAt
  LeviSummand.parameters HasTameSectionAction

private theorem letter_of_law {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (T : KPSectionRealization π.action Z) (x : T.space) {ϖ : Fvˣ} {u : Eigenvalues (r+1)}
    {A : (Gv → Z) → Prop} (h : C.SectionLaw v hv ϖ u A)
    (hx : ∀ a, (∀ g, Commute a (C.twistedEmbedding v g)) → A (T.slice (C.twistedEmbedding v) x a))
    (i : Fin (r+2)) (b : Bool) :
    let z := standardHeckeScalar (CompletionPadic.padicField v) u i
    π.letter v hv ϖ i b (T.realize x) = (if b then starRingEnd ℂ z else z) • T.realize x := by
  unfold SectionLaw at h
  exact letter_of_action v hv π T x ϖ u A (fun {f} hf => (h f hf).1)
    (fun {f} hf => (h f hf).2) hx i b

/-- The Hecke operator on a realized fixed section is scalar. -/
theorem letter_realize (D : C.LeviSectionFamily) (P : KPSectionRealization π.action D.space)
    (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hl : C.HasUniformLevels v)
    {ϖ : Fvˣ} (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (x : P.space) (hx : ∀ a, (∀ g, Commute a (C.twistedEmbedding v g)) →
      D.IsFixedSection v hv (P.slice (C.twistedEmbedding v) x a)) (i : Fin (r+2)) (b : Bool) :
    let z := standardHeckeScalar (CompletionPadic.padicField v) (D.parameter v) i
    π.letter v hv ϖ i b (P.realize x) = (if b then starRingEnd ℂ z else z) • P.realize x :=
  π.letter_of_law v hv P x (D.localAction v hv h1 hr hl ϖ hϖ) hx i b

end Realize

/-- The operator family uses the transported finite uniformizers. -/
def uniformLetters (w : Good × Fin (r+2) × Bool) : H →L[ℂ] H :=
  π.letter w.1.val (hV w.1).1 (kpFiniteUniformizer w.1.val) w.2.1 w.2.2

private theorem uniformLetters_realize
    (D : C.LeviSectionFamily) (P : KPSectionRealization π.action D.space)
    (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1)
    (x : P.space) (hx : ∀ (v : Good) a, (∀ g, Commute a (C.twistedEmbedding v.val g)) →
      D.IsFixedSection v.val (hV v).1 (P.slice (C.twistedEmbedding v.val) x a))
    (w : Good × Fin (r+2) × Bool) :
    π.uniformLetters hV w (P.realize x) =
      heckeLetters (V := V) (fun v => D.parameter v.val) w • P.realize x := by
  unfold uniformLetters heckeLetters
  exact π.letter_realize w.1.val (hV w.1).1 D P h1 hr (hV w.1).2
    (ϖ := kpFiniteUniformizer w.1.val) (kpFiniteUniformizer_isUniformizingElement w.1.val)
    x (hx w.1) w.2.1 w.2.2

variable [CompactSpace (AdeleQuotient K)]
  (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1)
  (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)

include h1 hr e he in
/-- A single parameter controls the simultaneous action on a realized section
and factors into genuine lower rank systems almost everywhere. -/
theorem sectionVectors_parameter (y : H) (hy : y ∈ π.sectionVectors hV) :
    ∃ z : Good → Eigenvalues (r+1), KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) z ∧
      ∀ w, π.uniformLetters hV w y = heckeLetters z w • y := by
  obtain ⟨D,hD,P,x,hxy,hx⟩ := hy
  rw [← hxy]
  exact ⟨fun v => D.parameter v.val, hD.leviParameter V h1 e he,
    π.uniformLetters_realize hV D P h1 hr x hx⟩

include h1 hr e he in
/-- A trace-class test followed by a bounded map, with range in the closed span
of the fixed sections, yields a proper Levi word trace. -/
theorem leviTraceTerm (I T : H →L[ℂ] H) (ht : IsTraceClass T)
    (hspan : ∀ x, I (T x) ∈ (Submodule.span ℂ (π.sectionVectors hV)).topologicalClosure) :
    KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r
      (kpLeviWordTrace (I ∘L T) (π.uniformLetters hV)) := by
  refine KPLeviTraceTerm.of_heckeGenerators (π.uniformLetters hV) ?_ I T ht (π.sectionVectors hV)
    hspan (π.sectionVectors_parameter hV h1 hr e he)
  exact fun v i => π.letter_adjoint v.val (hV v).1 (kpFiniteUniformizer v.val) i


end AdelicUnitaryAction
end Langlands.KazhdanPatterson.KPTraceCoverData
