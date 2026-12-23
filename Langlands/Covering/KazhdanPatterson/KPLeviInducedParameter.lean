import Langlands.Covering.KazhdanPatterson.KPLeviSphericalRestriction
import Langlands.Covering.KazhdanPatterson.KPLeviInducedLine

/-! # A family of induced spherical parameters for each discrete Levi summand -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 60000
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear
open GeneralLinear.Iwasawa (IsUniformizingElement)
open CompletionPadic PadicField.TopologicalData Filter Langlands.Analysis Covering.GenuineAutomorphic
open private tameDiagonal from Langlands.Covering.KazhdanPatterson.KPTameSeriesPair
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (v : Global.FinitePlace K)
  (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (B : BlockShape (r+1))
  {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "M" => coveredLevi P B
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "D" => C.tameSplit v hv
local notation "G" => (σ).Extension
local notation "εv" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v

theorem tameModelParameter_uniformizer {ϖ π : Fvˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ)
    (hπ : IsUniformizingElement (ValuativeRel.valuation Fv) π)
    {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V) :
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ha : IsAdmissible τ)
      (hd : Module.finrank ℂ (fixedVectors τ (D).lift.range) = 1),
      C.tameModelParameter v hv μ π τ ha hd = C.tameModelParameter v hv μ ϖ τ ha hd := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ _ ha hd
  exact kpCoverStandardParameter_uniformizer (C.tameSplit_normalized v hv) (tameDiagonal C v)
    hϖ hπ (CompletionPadic.padicField v) τ μ ha hd

/-- One standard parameter serves all uniformizers at this place. -/
theorem exists_localizedInduction (ξ : Representation ℂ M R) (Z : Submodule ℂ R)
    (h : C.HasSphericalLeviModel v hv B ξ Z) :
    ∃ u : Eigenvalues (r+1), ∀ {ϖ : Fvˣ}, IsUniformizingElement (ValuativeRel.valuation Fv) ϖ →
      C.HasLocalizedInduction v hv B ξ Z ϖ u := by
  let := (D).topology
  have := (D).isTopologicalGroup
  have := (D).t2Space
  have := (D).locallyCompactSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨Y,hY,hL⟩ := h
  let I := ((kpNormalizedInduction σ D hn εv B).obj Y).obj
  have hd : Module.finrank ℂ (fixedVectors I.representation (D).lift.range) = 1 :=
    (kpLeviInducedFixedEquiv (C.tameSplit_normalized v hv) B εv Y).finrank_eq.trans hL
  have ha : IsAdmissible I.representation := isAdmissible_kpNormalizedInduction σ D hn B εv Y hY.2.1
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨π,hπ,_⟩ := exists_kpLeviUniformizer Fv
  refine ⟨C.tameModelParameter v hv Measure.haar π I.representation ha hd, fun {ϖ} hϖ =>
    ⟨Y,hY,Measure.haar,inferInstance,hd,?_⟩⟩
  exact C.tameModelParameter_uniformizer v hv hϖ hπ I.representation Measure.haar ha hd

/-- Choose one parameter at each place, using the all-ones tuple at places
without a tame spherical model. -/
def inducedParameter (ξ : Representation ℂ M R) (Z : Submodule ℂ R) : Eigenvalues (r+1) :=
  if h : ∃ hw : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n, C.HasSphericalLeviModel v hw B ξ Z then
    (C.exists_localizedInduction v h.choose B ξ Z h.choose_spec).choose
  else Eigenvalues.ofTuple 1

theorem inducedParameter_spec (ξ : Representation ℂ M R) (Z : Submodule ℂ R)
    (h : C.HasSphericalLeviModel v hv B ξ Z) {ϖ : Fvˣ}
    (hϖ : IsUniformizingElement (ValuativeRel.valuation Fv) ϖ) :
    C.HasLocalizedInduction v hv B ξ Z ϖ (C.inducedParameter v B ξ Z) := by
  have he : ∃ hw : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n,
      C.HasSphericalLeviModel v hw B ξ Z := ⟨hv,h⟩
  rw [inducedParameter,dite_eq_left he]
  exact (C.exists_localizedInduction v he.choose B ξ Z he.choose_spec).choose_spec hϖ

namespace LeviSummand
variable {C B} {Q : C.LeviQuotientData B} (S : C.LeviSummand B Q)
local notation "Λ" => C.coveredLeviAutomorphicSubgroup B

/-- Parameter family of the summand, independent of the choice of an excluded set. -/
def parameters (v : Global.FinitePlace K) : Eigenvalues (r+1) :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
  let D₀ := Q.2.2.val
  C.inducedParameter v B (blockQuotientL2Action D₀.ν D₀.hν) S.val

variable {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {Q' : C.LeviQuotientData (kpLeviShape l hs)} (S' : C.LeviSummand (kpLeviShape l hs) Q')
  (V : Finset (Global.FinitePlace K))
local notation "L" => kpLeviShape l hs

theorem induces_parameters (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k) :
    S'.Induces V (fun w => S'.parameters w.val) := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace (C.coveredLeviAutomorphicSubgroup L)) := borel _
  let R₀ := Q'.2.2.val
  have hr : 1 < r+1 := by
    have he : k ≤ r+1 := by
      rw [← hs]
      simpa using (Finset.sum_le_sum (s := Finset.univ) (f := fun _ : Fin k => 1)
        (g := fun i => l i + 1) fun i _ => Nat.succ_pos (l i))
    exact hk.trans_le he
  refine (S'.sphericalModels h1 hr (Nat.zero_lt_of_lt hk)).mono ?_
  intro w hw _ ht ϖ hϖ
  exact C.inducedParameter_spec w ht L (blockQuotientL2Action R₀.ν R₀.hν) S'.val (hw ht) hϖ

/-- A proper Levi summand supplies a genuine block parameter. -/
theorem leviParameter [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) (fun w => S'.parameters w.val) :=
  .of_leviSummand h1 hk e he Q' S' (S'.induces_parameters V h1 hk)

end LeviSummand
end Langlands.KazhdanPatterson.KPTraceCoverData
