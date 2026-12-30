import Langlands.Covering.KazhdanPatterson.KPLeviAdelicAction

/-! # Local actions and parameters of proper Levi coefficient spaces -/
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
set_option quotPrecheck false
open Langlands.Correspondence GeneralLinear
open GeneralLinear.Iwasawa (IsUniformizingElement)

/-- The two identities required by the Hilbert realization, for sections
satisfying a given predicate. -/
def SectionLaw (v : Global.FinitePlace K) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    {Z : Type} [AddCommGroup Z] [Module ℂ Z] (ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ)
    (u : Eigenvalues (r+1)) (A : ((kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension → Z) → Prop) :
    Prop :=
  ∀ f, A f → (∀ (k : (C.tameSplit v hv).lift.range) g, f (g * k.val) = f g) ∧
    HasTameSectionAction (C := C) v hv ϖ u f

/-- Scalar action and right invariance on every normalized fixed section at
a tame place with uniform levels, for every choice of uniformizer. -/
def LocalSectionAction (v : Global.FinitePlace K) {Z : Type} [AddCommGroup Z] [Module ℂ Z]
    (B : BlockShape (r+1)) (ρ : Representation ℂ
      (leviPreimage B (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)) Z)
    (u : Eigenvalues (r+1)) : Prop :=
  ∀ (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n),
    KPMezoAssumptionOne n (r+1) c → 1 < r+1 → C.HasUniformLevels v →
    ∀ ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ,
      IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ →
    C.SectionLaw v hv ϖ u (IsKPLeviFixedSection (C.tameSplit v hv)
      (kpFinitePlace_natCast_ne_zero (n := n) v) B ρ)

/-- The coefficient space with all its local Levi actions and the corresponding
parameters for normalized induction. -/
structure LeviSectionFamily where
  shape : BlockShape (r+1)
  space : Type
  [add : AddCommGroup space]
  [mod : Module ℂ space]
  action : ∀ v : Global.FinitePlace K, Representation ℂ
    (leviPreimage shape (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)) space
  parameter : Global.FinitePlace K → Eigenvalues (r+1)
  localAction : ∀ v, C.LocalSectionAction v shape (action v) (parameter v)

attribute [instance] LeviSectionFamily.add LeviSectionFamily.mod

variable {C} {k : ℕ} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {Q : C.LeviQuotientData (kpLeviShape l hs)}

private theorem law_summand (S : C.LeviSummand (kpLeviShape l hs) Q) (hk : 1 < k)
    (v : Global.FinitePlace K) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1) (hl : C.HasUniformLevels v)
    (ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ)
    (hϖ : IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ) :
    C.SectionLaw v hv ϖ (S.parameters v) (S.IsSectionAt v hv) :=
  fun f hf => ⟨AdelicUnitaryAction.fixed_rightAt v hv S (f := f) hf,
    S.integralAt v hv h1 hr (Nat.zero_lt_of_lt hk) hl (ϖ := ϖ) hϖ (f := f) hf⟩

private theorem localAction_summand (S : C.LeviSummand (kpLeviShape l hs) Q) (hk : 1 < k)
    (v : Global.FinitePlace K) : C.LocalSectionAction v (kpLeviShape l hs)
      (S.action.comp (C.twistedLeviEmbedding v (kpLeviShape l hs))) (S.parameters v) :=
  law_summand S hk v

/-- Restrict the summand along the twisted local embeddings. -/
def LeviSummand.sectionFamily (S : C.LeviSummand (kpLeviShape l hs) Q) (hk : 1 < k) :
    C.LeviSectionFamily where
  shape := kpLeviShape l hs
  space := S.val
  action v := S.action.comp (C.twistedLeviEmbedding v (kpLeviShape l hs))
  parameter := S.parameters
  localAction := localAction_summand S hk

namespace LeviSectionFamily
variable (D : C.LeviSectionFamily)

/-- The family must arise from a single genuine discrete summand for a proper Levi. -/
def IsDiscreteProper : Prop :=
  ∃ (k : ℕ) (hk : 1 < k) (l : Fin k → ℕ) (hs : ∑ i, (l i + 1) = r+1)
    (R : C.LeviQuotientData (kpLeviShape l hs)) (S : C.LeviSummand (kpLeviShape l hs) R),
    D = S.sectionFamily hk

variable (v : Global.FinitePlace K) (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
local notation "Gv" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension

/-- Normalized covariance and right invariance in the local coefficient space. -/
def IsFixedSection (f : Gv → D.space) : Prop :=
  IsKPLeviFixedSection (C.tameSplit v hv) (kpFinitePlace_natCast_ne_zero (n := n) v)
    D.shape (D.action v) f

variable {D}
theorem IsDiscreteProper.leviParameter [CompactSpace (AdeleQuotient K)]
    (h : D.IsDiscreteProper) (h1 : KPMezoAssumptionOne n (r+1) c)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) (fun w => D.parameter w.val) := by
  obtain ⟨k,hk,l,hs,R,S,rfl⟩ := h
  exact S.leviParameter V h1 hk e he

end LeviSectionFamily
end Langlands.KazhdanPatterson.KPTraceCoverData
