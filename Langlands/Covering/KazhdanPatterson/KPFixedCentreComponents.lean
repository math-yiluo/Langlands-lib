import Langlands.Covering.KazhdanPatterson.KPFixedCentreLocalTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFamily
import Langlands.Covering.KazhdanPatterson.KPTraceIsotypic
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftTransport

/-! # Finite components of the orthogonal family for a fixed central character -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open MeasureTheory Langlands.Global NumberField IsDedekindDomain
open Langlands.GeneralLinear Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open scoped Classical

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r' + 1) c) (v : HeightOneSpectrum (𝓞 K))

local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "jᵥ" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
set_option quotPrecheck false in
local notation "Gᵥ" => GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion

set_option maxHeartbeats 2500000

/-- An irreducible local model of the summand with the prescribed central
character. If `p` holds, this same model must lift to an ordinary representation
satisfying `Q`. -/
def HasFixedCentreComponent (D : LocalSplitData (projection σᵥ))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (p : Prop)
    (Q : ∀ (W : Type) [AddCommGroup W] [Module ℂ W], Representation ℂ Gᵥ W → Prop) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_ : IsKPQuotientRightInvariant C.datum C.rationalLift ν) (_ : Submodule ℂ (Lp ℂ 2 ν))
      {U : Type} [AddCommGroup U] [Module ℂ U], Representation ℂ (σᵥ).Extension U → Prop := by
  let := C.topology
  let := D.topology
  intro ν hν X U _ _ π
  exact
    IsAdmissible π ∧ π.IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν π jᵥ X ∧
    IsUnitarizable π ∧ HasScalarCharacter π (Subgroup.center _).subtype (Ωᵥ Ω) ∧
    (∀ a x, π (inl _ a) x = ((εᵥ).val a : ℂ) • x) ∧
    (p → ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ Gᵥ W),
      Q W τ ∧ IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c D εᵥ π τ)

/-- Choose a component using a lift witness when required and the discrete
finite component theorem otherwise. Both choices use the supplied topology. -/
theorem exists_fixedCentreComponent (D : LocalSplitData (projection σᵥ))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (p : Prop)
    (Q : ∀ (W : Type) [AddCommGroup W] [Module ℂ W], Representation ℂ Gᵥ W → Prop) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν}, IsFiniteMeasure ν →
    ∀ {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    HasKPCentralAction ν hν Ω X →
    (p → ∃ (U W : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : AddCommGroup W)
        (_ : Module ℂ W) (π : Representation ℂ (σᵥ).Extension U) (τ : Representation ℂ Gᵥ W),
      IsKPL2RightTranslationIsotypic ν hν π jᵥ X ∧ Q W τ ∧
      IsKPFinitePlaceLocalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property π τ) →
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (π : Representation ℂ (σᵥ).Extension U),
      C.HasFixedCentreComponent v D Ω p Q hν X π := by
  let := C.topology
  let := C.group
  let := D.topology
  intro ν hν hfin X hx hz hl
  have hD := C.isHomeomorph_twisted v D
  suffices ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
        (π : Representation ℂ (σᵥ).Extension U),
      IsAdmissible π ∧ IsKPL2RightTranslationIsotypic ν hν π jᵥ X ∧ π.IsIrreducible ∧
      (p → ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ Gᵥ W),
        Q W τ ∧ IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v) κᵥ Hᵥ c D εᵥ π τ) by
    obtain ⟨U, g, m, π, ha, his, hi, hq⟩ := this
    obtain ⟨hu, hg⟩ := kpTraceIsotypic C v hx π his hi
    exact ⟨U, g, m, π, ha, hi, his, hu,
      hz.finite_scalar hζ c C.hc C.ρ C.hJ C.s C.hs v his hi, hg, hq⟩
  by_cases hp : p
  · obtain ⟨U, W, g, m, g', m', π, τ, his, hq, D', hd, h⟩ := hl hp
    have h' := h.change_split (D' := D) (kpLocalTopology_eq hd hD)
    exact ⟨U, g, m, π, h'.2.2.2.choose, his, h'.1, fun _ => ⟨W, g', m', τ, hq, h'⟩⟩
  · obtain ⟨U, g, m, π, ha, his, hi⟩ := kpDiscreteFiniteComponent K n hζ r' c C.hc C.ρ C.J
      C.hJ C.s C.hs C.hcoeff C.hTor C.levels C.proj ν hν hfin v D hD X hx.2
    exact ⟨U, g, m, π, ha, his, hi, fun h => (hp h).elim⟩

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r') (a b : HeightOneSpectrum (𝓞 K))
  (T : Finset (HeightOneSpectrum (𝓞 K)))

/-- The ordinary representation is essentially square-integrable at the two
auxiliary places and is a component of the given cuspidal realization elsewhere
when a lift is required. -/
def FixedCentreOrdinaryCondition (W : Type) [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ Gᵥ W) : Prop :=
  if v = a ∨ v = b then JacquetLanglands.IsEssentiallySquareIntegrable τ
  else IsCuspidalRealizationLocalComponent S v
    (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map (e v).toRingHom))

set_option hygiene false in
local notation "L" => fun w => IsKPFinitePlaceGlobalLift hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e
set_option hygiene false in
local notation "E" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property

/-- The orthogonal family spanning all competitors can be equipped simultaneously
at every finite place with components in the prescribed sector. At the two
auxiliary places and off the free set these components retain the lift witnesses. -/
theorem exists_fixedCentreSpectrum
    (D : ∀ w : HeightOneSpectrum (𝓞 K),
      LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ)))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
    ∃ (F : Set (Submodule ℂ (Lp ℂ 2 ν))) (U : F → HeightOneSpectrum (𝓞 K) → Type)
      (_ : ∀ i w, AddCommGroup (U i w)) (_ : ∀ i w, Module ℂ (U i w))
      (π : ∀ i w, Representation ℂ (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ).Extension (U i w)),
      IsKPDiscreteFamily hν C.ε.val (fun X => HasKPCentralAction ν hν Ω X ∧
        E a ν hν X ∧ E b ν hν X ∧ ∀ w ∉ T, w ≠ a → w ≠ b → L w ν hν S X) F ∧
      ∀ (i : F) w, C.HasFixedCentreComponent w (D w) Ω (w = a ∨ w = b ∨ w ∉ T)
        (FixedCentreOrdinaryCondition w e S a b) hν i.val (π i w) := by
  let := C.topology
  intro ν hν hfin
  obtain ⟨F, hF⟩ := exists_kpFixedCentreCompetitorFamily hζ c C.hc C.ρ C.hJ C.s C.hs
    C.ε.val C.ε.property e ν hν S Ω a b T
  have h (i : F) (w : HeightOneSpectrum (𝓞 K)) :
      ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
        (π : Representation ℂ (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ).Extension U),
        C.HasFixedCentreComponent w (D w) Ω (w = a ∨ w = b ∨ w ∉ T)
          (FixedCentreOrdinaryCondition w e S a b) hν i.val π := by
    obtain ⟨hx, hz, ha, hb, hout⟩ := hF.1 i.val i.property
    apply C.exists_fixedCentreComponent w (D w) Ω _ _ hfin hx hz
    intro hw
    by_cases haux : w = a ∨ w = b
    · have he : E w ν hν i.val := haux.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
      obtain ⟨U, W, g, m, g', m', π, τ, his, hl, hsq⟩ := he
      exact ⟨U, W, g, m, g', m', π, τ, his,
        by simpa only [FixedCentreOrdinaryCondition, ite_eq_left haux] using hsq, hl⟩
    · have hne := not_or.mp haux
      obtain ⟨U, W, g, m, g', m', π, τ, his, ht, hl⟩ :=
        hout w ((hw.resolve_left hne.1).resolve_left hne.2) hne.1 hne.2
      exact ⟨U, W, g, m, g', m', π, τ, his,
        by simpa only [FixedCentreOrdinaryCondition, ite_eq_right haux] using ht, hl⟩
  choose U g m π hπ using h
  exact ⟨F, U, g, m, π, hF, hπ⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
