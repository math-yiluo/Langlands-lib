import Langlands.Covering.KazhdanPatterson.KPFixedCentreComponents
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTypeEquivalence

/-! # Auxiliary models for the fixed-centre spectrum with the source adjoined -/

noncomputable section
set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands
open Langlands.Global Langlands.GeneralLinear Langlands.Automorphic
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

open scoped Classical

section Adjoin

variable {I : Type} {V₀ : Type} {V : I → Type} [AddCommGroup V₀] [Module ℂ V₀]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The extra index `none` carries the source model, even for an empty spectrum. -/
def kpWithSourceSpace (V₀ : Type) (V : I → Type) : Option I → Type
  | none => V₀
  | some i => V i

instance (i : Option I) : AddCommGroup (kpWithSourceSpace V₀ V i) :=
  Option.casesOn i (inferInstanceAs (AddCommGroup V₀)) (fun j => inferInstanceAs (AddCommGroup (V j)))

instance (i : Option I) : Module ℂ (kpWithSourceSpace V₀ V i) :=
  Option.casesOn i (inferInstanceAs (Module ℂ V₀)) (fun j => inferInstanceAs (Module ℂ (V j)))

/-- Adjoin a specified representation without changing any of the given models. -/
def kpWithSource {G : Type} [Group G] (ρ₀ : Representation ℂ G V₀)
    (ρ : ∀ i, Representation ℂ G (V i)) (i : Option I) :
    Representation ℂ G (kpWithSourceSpace V₀ V i) :=
  Option.casesOn i ρ₀ ρ

end Adjoin

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r' + 1) c) (v : HeightOneSpectrum (𝓞 K))

local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
set_option quotPrecheck false in
local notation "Gᵥ" => GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion


variable {I : Type} {V₀ W₀ : Type} {V W : I → Type}
  [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
  [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]

/-- All auxiliary models, including the specified source, are lifts in the given
sector and have the same equivalences on the two sides. -/
def IsAuxiliaryModelFamily (D : LocalSplitData (projection σᵥ))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    (ρ₀ : Representation ℂ (σᵥ).Extension V₀) (π₀ : Representation ℂ Gᵥ W₀)
    (ρ : ∀ i, Representation ℂ (σᵥ).Extension (V i)) (π : ∀ i, Representation ℂ Gᵥ (W i)) : Prop :=
  (∀ i, IsKPCharacterLiftWithCentre (kpFinitePlace_natCast_ne_zero v)
    κᵥ Hᵥ c D εᵥ (Ωᵥ Ω) (kpWithSource ρ₀ ρ i) (kpWithSource π₀ π i)) ∧
  HasKPFixedCentreTypeEquivalence (kpWithSource ρ₀ ρ) (kpWithSource π₀ π)

set_option maxHeartbeats 3200000

/-- At either auxiliary place choose ordinary witnesses for all members of
 the spectrum, with the original source witness in the extra slot. -/
theorem exists_auxiliaryModelFamily [CompactSpace (AdeleQuotient K)]
    (e : ∀ w : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (S : CuspidalOperatorRealization K r') (a b : HeightOneSpectrum (𝓞 K))
    (T : Finset (HeightOneSpectrum (𝓞 K))) (hv : v = a ∨ v = b)
    (D : LocalSplitData (projection σᵥ))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (ρ₀ : Representation ℂ (σᵥ).Extension V₀) (π₀ : Representation ℂ Gᵥ W₀)
    (hl₀ : IsKPCharacterLiftWithCentre (kpFinitePlace_natCast_ne_zero v)
      κᵥ Hᵥ c D εᵥ (Ωᵥ Ω) ρ₀ π₀) (hs₀ : IsEssentiallySquareIntegrable π₀)
    (ρ : ∀ i, Representation ℂ (σᵥ).Extension (V i)) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) (X : I → Submodule ℂ (Lp ℂ 2 ν)),
      (∀ i, C.HasFixedCentreComponent v D Ω (v = a ∨ v = b ∨ v ∉ T)
        (FixedCentreOrdinaryCondition v e S a b) hν (X i) (ρ i)) →
    ∃ (Y : I → Type) (_ : ∀ i, AddCommGroup (Y i)) (_ : ∀ i, Module ℂ (Y i))
      (π : ∀ i, Representation ℂ Gᵥ (Y i)), C.IsAuxiliaryModelFamily v D Ω ρ₀ π₀ ρ π := by
  let := C.topology
  intro ν hν X hρ
  have hv' : v = a ∨ v = b ∨ v ∉ T := hv.imp_right Or.inl
  choose Y g m π hπ using fun i => (hρ i).2.2.2.2.2.2 hv'
  have hl (i : Option I) : IsKPCharacterLiftWithCentre (kpFinitePlace_natCast_ne_zero v)
      κᵥ Hᵥ c D εᵥ (Ωᵥ Ω) (kpWithSource ρ₀ ρ i) (kpWithSource π₀ π i) := by
    cases i with
    | none => exact hl₀
    | some j => exact ⟨(hρ j).2.2.2.2.1, (hπ j).2⟩
  have hs (i : Option I) : IsEssentiallySquareIntegrable (kpWithSource π₀ π i) := by
    cases i with
    | none => exact hs₀
    | some j =>
      change IsEssentiallySquareIntegrable (π j)
      simpa only [FixedCentreOrdinaryCondition, ite_eq_left hv] using (hπ j).1
  refine ⟨Y, g, m, π, hl, ?_⟩
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  exact hasKPFixedCentreTypeEquivalence_of_lifts (r := r' + 1) (n := n)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) Hᵥ (Or.inr rfl) (Nat.succ_pos _) c (C.hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    D εᵥ (Ωᵥ Ω) (fun z => hu ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center
      hζ c C.hc C.ρ C.hJ C.s C.hs v z⟩) _ _ hl hs

end KPTraceCoverData
end Langlands.KazhdanPatterson
