import Langlands.Covering.KazhdanPatterson.KPTraceSpectralReduction
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPIsotypicCharacter

/-! # From isotypic character sums to local models -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic Langlands.HarmonicAnalysis
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r' + 1) c)
  {V : Finset (HeightOneSpectrum (𝓞 K))} {u₀ u₁ : HeightOneSpectrum (𝓞 K)}

set_option quotPrecheck false
local notation "F" => fun v : V => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : V => GeneralLinear (r' + 1) ((F) v)
local notation "E" => fun v : V => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
local notation "jMap" => fun v : V =>
  kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c C.hc C.ρ C.hJ C.s C.hs

namespace KPTraceCoverData

set_option maxHeartbeats 2400000
set_option maxRecDepth 8192

/-- The irreducible admissible model exists for the given compatible topology. -/
theorem exists_finiteTraceModel (v : HeightOneSpectrum (𝓞 K))
    [t : TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension] :
    letI := C.topology
    (IsHomeomorph ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v c C.hc C.ρ C.hJ C.s C.hs).trans
      (kpFinitePlaceTwistedCoverEquiv hζ v c C.hc C.ρ).symm)) →
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant _ _ ν), IsFiniteMeasure ν →
    ∀ X, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
      (π : Representation ℂ (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension U),
      IsAdmissible π ∧ IsKPL2RightTranslationIsotypic ν hν π
        (kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs) X ∧ π.IsIrreducible := by
  let := C.topology
  have := C.group
  intro ht ν hν hfin X hX
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  have he : D.topology = t := by
    have ht' := ht.isQuotientMap.eq_coinduced
    let : TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension := D.topology
    exact (C.isHomeomorph_twisted v D).isQuotientMap.eq_coinduced.trans ht'.symm
  subst t
  exact kpDiscreteFiniteComponent K n hζ r' c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff C.hTor
    C.levels C.proj ν hν hfin v D (C.isHomeomorph_twisted v D) X hX.2

variable {J : Type}

/-- Product of local isotypic characters at the exceptional finite places. -/
def isotypicProduct
    [∀ v : V, TopologicalSpace ((E) v)] [∀ v, IsTopologicalGroup ((E) v)]
    [∀ v, T2Space ((E) v)] [∀ v, LocallyCompactSpace ((E) v)] [∀ v, TotallyDisconnectedSpace ((E) v)]
    [∀ v, MeasurableSpace ((E) v)] [∀ v, BorelSpace ((E) v)]
    (μt : ∀ v, Measure ((E) v)) [∀ v, (μt v).IsHaarMeasure] :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_ : IsKPQuotientRightInvariant _ _ ν) (_ : Submodule ℂ (Lp ℂ 2 ν))
      (_ : ∀ v, SchwartzBruhat ((E) v)), ℂ := by
  let := C.topology
  intro ν hν X f
  exact ∏ v, kpIsotypicCharacter (μt v) hν ((jMap) v) X (f v)

/-- A weighted identity of isotypic products on elliptically supported pairs
supplies actual local models and a sum over copies for all comparison pairs. -/
theorem comparison_of_isotypic (hu : u₀ ≠ u₁) (m : J → ℕ) {B : ℂ} (hB : B ≠ 0)
    {W : V → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v, Representation ℂ ((G) v) (W v)) (hτ : ∀ v, IsAdmissible (τ v))
    (hi : ∀ v, (τ v).IsIrreducible) (ω : ∀ v, ((F) v)ˣ →* ℂˣ)
    [t : ∀ v, TopologicalSpace ((E) v)] [∀ v, IsTopologicalGroup ((E) v)]
    [∀ v, T2Space ((E) v)] [∀ v, LocallyCompactSpace ((E) v)] [∀ v, TotallyDisconnectedSpace ((E) v)] :
    letI := C.topology
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant _ _ ν), IsFiniteMeasure ν → ∀ (X : J → Submodule ℂ (Lp ℂ 2 ν)),
    (∀ j, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val (X j)) →
    (∀ v : V, IsHomeomorph ((WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ v.1 c C.hc C.ρ C.hJ C.s C.hs).trans
      (kpFinitePlaceTwistedCoverEquiv hζ v.1 c C.hc C.ρ).symm)) →
    letI : ∀ v : V, MeasurableSpace ((G) v) := fun _ => borel _
    haveI : ∀ v : V, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
    letI : ∀ v : V, MeasurableSpace ((E) v) := fun _ => borel _
    haveI : ∀ v : V, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
    letI : ∀ v : V, MeasurableSpace ((F) v)ˣ := fun _ => borel _
    haveI : ∀ v : V, TotallyDisconnectedSpace ((G) v) := fun _ =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
    ∀ (μ : ∀ v, Measure ((G) v)) [∀ v, (μ v).IsHaarMeasure]
      (μt : ∀ v, Measure ((E) v)) [∀ v, (μt v).IsHaarMeasure]
      (μZ : ∀ v, Measure ((F) v)ˣ) (μZt : ∀ v, Measure (Subgroup.center ((E) v))),
    let Test := fun v : V => KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
      (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μZ v) (μZt v) (ω v)
      (v.1 = u₀) (v.1 = u₁)
    (∀ d : ∀ v, Test v, (∀ v, (d v).HasEllipticSupport) →
      HasSum (fun j => (m j : ℂ) * (B * C.isotypicProduct μt hν (X j) (fun v => (d v).ft)))
        (∏ v, Character.distribution (μ v) (τ v) (hτ v) (d v).f)) →
    ∃ (U : J → V → Type) (_ : ∀ j v, AddCommGroup (U j v)) (_ : ∀ j v, Module ℂ (U j v))
      (π : ∀ j v, Representation ℂ ((E) v) (U j v)) (hπ : ∀ j v, IsAdmissible (π j v)),
      (∀ j v, IsKPL2RightTranslationIsotypic ν hν (π j v) ((jMap) v) (X j) ∧
        (π j v).IsIrreducible) ∧
    ∀ d : ∀ v, Test v,
    Summable (fun i : Σ j, Fin (m j) => ∏ v, Character.distribution (μt v) (π i.1 v) (hπ i.1 v) (d v).ft) ∧
      (∏ v, Character.distribution (μ v) (τ v) (hτ v) (d v).f) =
        B * ∑' i : Σ j, Fin (m j), ∏ v, Character.distribution (μt v) (π i.1 v) (hπ i.1 v) (d v).ft := by
  let := C.topology
  let : ∀ v : V, MeasurableSpace ((G) v) := fun _ => borel _
  have : ∀ v : V, BorelSpace ((G) v) := fun _ => ⟨rfl⟩
  let : ∀ v : V, MeasurableSpace ((E) v) := fun _ => borel _
  have : ∀ v : V, BorelSpace ((E) v) := fun _ => ⟨rfl⟩
  let : ∀ v : V, MeasurableSpace ((F) v)ˣ := fun _ => borel _
  have : ∀ v : V, TotallyDisconnectedSpace ((G) v) := fun _ =>
    LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
  intro ν hν hfin X hX htop μ _ μt _ μZ μZt Test h
  choose U a b π hπ using fun j (v : V) => C.exists_finiteTraceModel v.val (htop v) ν hν hfin (X j) (hX j)
  let hA := fun j v => (hπ j v).1
  refine ⟨U, a, b, π, hA, fun j v => (hπ j v).2, ?_⟩
  intro d
  have hr (v : V) : ∃ d' : Test v, d'.HasEllipticSupport ∧
      Character.distribution (μ v) (τ v) (hτ v) d'.f = Character.distribution (μ v) (τ v) (hτ v) (d v).f ∧
      ∀ j, kpIsotypicCharacter (μt v) hν ((jMap) v) (X j) d'.ft =
        Character.distribution (μt v) (π j v) (hA j v) (d v).ft := by
    obtain ⟨D⟩ := C.exists_twistedSplitting v.val
    have he : D.topology = t v := by
      have ht := (htop v).isQuotientMap.eq_coinduced
      let : TopologicalSpace ((E) v) := D.topology
      exact (C.isHomeomorph_twisted v.val D).isQuotientMap.eq_coinduced.trans ht.symm
    have : CharZero ((F) v) := charZero_of_injective_algebraMap (algebraMap K ((F) v)).injective
    obtain ⟨d', hs, ha, hb⟩ := (d v).exists_elliptic_replacement (Nat.succ_pos r') D he
      (fun h₁ h₀ => hu (h₀.symm.trans h₁))
    refine ⟨d', hs, ha (μ v) _ (τ v) (hτ v) (hi v), fun j => ?_⟩
    rw [kpIsotypicCharacter_eq (μt v) (hA j v) (hπ j v).2.1 (hπ j v).2.2]
    exact hb (μt v) _ (π j v) (hA j v) (kpFinitePlace_genuine_of_isotypic hζ v.val c C.hc C.ρ
      C.hJ C.s C.hs C.ε.property (hX j) (hπ j v).2.1 (hπ j v).2.2)
  choose d' hs ha hb using hr
  let y := fun j => ∏ v, Character.distribution (μt v) (π j v) (hA j v) (d v).ft
  have hw : HasSum (fun j => (m j : ℂ) * (B * y j))
      (∏ v, Character.distribution (μ v) (τ v) (hτ v) (d v).f) := by
    simpa only [isotypicProduct, ha, hb, y] using h d' hs
  have hc := kpTrace_hasSum_copies m (fun j => B * y j) hw
  have hh : HasSum (fun i : Σ j, Fin (m j) => y i.1)
      (B⁻¹ * ∏ v, Character.distribution (μ v) (τ v) (hτ v) (d v).f) := by
    simpa only [inv_mul_cancel_left₀ hB] using hc.mul_left B⁻¹
  exact ⟨hh.summable, by rw [hh.tsum_eq, mul_inv_cancel_left₀ hB]⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
