import Langlands.Covering.KazhdanPatterson.KPCompactTraceSpan
import Langlands.Covering.KazhdanPatterson.KPFiniteTraceSpan

/-! # Exact regular replacement under coordinatewise level bounds -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
noncomputable section

namespace Langlands.KazhdanPatterson

open Filter _root_.Topology HarmonicAnalysis HarmonicAnalysis.Distribution
open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup

open Classical
open NormalizedTwoCocycle.Extension (projection inl)

section Level

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
  (μ : Measure H) [μ.IsHaarMeasure]

/-- A possibly zero character with nonzero fixed vectors at a prescribed level
in the nonzero case. -/
def KPCharacterAtLevel (U : OpenSubgroup H) (χ : Distribution H) : Prop :=
  χ = 0 ∨ ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (τ : Representation ℂ H W)
    (ht : IsAdmissible τ), τ.IsIrreducible ∧ fixedVectors τ U.toSubgroup ≠ ⊥ ∧
      χ = Character.distribution μ τ ht

theorem KPCharacterAtLevel.orZero {U : OpenSubgroup H} {χ : Distribution H}
    (h : KPCharacterAtLevel μ U χ) : KPCharacterOrZero μ χ := by
  rcases h with h | ⟨W, _, _, τ, ht, hir, _, h⟩
  · exact Or.inl h
  exact Or.inr ⟨W, _, _, τ, ht, hir, h⟩

theorem KPLevelTraceFinite.span [SecondCountableTopology H] [μ.IsMulRightInvariant]
    {U : OpenSubgroup H} {V : Set H} (h : KPLevelTraceFinite.{0,0} μ U V)
    {ι : Type*} (χ : ι → Distribution H) (hχ : ∀ i, KPCharacterAtLevel μ U (χ i)) :
    FiniteDimensional ℂ (kpLocalTraceSpan V χ) := by
  obtain ⟨E, hE, h⟩ := h
  refine Submodule.finiteDimensional_of_le (S₂ := E) (Submodule.span_le.mpr ?_)
  rintro _ ⟨i, rfl⟩
  change (χ i).comp (SchwartzBruhat.supportedIn V).subtype ∈ E
  rcases hχ i with hi | ⟨W, _, _, τ, ht, hir, hu, hi⟩
  · rw [hi, LinearMap.zero_comp]
    exact E.zero_mem
  rw [hi]
  exact h τ ht hir hu

end Level

/-- Replacing one coordinate only needs equality on indices with all other factors nonzero. -/
theorem kpFibreTerm_update {P ι : Type*} [Fintype P] [DecidableEq P] {E : P → Type}
    [∀ v, TopologicalSpace (E v)] (χ : ∀ v, Option ι → Distribution (E v))
    (d : Option ι → ℝ) (t : ℝ) (a : Option ι → ℂ) (f : ∀ v, SchwartzBruhat (E v))
    (v : P) (g : SchwartzBruhat (E v))
    (hg : ∀ x, d x = t → a x ≠ 0 → (∀ w, w ≠ v → χ w x (f w) ≠ 0) → χ v x g = χ v x (f v)) :
    kpFibreTerm χ d t a (Function.update f v g) = kpFibreTerm χ d t a f := by
  funext x
  unfold kpFibreTerm
  by_cases ha : a x = 0
  · simp [ha]
  split
  · rename_i hx
    congr 1
    by_cases h : ∀ w, w ≠ v → χ w x (f w) ≠ 0
    · refine Finset.prod_congr rfl fun w _ => ?_
      by_cases hw : w = v
      · subst w
        rw [Function.update_self, hg x hx ha h]
      · rw [Function.update_of_ne hw]
    · push Not at h
      obtain ⟨w, hw, h0⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ w) (by rwa [Function.update_of_ne hw]),
        Finset.prod_eq_zero (Finset.mem_univ w) h0]
  · rfl


variable {K : Type} [Field K] [NumberField K] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

variable {ι : Type*} (V : Finset (Global.FinitePlace K))
  (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c hc ρ)))
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option hygiene false in
local notation "L" => fun v : V => (HeightOneSpectrum.adicAbv K v.val).Completion
set_option hygiene false in
local notation "T" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c hc ρ
set_option hygiene false in
local notation "G" => fun v : V => (T v).Extension
set_option hygiene false in
local notation "η" => fun v : V => (kpFinitePlaceCoefficientCharacter hζ v.val ε hε).val

include hcoeff
/-- The level at a place may depend on the tests at all other places. -/
theorem kpFibre_hasSum_of_level :
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (L v) (r + 1)
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    haveI : ∀ v, CharZero (L v) := fun _ => charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (χ : ∀ v, Option ι → Distribution (G v)) (d : Option ι → ℝ) (t : ℝ) (a : Option ι → ℂ),
      (∀ (g : ∀ v, SchwartzBruhat (G v)), (∀ v, IsAntiGenuine (inl (T v)) (η v) (g v)) →
        ∀ v, ∃ U : OpenSubgroup (G v), ∀ x, d x = t → a x ≠ 0 →
          (∀ w, w ≠ v → χ w x (g w) ≠ 0) → KPCharacterAtLevel (μ v) U (χ v x)) →
      (∀ g : ∀ v, SchwartzBruhat (G v), (∀ v, g v ∈ kpRegularTestSpace (T v) (D v) (η v)) →
        HasSum (fun i => kpFibreTerm χ d t a g (some i)) (kpFibreTerm χ d t a g none)) →
      ∀ f : ∀ v, SchwartzBruhat (G v), (∀ v, IsAntiGenuine (inl (T v)) (η v) (f v)) →
        HasSum (fun i => kpFibreTerm χ d t a f (some i)) (kpFibreTerm χ d t a f none) := by
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (L v) (r + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, CharZero (L v) := fun _ => charZero_of_injective_algebraMap (algebraMap K _).injective
  intro μ hμ χ d t a hlevel hreg f hf
  have step (S : Finset V) : ∃ g : ∀ v, SchwartzBruhat (G v),
      (∀ v, IsAntiGenuine (inl (T v)) (η v) (g v)) ∧
      (∀ v ∈ S, g v ∈ kpRegularTestSpace (T v) (D v) (η v)) ∧
      kpFibreTerm χ d t a g = kpFibreTerm χ d t a f := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f, hf, by simp, rfl⟩
    | @insert v S hv ih =>
      obtain ⟨g, hag, hg, he⟩ := ih
      obtain ⟨U, hU⟩ := hlevel g hag v
      let I := {x : Option ι | d x = t ∧ a x ≠ 0 ∧ ∀ w, w ≠ v → χ w x (g w) ≠ 0}
      have hI (x : I) := hU x.val x.property.1 x.property.2.1 x.property.2.2
      have := localSplit_secondCountableTopology (T v) (D v)
      have : (μ v).IsMulRightInvariant :=
        Haar.isMulRightInvariant_of_modularCharacter_eq_one
          (kpCover_modularCharacter (T v) (D v) (kpFinitePlace_natCast_ne_zero v.val)) (μ v)
      have hcompact : IsCompact (Function.support (g v)) := by
        rw [← SchwartzBruhat.tsupport_eq_support]
        exact (g v).hasCompactSupport
      have hfinite := kpCompactTraceSpan.{0} (T v) (D v) (kpFinitePlace_natCast_ne_zero v.val)
        (kpFinitePlace_rootsOfUnity_pow v.val) (μ v) U _ hcompact
      obtain ⟨k, hk, hkg⟩ := kpRegularInterpolation_of_finiteSpan (T v) (D v) (η v)
        (fun x : I => χ v x.val) (g v) (hag v) (hfinite.span (μ v) _ hI) (fun x =>
          KPCharacterOrZero.tendsto hcoeff (D v) (μ v) _ ((hI x).orZero (μ v)) (g v))
      refine ⟨Function.update g v k, ?_, ?_, (kpFibreTerm_update χ d t a g v k
        (fun x hx ha hw => hkg ⟨x, hx, ha, hw⟩)).trans he⟩
      · intro w
        by_cases hw : w = v
        · subst w
          rw [Function.update_self]
          exact hk.1.1
        rw [Function.update_of_ne hw]
        exact hag w
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · rw [Function.update_self]
          exact hk.1
        rw [Function.update_of_ne (show w ≠ v from fun h => hv (h ▸ hw))]
        exact hg w hw
  obtain ⟨g, _, hg, he⟩ := step Finset.univ
  rw [← he]
  exact hreg g (fun v => hg v (Finset.mem_univ v))

end Langlands.KazhdanPatterson
