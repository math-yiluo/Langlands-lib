import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCutoff
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Extending isolated trace identities from regular tests -/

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

/-- The fixed-norm trace product on an isolated fibre. The right-hand term has
index `none` and the covered summands have indices `some i`. -/
def kpFibreTerm {P ι : Type*} [Fintype P] {E : P → Type} [∀ v, TopologicalSpace (E v)]
    (χ : ∀ v, Option ι → Distribution (E v)) (d : Option ι → ℝ) (t : ℝ)
    (a : Option ι → ℂ) (f : ∀ v, SchwartzBruhat (E v)) (x : Option ι) : ℂ :=
  (if d x = t then ∏ v, χ v x (f v) else 0) * a x

private theorem limit_hasSum {ι : Type*} {b : ℕ → Option ι → ℂ} {c : Option ι → ℂ}
    (h : ∀ m, HasSum (fun i => b m (some i)) (b m none))
    (hl : ∀ x, Tendsto (fun m => b m x) atTop (𝓝 (c x)))
    {B : ι → ℝ} (hB : Summable B) (hb : ∀ᶠ m in atTop, ∀ i, ‖b m (some i)‖ ≤ B i) :
    HasSum (fun i => c (some i)) (c none) := by
  have hs : Summable (fun i => c (some i)) := hB.of_norm_bounded fun i =>
    le_of_tendsto (hl (some i)).norm (hb.mono fun _ hm => hm i)
  have he : Tendsto (fun m => ∑' i, b m (some i)) atTop (𝓝 (∑' i, c (some i))) :=
    tendsto_tsum_of_dominated_convergence hB (fun i => hl (some i)) hb
  simp only [fun m => (h m).tsum_eq] at he
  rw [← tendsto_nhds_unique he (hl none)]
  exact hs.hasSum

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

/-- Finite character range on the nonzero weights suffices even for an
infinite fibre. The replacements need only preserve active traces. -/
theorem kpFibre_hasSum_of_finite_range :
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
      (χ : ∀ v, Option ι → Distribution (G v)), (∀ v x, KPCharacterOrZero (μ v) (χ v x)) →
      ∀ (d : Option ι → ℝ) (t : ℝ) (a : Option ι → ℂ),
      (∀ g : ∀ v, SchwartzBruhat (G v), (∀ v, g v ∈ kpRegularTestSpace (T v) (D v) (η v)) →
        HasSum (fun i => kpFibreTerm χ d t a g (some i)) (kpFibreTerm χ d t a g none)) →
      (∀ v, Set.Finite (χ v '' {x | d x = t ∧ a x ≠ 0})) →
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
  intro μ hμ χ hχ d t a hreg hfin f hf
  let S := {x : Option ι | d x = t ∧ a x ≠ 0}
  have hr (v : V) : (Set.range (fun x : S => χ v x.val)).Finite :=
    (hfin v).subset fun _ ⟨x, hx⟩ => ⟨x.val, x.property, hx⟩
  choose g hg he using fun v => kpFinitePlace_regularReplacement hcoeff (D v) (μ v)
    (fun x : S => χ v x.val) (fun x => hχ v x.val) (hr v) (η v) (f v) (hf v)
  have hfg : kpFibreTerm χ d t a f = kpFibreTerm χ d t a g := by
    funext x
    unfold kpFibreTerm
    by_cases ha : a x = 0
    · simp [ha]
    split
    · rename_i hx
      exact congrArg (· * a x) (Finset.prod_congr rfl fun v _ => (he v ⟨x, hx, ha⟩).symm)
    · rfl
  rw [hfg]
  exact hreg g hg

/-- A summable majorant for the covered terms on sufficiently late cutoffs
also suffices, without any restriction on the number of characters. -/
theorem kpFibre_hasSum_of_dominated :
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
      (χ : ∀ v, Option ι → Distribution (G v)), (∀ v x, KPCharacterOrZero (μ v) (χ v x)) →
      ∀ (d : Option ι → ℝ) (t : ℝ) (a : Option ι → ℂ),
      (∀ g : ∀ v, SchwartzBruhat (G v), (∀ v, g v ∈ kpRegularTestSpace (T v) (D v) (η v)) →
        HasSum (fun i => kpFibreTerm χ d t a g (some i)) (kpFibreTerm χ d t a g none)) →
      ∀ f : ∀ v, SchwartzBruhat (G v), (∀ v, IsAntiGenuine (inl (T v)) (η v) (f v)) →
      ∀ B : ι → ℝ, Summable B →
      (∀ᶠ m in atTop, ∀ i, ‖kpFibreTerm χ d t a
        (fun v => kpRegularTraceCutoff (T v) (D v) m (f v)) (some i)‖ ≤ B i) →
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
  intro μ hμ χ hχ d t a hreg f hf B hB hb
  let g (m : ℕ) (v : V) := kpRegularTraceCutoff (T v) (D v) m (f v)
  refine limit_hasSum (b := fun m => kpFibreTerm χ d t a (g m)) (c := kpFibreTerm χ d t a f)
    (fun m => hreg (g m) fun v => ⟨kpRegularTraceCutoff_antiGenuine (T v) (D v) m (η v) (f v) (hf v),
      kpRegularTraceCutoff_regular (T v) (D v) m (f v)⟩) ?_ hB hb
  intro x
  by_cases hx : d x = t
  · simp only [kpFibreTerm, ite_eq_left hx]
    exact (tendsto_finsetProd _ fun v _ => KPCharacterOrZero.tendsto hcoeff (D v) (μ v)
      (χ v x) (hχ v x) (f v)).mul tendsto_const_nhds
  · simp only [kpFibreTerm, ite_eq_right hx]
    exact tendsto_const_nhds

end Langlands.KazhdanPatterson
