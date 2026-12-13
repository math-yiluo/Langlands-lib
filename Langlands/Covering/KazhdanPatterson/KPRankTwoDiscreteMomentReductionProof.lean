import Langlands.Covering.KazhdanPatterson.KPRankTwoDiscreteMomentReductionStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteSquareSeparation
import Langlands.Covering.KazhdanPatterson.KPCuspidalFixedNormTraceStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftFromTraces

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.HarmonicAnalysis MeasureTheory.Measure
open Langlands.HarmonicAnalysis.Distribution

set_option maxHeartbeats 1000000 in
/-- The signed comparison on anti-genuine tests gives an unrestricted simple
product trace when the linear index type has at most one element. -/
theorem KPDiscreteSquareComparison.simpleProductTrace
    {P : Type} [Fintype P] {G A : P → Type} [∀ v, Group (G v)] [∀ v, Group (A v)]
    [∀ v, Finite (A v)] [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)]
    (j : ∀ v, A v →* G v) (ε : ∀ v, A v →* ℂˣ)
    {W I L : Type} [Subsingleton L] (i₀ : I)
    {U : I → P → Type} [aU : ∀ i v, AddCommGroup (U i v)] [mU : ∀ i v, Module ℂ (U i v)]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (hi : ∀ i v, (π i v).IsIrreducible)
    (hπg : ∀ i v a x, π i v (j v a) x = (ε v a : ℂ) • x)
    {Y : L → P → Type} [aY : ∀ l v, AddCommGroup (Y l v)] [mY : ∀ l v, Module ℂ (Y l v)]
    (τ : ∀ l v, Representation ℂ (G v) (Y l v)) (ht : ∀ l v, IsAdmissible (τ l v))
    (htg : ∀ l v, (τ l v).IsIrreducible ∧ ∀ a x, τ l v (j v a) x = (ε v a : ℂ) • x)
    (hc : KPDiscreteSquareComparison W I L
      {f : ∀ v, SchwartzBruhat (G v) // ∀ v a x, f v (j v a * x) = (ε v a : ℂ)⁻¹ * f v x}
      (fun f => Sum.elim (fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f.val v))
        (fun l => ∏ v, Character.distribution (μ v) (τ l v) (ht l v) (f.val v)))) :
    HasSimpleProductTrace P G μ I U π hπ := by
  classical
  let _ : ∀ v, Fintype (A v) := fun v => Fintype.ofFinite _
  let F := {f : ∀ v, SchwartzBruhat (G v) // ∀ v a x, f v (j v a * x) = (ε v a : ℂ)⁻¹ * f v x}
  let proj (f : ∀ v, SchwartzBruhat (G v)) : F :=
    ⟨fun v => antiGenuineProjection (j v) (ε v) (f v), fun v a x => by
      simpa only [Units.val_inv_eq_inv_val] using
        isAntiGenuine_antiGenuineProjection (j v) (ε v) (f v) a x⟩
  let X := Sum.elim U Y
  let _ : ∀ k v, AddCommGroup (X k v) := by
    rintro (i|l) v
    · exact aU i v
    · exact aY l v
  let _ : ∀ k v, Module ℂ (X k v) := by
    rintro (i|l) v
    · exact mU i v
    · exact mY l v
  let ρ : ∀ k v, Representation ℂ (G v) (X k v) := by
    rintro (i|l)
    · exact π i
    · exact τ l
  have hρ : ∀ k v, IsAdmissible (ρ k v) := by
    rintro (i|l)
    · exact hπ i
    · exact ht l
  have he (f : ∀ v, SchwartzBruhat (G v)) (k : I ⊕ L) :
      Sum.elim (fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) ((proj f).val v))
        (fun l => ∏ v, Character.distribution (μ v) (τ l v) (ht l v) ((proj f).val v)) k =
        ∏ v, Character.distribution (μ v) (ρ k v) (hρ k v) (f v) := by
    cases k with
    | inl i => exact Finset.prod_congr rfl fun v _ =>
        distribution_antiGenuineProjection (μ v) (π i v) (hπ i v) (j v) (ε v) (hπg i v) (f v)
    | inr l => exact Finset.prod_congr rfl fun v _ =>
        distribution_antiGenuineProjection (μ v) (τ l v) (ht l v) (j v) (ε v) (htg l v).2 (f v)
  obtain ⟨l, hl⟩ := hc.hasSum i₀ fun i => by
    obtain ⟨f, a, hn, ha⟩ := exists_integral_product_test μ ρ hρ (.inl i) (hi i)
    exact ⟨proj f, a, hn, fun k => (he f k).trans (ha k)⟩
  right
  refine ⟨Y l, inferInstance, inferInstance, τ l, ht l, fun v => (htg l v).1, fun f => ?_⟩
  have hs := (hl (proj f)).congr_fun (fun i => (he f (.inl i)).symm)
  rw [he f (.inr l)] at hs
  exact hs

open Filter Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

set_option maxHeartbeats 3000000 in
/-- Finite components and signed spherical moments imply discrete trace comparison. -/
theorem kpRankTwoDiscreteMomentReduction : KPRankTwoDiscreteMomentReductionStatement := by
  classical
  intro hlocal hm K _ _ _ n _ hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hproj ε hε ν hν hn hf
    D σ χ hχ htr central V hV hcV common T hT
  obtain ⟨S, hTS, hS⟩ := hm K n hζ hc ρ J hJ s hs hcoeff hTor hopen hproj ε hε ν hν hn hf
    χ hχ htr V hV hcV T hT
  refine ⟨S, hTS, ?_⟩
  intro packet A hv hA horth hspan G
  choose B hB using fun v : S =>
    exists_kpTwistedFactorSplit hζ (m := 1) 0 hc ρ hJ s hs v.val (hproj (.inl v.val))
  refine ⟨B, hB, ?_⟩
  let _ : ∀ v, TopologicalSpace (G v) := fun v => (B v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (B v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (B v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (B v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.1).Completion 2
    exact (B v).totallyDisconnectedSpace
  let _ : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  let μ : ∀ v, Measure (G v) := fun _ => Measure.haar
  have hμ : ∀ v, (μ v).IsHaarMeasure := fun v => by unfold μ; infer_instance
  choose U aU mU π hπ hp using fun (i : A) (v : S) =>
    hlocal K n hζ 1 0 hc ρ J hJ s hs hcoeff hTor hopen hproj ν hν hf v.val (B v) (hB v)
      i.val (hA i.property).1.2
  let _ := aU
  let _ := mU
  refine ⟨μ, hμ, U, aU, mU, π, hπ, hp, ?_⟩
  obtain ⟨L, hL, Y, aY, mY, τ, ht, htg, hcomp⟩ := hS A hv hA horth hspan B hB μ U π hπ hp
  let _ := aY
  let _ := mY
  have := hL.subsingleton
  exact KPDiscreteSquareComparison.simpleProductTrace μ
    (fun v => inl (kpFinitePlaceTwistedCocycle hζ v.val 0 hc ρ))
    (fun v => (kpFinitePlaceCoefficientCharacter hζ v.val ε hε).val) (I := A) ⟨V, hv⟩ π hπ
    (fun i v => (hp i v).2) (fun i v => kpFinitePlace_genuine_of_isotypic hζ v.val 0 hc ρ hJ s hs hε
      (hA i.property).1 (hp i v).1 (hp i v).2) τ ht htg hcomp

end Langlands.KazhdanPatterson
