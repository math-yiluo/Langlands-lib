import Langlands.Covering.KazhdanPatterson.KPRankTwoMatchingReductionStatement
import Langlands.Covering.KazhdanPatterson.KPWeightedOccurrence

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Automorphic NumberField
open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Langlands.HarmonicAnalysis MeasureTheory.Measure

private theorem singletonComparison {W F : Type} {p : F → Unit → ℂ} {q : F → ℂ}
    (h : ∀ f, p f () = q f) : KPWeightedSphericalComparison W Unit F p q := by
  let χ : Option Unit → ∀ _ : W, ℂ →ₐ[ℂ] ℂ := fun _ _ => AlgHom.id ℂ ℂ
  let e : Option Unit ≃ {j // ∀ w, χ j w = χ none w} :=
    ⟨fun j => ⟨j, fun _ => rfl⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  let c : F → Option Unit → ℂ := fun f j => j.elim (-(q f)) (p f)
  refine ⟨Option Unit, fun _ => ℂ, fun _ => inferInstance, fun _ => inferInstance, χ, c,
    none, e, 1, one_ne_zero, rfl, fun f => by simp [c], fun f i => by simp [e, c],
    fun _ x => ⟨‖x‖, fun _ => le_rfl⟩, fun _ x => ⟨starRingEnd ℂ x, fun _ => rfl⟩, ?_⟩
  intro f T a
  convert hasSum_fintype (fun j => c f j * ∏ w ∈ T, χ j w (a w)) using 1
  simp [Fintype.sum_option, c, χ, h]

set_option maxHeartbeats 6000000 in
/-- Apply matching at the finite places, find one equivalent tuple despite
the varying complex coefficients, and use its two opposite trace terms. -/
theorem kpRankTwoMatchingReduction : KPRankTwoMatchingReductionStatement := by
  classical
  intro hloc hglob K _ _ _ n _ hn hζ hc ρ J hJ s hs hcoeff hTor _ _ hopen hπ
    ε hε e he heK ν hν hne hfin S hsplit hsph hmetic
  obtain ⟨V₀, hV₀⟩ := hglob K n hn hζ hc ρ J hJ s hs hcoeff hTor hopen hπ ε hε e he heK
    ν hν hne hfin S hsplit hsph hmetic
  refine ⟨V₀, ?_⟩
  intro V hV G W _ _ τ D Wt _ _ τt hl
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    let F := (HeightOneSpectrum.adicAbv K v.1).Completion
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  let L := fun v : V => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.1).Completion
  have : ∀ v, T2Space (L v) := fun _ => LocalFieldTopology.generalLinear_t2Space _ 2
  have : ∀ v, LocallyCompactSpace (L v) := fun _ => LocalFieldTopology.generalLinear_locallyCompactSpace _ 2
  have : ∀ v, TotallyDisconnectedSpace (L v) := fun _ => LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ 2
  let : ∀ v, MeasurableSpace (L v) := fun _ => borel _
  have : ∀ v, BorelSpace (L v) := fun _ => ⟨rfl⟩
  intro μ hμ ht
  have hτ (v : V) : IsAdmissible (τ v) := ((hl v).2.2.2.2.2.choose_spec).choose
  obtain ⟨m, hm, ι, X, U, aU, mU, π, hA, hX, a, b, hb, hsum⟩ :=
    hV₀ V hV W τ D hτ (fun v => ⟨(hl v).2.2.2.2.1, (hl v).1, (hl v).2.1⟩) μ
  let _ := hm
  let _ := aU
  let _ := mU
  have : ∀ v : V, CharZero (HeightOneSpectrum.adicAbv K v.1).Completion := fun _ =>
    charZero_of_injective_algebraMap (algebraMap K _).injective
  choose d hd hmatch using fun v : V => by
    have transfer := hloc (HeightOneSpectrum.adicAbv K v.1).Completion n hn
      (primitiveRoots_finitePlaceCompletion_nonempty hζ v.1) (kpFinitePlace_natCast_ne_zero v.1)
      (kpFinitePlace_rootsOfUnity_pow v.1) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1)
      rfl (hc (.inl v.1)) (kpFinitePlaceKernelCharacter hζ v.1 ρ)
      (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v.1 ρ hcoeff)
      (D v) (kpFinitePlaceCoefficientCharacter hζ v.1 ε hε) (W v) (Wt v) (τ v) (τt v)
      (hl v).2.2
    exact @transfer (m v) (hm v) (μ v) (hμ v) (hτ v) (ht v)
  have heq (ft : ∀ v, SchwartzBruhat (G v)) :
      HasSum (fun i => a i * ∏ v, Character.distribution (μ v) (π i v) (hA i v) (ft v))
        ((b * ∏ v, d v) * ∏ v, Character.distribution (μ v) (τt v) (ht v) (ft v)) := by
    choose f hf hf' using fun v => hmatch v (ft v)
    have heq := hsum f ft hf
    simp only [hf', Finset.prod_mul_distrib, ← mul_assoc] at heq
    exact heq
  let j := fun v : V => kpFinitePlaceTwistedAdelicEmbedding hζ v.1 0 hc ρ hJ s hs
  let R : ∀ v, Representation ℂ (G v) (Lp ℂ 2 ν) := fun v => (kpL2RightAction ν hν).comp (j v)
  obtain ⟨i, hi⟩ := WeightedTrace.productOccurrence μ τt ht π hA (fun v => (hl v).2.2.1)
    (fun i v => ((hX i).2.2 v).2) R
    (fun v g x y => (kpL2RightTranslate ν hν (j v g)).inner_map_map x y)
    (fun i v => by
      obtain ⟨T, hT, hne⟩ := ((hX i).2.2 v).1.1
      exact ⟨T, hne, hT.2⟩)
    a _ (mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun v _ => hd v)) heq
  refine ⟨Unit, fun _ => X i, fun _ => U i, fun _ => aU i, fun _ => mU i,
    fun _ => π i, fun _ => hA i, fun _ => hX i, singletonComparison ?_⟩
  intro f
  refine Finset.prod_congr rfl fun v _ => ?_
  obtain ⟨φ⟩ := hi v
  rw [Character.distribution_eq_of_equivariant (μ v) (π i v) (hA i v) (τt v) (ht v)
    φ.toLinearEquiv (fun g x => LinearMap.congr_fun (φ.isIntertwining' g) x)]

end Langlands.KazhdanPatterson
