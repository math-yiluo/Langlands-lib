import Langlands.BaseChange.TwistedCharacter.CharacterInducedTrace
import Langlands.BaseChange.TwistedCharacter.InducedVanishing

/-! # Character-twisted trace vanishing for compact-quotient smooth induction

Let `P` be a subgroup of `G` with compact `P \ G`, `ρ` a representation of `P` whose smooth
induction is admissible, `χ : G →* ℂˣ` a character with open kernel and `B` a linear
endomorphism of the space of `ρ`. An operator `A` on the induction with
`A(v)(g) = χ(g) • B(v(g))` has twisted trace `tr(Ind(f) ∘ A) = 0` at every Schwartz–Bruhat
function `f` that vanishes on all conjugates `x⁻¹ y x` of elements `y ∈ P`. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis Induction MeasureTheory

universe uG uX

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {X : Type uX} [AddCommGroup X] [Module ℂ X]

set_option maxHeartbeats 1000000 in
/-- The twisted trace of an operator `A(v)(g) = χ(g) • B(v(g))` on compact-quotient smooth
induction vanishes at a test function that vanishes on all conjugates of the inducing
subgroup. -/
theorem twistedDistribution_smoothInduced_eq_zero_of_characterTwist
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (P : Subgroup G) [CompactSpace (LeftQuotient P)]
    (ρ : Representation ℂ P X) (hI : IsAdmissible (smoothInduced P ρ))
    (χ : G →* ℂˣ) (hχ : IsOpen (χ.ker : Set G)) (B : Module.End ℂ X)
    (A : Module.End ℂ (SmoothFunctions P ρ))
    (hA : ∀ v x, eval P ρ (A v) x = (χ x : ℂ) • B (eval P ρ v x))
    (f : SchwartzBruhat G) (hvan : ∀ (x : G) (y : P), f (x⁻¹ * (y : G) * x) = 0) :
    twistedDistribution μ (smoothInduced P ρ) hI A f = 0 := by
  classical
  obtain ⟨K₀, _, hK₀, hf₀⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  let Kχ : OpenSubgroup G := ⟨χ.ker, hχ⟩
  let K : OpenSubgroup G := K₀ ⊓ Kχ
  have hK : IsCompact (K : Set G) := hK₀.inter_right Kχ.isClosed
  have hKK₀ : K ≤ K₀ := inf_le_left
  have hKχ (k : G) (hk : k ∈ K) : χ k = 1 := (Subgroup.mem_inf.mp hk).2
  have hf : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup :=
    Hecke.TestFunction.biInvariant_antitone hKK₀ hKK₀ (hf₀ f (Finset.mem_singleton_self f))
  obtain ⟨t, hcover, hdistinct⟩ := exists_finset_doubleCoset_representatives P K
  let D (i : t) : Type uX := fixedVectors ρ (conjOpenSubgroup P K i).toSubgroup
  let E := fixedVectors (smoothInduced P ρ) K.toSubgroup
  let : Module.Finite ℂ E := hI.2 K
  let e : E ≃ₗ[ℂ] ((i : t) → D i) := fixedEvaluationEquiv P ρ K hK t hcover hdistinct
  let : Module.Finite ℂ ((i : t) → D i) := (Module.Finite.equiv_iff e).mp inferInstance
  let incl (i : t) := LinearMap.single ℂ D i
  let proj (i : t) : ((j : t) → D j) →ₗ[ℂ] D i := LinearMap.proj i
  let (i : t) : Module.Finite ℂ (D i) := Module.Finite.of_injective (incl i) (by
    intro v w h
    simpa only [incl, LinearMap.single_apply, Pi.single_eq_same] using congrFun h i)
  have hpres (v : E) : A v.val ∈ E := by
    intro k'
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change eval P ρ (A v.val) (z * (k' : G)) = eval P ρ (A v.val) z
    rw [hA, hA, eval_mul_of_mem_fixedVectors P ρ K.toSubgroup v.property, map_mul,
      hKχ k' k'.property, mul_one]
  let Aₖ : E →ₗ[ℂ] E := (A.comp E.subtype).codRestrict E hpres
  let T : Module.End ℂ E := (Hecke.integratedActionToFixed μ (smoothInduced P ρ) hI.1 hf).comp
    (E.subtype.comp Aₖ)
  let U := e.conj T
  let samples := Hecke.fixedLevelActionSamples μ K f hf.2
  have hdiag (i : t) (v : D i) : U (Pi.single i v) i = 0 := by
    let s := fixedDoubleCosetSection P ρ K hK i v
    have hs : e.symm (Pi.single i v) = s := by
      apply e.injective
      rw [e.apply_symm_apply]
      funext j
      apply Subtype.ext
      change ((Pi.single i v : (j : t) → D j) j : X) = eval P ρ s.val j
      by_cases hij : j = i
      · subst j
        rw [Pi.single_eq_same]
        exact (fixedDoubleCosetSection_eval_self P ρ K hK i v).symm
      · rw [Pi.single_eq_of_ne hij]
        exact (fixedDoubleCosetSection_eval_of_ne P ρ K hK i v
          (fun he => hij (hdistinct he))).symm
    apply Subtype.ext
    change eval P ρ (T (e.symm (Pi.single i v))).val i = 0
    rw [hs]
    let ev := FiniteProductTensorBijective.evalLinear P ρ (i : G)
    change ev (Hecke.integratedAction μ (smoothInduced P ρ) hI.1 f (A s.val)) = 0
    have hw : A s.val ∈ E := hpres s
    rw [Hecke.fixedLevelActionSamples_action μ K f hf.2 _ hI.1 _ hw, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    let g := samples.points j
    change samples.coefficients j • eval P ρ (A s.val) ((i : G) * g) = 0
    rw [hA]
    by_cases hz : eval P ρ s.val ((i : G) * g) = 0
    · rw [hz, map_zero, smul_zero, smul_zero]
    · obtain ⟨k, hk, he⟩ :=
        compactDoubleCosetSection_support_subset P ρ K hK i v.val v.property
          ⟨(i : G) * g, hz, rfl⟩
      let a := ((i : G) * g) * ((i : G) * k)⁻¹
      have ha : a ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
      have hg : g = (i : G)⁻¹ * a * (i : G) * k := by
        dsimp only [a]
        group
      have hfg : f g = 0 := by
        rw [hg]
        exact (hf.2 ⟨k, hk⟩ ((i : G)⁻¹ * a * (i : G))).trans (hvan i ⟨a, ha⟩)
      have hcoeff : samples.coefficients j = 0 := by
        dsimp only [g, samples, Hecke.fixedLevelActionSamples] at hfg ⊢
        rw [hfg, mul_zero]
      rw [hcoeff, zero_smul]
  have hsum : U = ∑ i, (U.comp (incl i)).comp (proj i) := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.sum_apply, LinearMap.comp_apply]
    rw [← map_sum]
    congr 1
    exact (LinearMap.sum_single_apply D v).symm
  have hrange : ((Hecke.integratedAction μ (smoothInduced P ρ) hI.1 f).comp A).range ≤ E := by
    rintro _ ⟨v, rfl⟩
    exact Hecke.integratedAction_mem_fixedVectors μ _ hI.1 hf (A v)
  rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_subspace _ _ hrange]
  change LinearMap.trace ℂ _ T = 0
  rw [← LinearMap.trace_conj' T e]
  change LinearMap.trace ℂ _ U = 0
  rw [hsum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [LinearMap.trace_comp_comm']
  have hzero : (proj i).comp (U.comp (incl i)) = 0 := by
    apply LinearMap.ext
    exact hdiag i
  rw [hzero, map_zero]

end Langlands.BaseChange
