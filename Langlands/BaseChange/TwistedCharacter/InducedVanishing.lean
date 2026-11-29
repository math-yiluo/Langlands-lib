import Langlands.BaseChange.TwistedCharacterSeparation
import Langlands.BaseChange.TwistedPaleyWiener
import Langlands.Representation.Hecke.FiniteSampling
import Langlands.Representation.Induction.FixedVectorModel
import Langlands.Representation.Induction.FiniteProductTensorBijectiveProof

/-! # Twisted trace vanishing for compact-quotient smooth induction -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis Induction MeasureTheory

universe uG uM uX

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {M : Type uM} [Group M] {X : Type uX} [AddCommGroup X] [Module ℂ X]

set_option maxHeartbeats 1000000 in
/-- The twisted trace of smooth induction vanishes if the test function vanishes on
all twisted conjugates of the inducing subgroup. -/
theorem twistedDistribution_smoothInduced_eq_zero_of_vanishes_on_twistedConjugates
    (μ : Measure G) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    (θ : MulAut G) (hθ : Continuous θ) (hθ' : Continuous θ.symm)
    {d : ℕ} (hd : 0 < d) (hθd : θ ^ d = 1)
    (P : Subgroup G) [CompactSpace (LeftQuotient P)]
    (hP : ∀ g, θ g ∈ P ↔ g ∈ P) (p : P →* M) (θM : MulAut M)
    (hp : ∀ y : P, p ⟨θ y, (hP y).2 y.2⟩ = θM (p y))
    (Ξ : Representation ℂ M X) (B : Ξ.Equiv (Ξ.comp θM.toMonoidHom))
    (hI : IsAdmissible (smoothInduced P (Ξ.comp p))) (f : SchwartzBruhat G)
    (hvan : ∀ (x : G) (y : P), f (x⁻¹ * (y : G) * θ x) = 0) :
    twistedDistribution μ _ hI
      (inducedTwistedIntertwiner θ hθ hθ' P hP p θM hp Ξ B).toLinearMap f = 0 := by
  classical
  obtain ⟨K₀, _, hK₀, hf₀⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} ⊤
  obtain ⟨K, hK, hKK₀, hθK⟩ := exists_invariantCompactOpen_le θ hθ hd hθd K₀ hK₀
  have hf : f ∈ Hecke.TestFunction.biInvariant K.toSubgroup K.toSubgroup :=
    Hecke.TestFunction.biInvariant_antitone hKK₀ hKK₀ (hf₀ f (Finset.mem_singleton_self f))
  obtain ⟨t, hcover, hdistinct⟩ := exists_finset_doubleCoset_representatives P K
  let ρ := Ξ.comp p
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
  let A := inducedTwistedIntertwiner θ hθ hθ' P hP p θM hp Ξ B
  let Aₖ := fixedVectorsTwistEquiv hθK A
  let T : Module.End ℂ E := (Hecke.integratedActionToFixed μ (smoothInduced P ρ) hI.1 hf).comp
    (E.subtype.comp Aₖ.toLinearMap)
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
    have hw : A s.val ∈ E := (Aₖ s).property
    rw [Hecke.fixedLevelActionSamples_action μ K f hf.2 _ hI.1 _ hw, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul]
    let g := samples.points j
    change samples.coefficients j • eval P ρ (A s.val) ((i : G) * g) = 0
    rw [eval_inducedTwistedIntertwiner]
    by_cases hz : eval P ρ s.val (θ.symm ((i : G) * g)) = 0
    · rw [hz, map_zero, smul_zero]
    · obtain ⟨k, hk, he⟩ :=
        compactDoubleCosetSection_support_subset P ρ K hK i v.val v.property
          ⟨θ.symm ((i : G) * g), hz, rfl⟩
      let a := θ.symm ((i : G) * g) * ((i : G) * k)⁻¹
      have ha : a ∈ P := QuotientGroup.rightRel_apply.mp (Quotient.exact he)
      have hx : θ.symm ((i : G) * g) = a * ((i : G) * k) := by
        dsimp only [a]
        group
      have hx' := congrArg θ hx
      simp only [MulEquiv.apply_symm_apply, map_mul] at hx'
      have hg : g = (i : G)⁻¹ * θ a * θ (i : G) * θ k := by
        calc
          g = (i : G)⁻¹ * ((i : G) * g) := by group
          _ = _ := by rw [hx']; simp only [mul_assoc]
      have hfg : f g = 0 := by
        rw [hg]
        exact (hf.2 ⟨θ k, (hθK k).2 hk⟩ ((i : G)⁻¹ * θ a * θ (i : G))).trans
          (hvan i ⟨θ a, (hP a).2 ha⟩)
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
  have hrange : ((Hecke.integratedAction μ (smoothInduced P ρ) hI.1 f).comp A.toLinearMap).range
      ≤ E := by
    rintro _ ⟨v, rfl⟩
    exact Hecke.integratedAction_mem_fixedVectors μ _ hI.1 hf (A v)
  change twistedDistribution μ _ hI A.toLinearMap f = 0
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
