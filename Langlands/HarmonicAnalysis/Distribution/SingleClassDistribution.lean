import Langlands.HarmonicAnalysis.Distribution.FiniteOrbitSpanning
import Langlands.HarmonicAnalysis.Distribution.TransposeInvariantProof

/-! # Invariant distributions on one closed conjugacy class -/

namespace Langlands.HarmonicAnalysis.Distribution

open ConjAct Set

/-- An invariant distribution determined by restrictions of tests to the class of `x`. -/
def OnConjugacyClass {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (x : G) (D : Distribution G) : Prop :=
  IsConjugationInvariant D ∧ D ∈ supportedOn {y | IsConj x y}

variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] [T2Space G] {x : G} {D E : Distribution G}

theorem OnConjugacyClass.support_eq (hD : OnConjugacyClass x D) (hne : D ≠ 0)
    (hc : IsClosed {y | IsConj x y}) : support D = {y | IsConj x y} := by
  have hsub := support_subset_of_mem_supportedOn hc hD.2
  have hn : (support D).Nonempty := by
    by_contra he
    apply hne
    ext f
    exact mem_supportedOn_support D f (fun y hy => (he ⟨y, hy⟩).elim)
  obtain ⟨z, hz⟩ := hn
  refine hsub.antisymm ?_
  intro y hy
  obtain ⟨a, rfl⟩ := isConj_iff.mp ((IsConj.symm (hsub hz)).trans hy)
  let u := conjugationHomeomorph a
  have hd : D ∈ supportedOn (u ⁻¹' support D) := by
    intro f hf
    rw [← (isConjugationInvariant_iff D).mp hD.1 a⁻¹ f]
    apply mem_supportedOn_support
    intro t ht
    apply hf
    change a * (a⁻¹ * t * (a⁻¹)⁻¹) * a⁻¹ ∈ support D
    simpa [mul_assoc] using ht
  exact support_subset_of_mem_supportedOn ((isClosed_support D).preimage u.continuous) hd hz

/-- Any nonzero invariant distribution on a single closed conjugacy class spans
the space of invariant distributions on that class. -/
theorem OnConjugacyClass.exists_smul [SigmaCompactSpace G]
    (hD : OnConjugacyClass x D) (hne : D ≠ 0) (hc : IsClosed {y | IsConj x y})
    (hE : OnConjugacyClass x E) : ∃ c : ℂ, c • D = E := by
  classical
  let : TopologicalSpace (ConjAct G) := inferInstanceAs (TopologicalSpace G)
  have : NonarchimedeanGroup (ConjAct G) := inferInstanceAs (NonarchimedeanGroup G)
  have : LocallyCompactSpace (ConjAct G) := inferInstanceAs (LocallyCompactSpace G)
  have : SigmaCompactSpace (ConjAct G) := inferInstanceAs (SigmaCompactSpace G)
  have : ContinuousSMul (ConjAct G) G := by
    refine ⟨?_⟩
    have h : Continuous fun q : ConjAct G × G => (ofConjAct q.1 : G) := continuous_fst
    exact (h.mul continuous_snd).mul h.inv
  have horb : MulAction.orbit (ConjAct G) x = {y | IsConj x y} := by
    rw [conjAct_orbit_eq]
    exact Set.ext fun _ => isConj_iff.symm
  have hinv (T : Distribution G) (ht : IsConjugationInvariant T) (g : ConjAct G) :
      pushforward (Homeomorph.smul g) T = T := by
    have he : (Homeomorph.smul g : G ≃ₜ G) = conjugationHomeomorph (ofConjAct g) := by
      ext y
      exact ConjAct.smul_def _ _
    rw [he, ht]
  have h := finiteOrbitDistributionSpanning (ConjAct G) G _ {x} (fun _ => D) hc
    (by simp [horb]) (by
      intro y hy
      obtain rfl := Finset.mem_singleton.mp hy
      rw [horb, hc.closure_eq]
      exact ⟨hD.2, (hD.support_eq hne hc).symm.subset, hinv D hD.1⟩)
    E hE.2 (hinv E hE.1)
  simpa only [Finset.coe_singleton, image_singleton, Submodule.mem_span_singleton] using h

end Langlands.HarmonicAnalysis.Distribution
