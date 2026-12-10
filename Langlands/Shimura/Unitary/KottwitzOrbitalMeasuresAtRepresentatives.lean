import Langlands.BaseChange.TwistedOrbitalConjugation
import Langlands.Shimura.Unitary.KottwitzStableOrbitalMatching

/-! # Compatible orbital measures prescribed at conjugacy representatives -/

noncomputable section

open MeasureTheory
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzLocal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {θ : G →* G} {X : Set G}
  {μ : Measure G} (r : ConjugacyRepresentatives θ X)

/-- Compatible measures prescribed at one representative per twisted class
extend to a family on the specified set, with the original measures at every
representative. -/
abbrev OrbitalMeasuresAtRepresentativesStatement : Prop :=
  ∀ [μ.IsMulLeftInvariant]
    (m : ∀ i, Measure (twistedCentralizer θ (r.rep i : G)))
    (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer θ (r.rep i : G))))
    (_ : ∀ i, (m i).IsHaarMeasure) (hr : ∀ i, (m i).IsMulRightInvariant),
    (∀ i, letI := hr i; IsCompatible (twistedCentralizer θ (r.rep i : G)) μ (m i) (ν i)) →
    ∃ o : RegularOrbitalMeasures θ μ X,
      (∀ i, o.centralizer (r.rep i) = m i) ∧ ∀ i, o.quotient (r.rep i) = ν i

theorem orbitalMeasuresAtRepresentatives :
    OrbitalMeasuresAtRepresentativesStatement (μ := μ) r := by
  classical
  intro _ m ν hm hr hν
  have hdata (y : X) :
      ∃ (m' : Measure (twistedCentralizer θ (y : G)))
        (ν' : Measure (LeftQuotient (twistedCentralizer θ (y : G)))),
        m'.IsHaarMeasure ∧ ∃ hr' : m'.IsMulRightInvariant,
          (letI := hr'; IsCompatible (twistedCentralizer θ (y : G)) μ m' ν') ∧
          ∀ i, r.rep i = y → HEq m' (m i) ∧ HEq ν' (ν i) := by
    by_cases h : ∃ i, r.rep i = y
    · obtain ⟨i, rfl⟩ := h
      refine ⟨m i, ν i, hm i, hr i, hν i, fun j hj => ?_⟩
      have hji : j = i := r.distinct j i (by
        rw [hj]
        exact ⟨1, Subgroup.mem_top _, by simp⟩)
      subst j
      exact ⟨HEq.rfl, HEq.rfl⟩
    · obtain ⟨i, g, _, hg⟩ := r.covers y
      let e := twistedCentralizerConj θ (r.rep i : G) g
      let q := twistedOrbitQuotientConj θ (r.rep i : G) g
      let : (m i).IsHaarMeasure := hm i
      let : (m i).IsMulRightInvariant := hr i
      have he := e.isHaarMeasure_map (m i)
      have hr' := isMulRightInvariant_map e (m i)
      let := hr'
      have hc := isCompatible_map_twistedConj θ (r.rep i : G) g (m i) ((m i).map e)
        μ rfl (ν i) (hν i)
      have hy : twistedConj θ g (r.rep i : G) = y.val := hg
      let P (a : G) : Prop :=
        ∃ (m' : Measure (twistedCentralizer θ a))
          (ν' : Measure (LeftQuotient (twistedCentralizer θ a))),
          m'.IsHaarMeasure ∧ ∃ hr' : m'.IsMulRightInvariant,
            letI := hr'; IsCompatible (twistedCentralizer θ a) μ m' ν'
      have htransport : P (twistedConj θ g (r.rep i : G)) :=
        ⟨(m i).map e, (ν i).map q, he, hr', hc⟩
      obtain ⟨m', ν', hh', hr'', hc'⟩ := Eq.mp (congrArg P hy) htransport
      exact ⟨m', ν', hh', hr'', hc', fun j hj => (h ⟨j, hj⟩).elim⟩
  choose m' ν' hh hr' hc h using hdata
  exact ⟨⟨m', ν', hh, hr', hc⟩,
    fun i => eq_of_heq (h (r.rep i) i rfl).1,
    fun i => eq_of_heq (h (r.rep i) i rfl).2⟩

end Langlands.Shimura.KottwitzLocal
