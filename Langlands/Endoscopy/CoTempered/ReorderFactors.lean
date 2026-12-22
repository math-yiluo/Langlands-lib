import Langlands.Endoscopy.CoTempered.SeriesCharacter
import Langlands.Endoscopy.ECR.CharacterFactors
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Endoscopy.CoTempered.SortedCharts
import Langlands.Representation.Character.FiniteExpansion
import Langlands.Representation.Smooth.FiniteLengthGrothendieckFunctor

/-! # Specializing the reordering of the upper mixed series -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
open Filter MeasureTheory ECR.OccurrenceTest GenericIntertwining Aubert.General
open scoped _root_.Topology

universe u g r i o
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {U : UpperSeries.{g,r} b k K} {e : Fin k → ℝ}

/-- The two orders give equivalent inductions arbitrarily near the marked point
in the full exponent space. -/
def GenericReordering (U : UpperSeries.{g,r} b k K) (e : Fin k → ℝ) : Prop :=
  ∃ᶠ p in 𝓝 (exponents b e 0), Nonempty ((U.P₂.induced p).act.Equiv (U.P₁.induced p).act)

variable [T2Space G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The actual source may be in a different model of the sorted induction.
It suffices to check finite length in either order. -/
theorem Presentations.reorderFactors (R : U.Presentations e) (he : U.GenericReordering e)
    {A : SmoothRep.{0,g,max g r} ℂ G}
    (E : A.representation.Equiv (U.P₂.induced (exponents b e 0)).act)
    (hf : A.HasFiniteLength ∨ (U.P₁.smooth (exponents b e 0)).HasFiniteLength) :
    HaveSameJordanHolderFactors A.obj (U.P₁.smooth (exponents b e 0)).obj := by
  let z := exponents b e 0
  let μ : Measure G := Measure.haar
  have hb := fun t => U.P₁.admissible 0 t U.admOne
  obtain ⟨p, ⟨i⟩⟩ := Filter.Frequently.exists he
  have hc := U.P₂.admissible p z (isAdmissible_of_equiv i.symm (hb p))
  have ha : A.IsAdmissible := isAdmissible_of_equiv E.symm hc
  have ht : Tendsto id (𝓝 z) (𝓝 z) := tendsto_id
  let B := U.P₁.smooth z
  have hB : B.IsAdmissible := hb z
  have eq : Character.distribution μ A.representation ha =
      Character.distribution μ B.representation hB := by
    ext f
    rw [Character.distribution_eq_of_equiv μ ha hc E]
    refine tendsto_nhds_unique_of_frequently_eq
      (U.P₂.characterLimit μ (R.a.entire.twistLimit ht) hc f)
      (U.P₁.characterLimit μ (R.b₁.entire.twistLimit ht) (hb z) f) ?_
    exact Filter.Frequently.mono he fun t i => DFunLike.congr_fun
      (Character.distribution_eq_of_equiv μ (U.P₂.admissible z t hc) (hb t) i.some) f
  rcases hf with fa | fb
  · exact factors_of_distribution μ ha hB fa (Character.finiteLength_of_distribution_eq μ ha hB fa eq) eq
  · exact factors_of_distribution μ ha hB (Character.finiteLength_of_distribution_eq μ hB ha fb eq.symm) fb eq

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- Use induction in stages to express the matching directly on the coarse
sorted model and the first reordered column. -/
theorem Presentations.sortedFactors {X : StarData.{u,g,max g r,i,o}}
    [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {L : OpenSubgroup X.G} {V : UpperSeries.{g,max g r} b k L}
    (R : V.Presentations e) (he : V.GenericReordering e)
    {A : SortedModel X} {Q : Parabolic X.G} {C : A.Refined Q}
    (Z : SortedModel.Refined.Charts C (V.P₂.onLine e) V.w₂)
    (fa : (SmoothRep.of A.P₂.act (Induction.smoothInduced_smooth _ _)).HasFiniteLength) :
    HaveSameJordanHolderFactors (Rep.of A.P₂.act) (Rep.of ((V.P₁.onLine e).induced 0).act) :=
  R.reorderFactors he (A := SmoothRep.of A.P₂.act (Induction.smoothInduced_smooth _ _))
    (C.source.trans Z.fine.symm) (Or.inl fa)

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 1500000 in
/-- Check length on the fine inducing representation alone when normalized
induction for its parabolic preserves finite length. -/
theorem Presentations.sortedFactorsOfLevi {X : StarData.{u,g,max g r,i,o}}
    [NonarchimedeanGroup X.G] [SecondCountableTopology X.G]
    {L : OpenSubgroup X.G} {V : UpperSeries.{g,max g r} b k L}
    (R : V.Presentations e) (he : V.GenericReordering e)
    {A : SortedModel X} {Q : Parabolic X.G} {C : A.Refined Q}
    (Z : SortedModel.Refined.Charts C (V.P₂.onLine e) V.w₂)
    (hI : SmoothRep.PreservesFiniteLength
      (normalizedInductionFunctor.{g,max g r} C.F.split C.F.closed))
    (hπ : C.π.HasFiniteLength) :
    HaveSameJordanHolderFactors (Rep.of A.P₂.act) (Rep.of ((V.P₁.onLine e).induced 0).act) := by
  apply R.sortedFactors he Z
  exact IsFiniteLength.of_surjective (hI C.π hπ)
    (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ C.source.symm.toIntertwiningMap)
    C.source.symm.surjective

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.UpperSeries
