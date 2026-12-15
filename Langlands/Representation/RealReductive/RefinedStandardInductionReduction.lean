import Langlands.Representation.RealReductive.CuspidalStagesConstruction
import Langlands.Representation.RealReductive.CuspidalStagesFineRefinement
import Langlands.Representation.RealReductive.CuspidalStagesSubrepresentation
import Langlands.Representation.RealReductive.CuspidalUniquenessReduction
import Langlands.Representation.RealReductive.VoganCuspidalComparisonStatement

/-! # From the cuspidal comparison and imaginary disjointness to refined standard induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Choose an orthogonal decomposition of the intermediate induction on the full
Levi into tempered irreducible representations with trivial split action. -/
def CuspidalInductionStages.temperedSummands {P : ParabolicPair R}
    {δ : HilbertRepresentation.{v,max v w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    (d : CuspidalInductionStages P δ ν) (hR : R.IsConnectedRealPoints)
    (hδ : IsVoganCuspidalRepresentation P δ) : CuspidalInductionSummands d :=
  Classical.choice (d.nonempty_summands hR hδ)

/-- The comparison on canonical modules supplies the model identifications. Fine
constituents suffice for the fine presentations and imaginary disjointness
suffices for uniqueness, even at arbitrary complex exponents. -/
theorem refinedStandardInduction_of_comparison
    (hc : VoganCuspidalComparisonStatement.{u,v,w} R)
    (hf : DiscreteSeriesInductionFineConstituentsStatement.{u,v,max v w})
    (hd : ImaginaryCuspidalDisjointnessStatement.{u,v,w} R) :
    RefinedStandardInductionStatement.{u,v,w} R := by
  intro hR
  constructor
  · intro P δ ν hδ
    refine ⟨⟨P.cuspidalStages ν δ⟩, ?_⟩
    intro d
    let S := d.temperedSummands hR hδ
    refine ⟨S, fun i => S.unique_subrepresentation i (connectedRealPointsInnerType A G R hR),
      d.inStages_equivalent, S.exists_induced_embeddings, ?_,
      fun i => S.exists_fine_of_constituents i hf hR hδ⟩
    intro γ hγ
    exact ⟨S.count, _, _, Equiv.refl _, hc hR P δ ν hδ d S γ hγ,
      isHarishChandraModel_hilbertPairModule R _,
      fun i => isHarishChandraModel_hilbertPairModule R (S.induce i)⟩
  · intro P P' δ δ' ν ν' hδ hδ' d d' S S' i j τ ht h h'
    exact S.conjugate_of_imaginary_disjointness S' i j hd hR hδ hδ' ht h h'

end Langlands.RealReductive
