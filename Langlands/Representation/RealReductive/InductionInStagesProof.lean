import Langlands.Representation.RealReductive.InductionInStagesSections
import Langlands.Representation.RealReductive.ParabolicRefinementEquivalence
import Langlands.Representation.RealReductive.InductionInStagesStatement

/-!
# Induction in stages

For a parabolic pair `P = M_P A_P N_P` of `G` and a parabolic pair `Q = M_Q A_Q N_Q` of the zero
Levi `M_P`, normalized induction through `P` of the representation of `M_P` induced from `Q` is
isometrically isomorphic, as a representation of `G`, to normalized induction from the refinement
`P' = M_Q (A_Q A_P) (N_Q N_P)` (Knapp 1986, §VII.2, (7.5), printed p. 171).
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

universe u v w

namespace ParabolicPair

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- On a smooth vector `f` of the induced representation of the refinement, the equivalence
`refinementEquivalence` with the iterated induction is the stage section
`g ↦ (m ↦ f(g m))`. -/
theorem refinementEquivalence_embed (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
    (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup) (νQ : Q.ComplexDual)
    (νP : P.ComplexDual)
    (f : (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q νQ νP)) :
    P.refinementEquivalence Q σ νQ νP
        ((P.refinement Q).normalizedInductionEmbed (P.refinementCoefficient Q σ)
          (P.parabolicRefinementParameter Q νQ νP) f) =
      P.normalizedInductionEmbed (Q.normalizedInduction σ νQ) νP (stagesSection σ νQ νP f) := by
  refine (P.refinementIsometry_embed Q σ νQ νP f).trans ?_
  let F := stagesSection σ νQ νP f
  have hΦ : P.IsCompactCovariant (Q.normalizedInduction σ νQ)
      (P.normalizedInductionCompactRestriction (Q.normalizedInduction σ νQ) νP F) :=
    fun k m _ hm => apply_mul_of_mem_normalizedInductionSmooth F.2 k m hm
  let hf := (P.refinement Q).apply_mul_inducing_of_mem_normalizedInductionSmooth
    (P.refinementCoefficient Q σ) (P.parabolicRefinementParameter Q νQ νP) f.2
  let hc := continuous_of_mem_normalizedInductionSmooth f.2
  change P.compactPictureVector νP (P.isCompactCovariant_refinementOuterProfile Q hf hc) =
    P.compactPictureVector νP hΦ
  refine P.compactPictureVector_congr (ContinuousMap.ext fun k => ?_) _ hΦ
  let Fk := levelSection σ νQ νP (k : G) f
  have hΦk : Q.IsCompactCovariant σ (Q.normalizedInductionCompactRestriction σ νQ Fk) :=
    fun k₀ m _ hm => apply_mul_of_mem_normalizedInductionSmooth Fk.2 k₀ m hm
  change Q.compactPictureVector νQ (P.isCompactCovariant_refinementSection Q hf hc (k : G)) =
    Q.compactPictureVector νQ hΦk
  exact Q.compactPictureVector_congr (ContinuousMap.ext fun _ => rfl) _ hΦk

/-- The inverse of `refinementEquivalence` intertwines the actions of `G`. -/
theorem refinementEquivalence_symm_action (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
    (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup) (νQ : Q.ComplexDual)
    (νP : P.ComplexDual) (g : G)
    (x : P.normalizedInductionSpace (Q.normalizedInduction σ νQ) νP) :
    (P.refinementEquivalence Q σ νQ νP).symm
        (P.normalizedInductionRep (Q.normalizedInduction σ νQ) νP g x) =
      (P.refinement Q).normalizedInductionRep (P.refinementCoefficient Q σ)
        (P.parabolicRefinementParameter Q νQ νP) g
          ((P.refinementEquivalence Q σ νQ νP).symm x) := by
  apply (P.refinementEquivalence Q σ νQ νP).injective
  have h := P.refinementEquivalence_intertwines Q σ νQ νP g
    ((P.refinementEquivalence Q σ νQ νP).symm x)
  rw [LinearIsometryEquiv.apply_symm_apply] at h
  exact ((P.refinementEquivalence Q σ νQ νP).apply_symm_apply _).trans h.symm

/-- The inverse of `refinementEquivalence` sends the stage section of a smooth vector `f` back
to `f`. -/
theorem refinementEquivalence_symm_embed (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
    (σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup) (νQ : Q.ComplexDual)
    (νP : P.ComplexDual)
    (f : (P.refinement Q).normalizedInductionSmooth (P.refinementCoefficient Q σ)
      (P.parabolicRefinementParameter Q νQ νP)) :
    (P.refinementEquivalence Q σ νQ νP).symm
        (P.normalizedInductionEmbed (Q.normalizedInduction σ νQ) νP (stagesSection σ νQ νP f)) =
      (P.refinement Q).normalizedInductionEmbed (P.refinementCoefficient Q σ)
        (P.parabolicRefinementParameter Q νQ νP) f :=
  (congrArg (P.refinementEquivalence Q σ νQ νP).symm
    (P.refinementEquivalence_embed Q σ νQ νP f).symm).trans
    ((P.refinementEquivalence Q σ νQ νP).symm_apply_apply _)

/-- **Induction in stages** (Knapp 1986, §VII.2, (7.5)). -/
theorem hasParabolicInductionInStages (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi) :
    HasParabolicInductionInStages.{u, v, w} P Q := by
  refine ⟨P.refinement Q, P.refinementSplitEquiv Q, P.refinementZeroLeviEquiv Q,
    fun X Y => P.coe_refinementSplitEquiv Q X Y, fun m => P.coe_refinementZeroLeviEquiv Q m,
    P.refinement_splitSubgroup Q, P.refinement_nilradicalSubgroup Q, fun X => ?_, fun Y => ?_,
    fun σ νQ νP _ => ?_⟩
  · rw [P.rho_refinement Q X 0, map_zero, add_zero]
  · rw [P.rho_refinement Q 0 Y, map_zero, zero_add]
  refine ⟨P.refinementCoefficient Q σ, P.parabolicRefinementParameter Q νQ νP,
    LinearIsometryEquiv.refl ℂ σ.Space, fun m x => rfl,
    fun X Y => P.parabolicRefinementParameter_apply Q νQ νP X Y, ?_⟩
  refine ⟨(P.refinementEquivalence Q σ νQ νP).symm, fun g x => ?_, fun f =>
    ⟨stagesSection σ νQ νP f, ?_, fun g => ⟨levelSection σ νQ νP g f, rfl, fun m => rfl⟩⟩⟩
  · exact P.refinementEquivalence_symm_action Q σ νQ νP g x
  · exact P.refinementEquivalence_symm_embed Q σ νQ νP f

end ParabolicPair

/-- **Induction in stages** for every linear real reductive group. -/
theorem inductionInStagesStatement : InductionInStagesStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P Q
  exact P.hasParabolicInductionInStages Q

end Langlands.RealReductive
