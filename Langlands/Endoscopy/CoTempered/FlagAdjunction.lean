import Langlands.Endoscopy.CoTempered.FlagCell
import Langlands.Representation.Jacquet.OpenSecondAdjunction
import Langlands.Representation.Plancherel.ActualCommonLeviV3Statement
import Langlands.Representation.Aubert.General.DynamicOppositeHaarReciprocity
import Langlands.GroupScheme.Dynamic.LeviAdjointDeterminantReciprocityProof
import Langlands.BruhatTits.Parabolic.QuotientCompactProof

/-! # Second adjointness on the coarse rational flag -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
open GenericIntertwining Aubert.General Aubert.General.RationalPointFamily
open BruhatTits.DynamicUnipotentContainment
universe u v
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  (hG : IsConnectedReductive G)
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)

local notation "T₀" => Over.mk (𝟙 (Spec (CommRingCat.of F)))

/-- Use the actual subgroup of points for the Levi as well as both radicals. -/
def pointFlag (hG : IsConnectedReductive G) (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    Parabolic (rationalPoints G) := by
  have := hG.isSeparated
  exact ⟨_,_,_,dynamic_isSemidirectDecomposition χ (T₀),isClosed_unipotentPoints χ⟩

local notation "Q₀" => pointFlag hG χ
local notation "R₀" => (Dynamic.unipotent (Dynamic.inverseCocharacter χ)).rationalPoints
local notation "P₀" => (Dynamic.parabolic (Dynamic.inverseCocharacter χ)).rationalPoints

omit [Smooth G.X.hom] in
theorem opposite_split : IsSemidirectDecomposition (P₀) (Q₀).M (R₀) := by
  have := hG.isSeparated
  change IsSemidirectDecomposition _ (Dynamic.centralizer χ).rationalPoints _
  rw [← Dynamic.centralizer_inverseCocharacter χ]
  exact dynamic_isSemidirectDecomposition _ (T₀)

omit [Smooth G.X.hom] in
theorem open_pair : OpenDynamic χ (MonoidHom.id (rationalPoints G)) (Q₀).N (Q₀).M (R₀) := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have := hG.isSeparated
  exact ⟨hG, _root_.Topology.IsOpenEmbedding.id, rfl, rfl, rfl,
    fun {x} _ => ⟨x,rfl⟩, fun {x} _ => ⟨x,rfl⟩, fun t _ hm => commute_cocharPoint χ hm t⟩

theorem point_adjunction :
    Nonempty (normalizedInductionFunctor.{u,max u v} (Q₀).split (Q₀).closed ⊣
      jacquetFunctor.{u,max u v} (opposite_split hG χ)
        (isClosed_unipotentPoints (Dynamic.inverseCocharacter χ))) := by
  have := hG.isSeparated
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : CompactSpace (Induction.LeftQuotient (Q₀).P) :=
    (BruhatTits.dynamicParabolicQuotientCompact F G hG χ).2
  refine (open_pair hG χ).secondAdjunction (Q₀).split (opposite_split hG χ)
    (isClosed_dynamic_parabolic F G χ) (Q₀).closed (isClosed_unipotentPoints _)
    (continuous_dynamic_projection F G χ) ?_ ?_ ?_
  · exact rationalReductiveUnimodularity F G hG standardCocharacter
  · exact Plancherel.ActualCommonLeviV3.common_modularCharacter χ hG χ rfl
  · exact dynamicOppositeHaarReciprocity_of_leviAdjoint Dynamic.leviAdjointDeterminantReciprocity
      hG χ _ _ _ rfl rfl rfl _ _ _ _

variable {b : ℕ+} {k N : ℕ} {labels : Fin N → Coordinate b k}
  {ρ : MatrixRepresentation G (Fin N)} {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}
  (B : FlagTorus a j labels ρ) (e : Fin k → ℝ)

omit [IsAffineHom G.X.hom] [Smooth G.X.hom] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] in
theorem coarse_inverse : Dynamic.inverseCocharacter (B.scale e 1 0) = B.scale e (-1) 0 := by
  have hg : B.grading e (-1) 0 = -B.grading e 1 0 := by
    unfold grading
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases i <;> simp [FlagRanks.linearValues]
  rw [scale, scale, hg]
  exact (groupHom_neg_comp_eq_oppositeCocharacter (a ≫ j) (B.grading e 1 0)).symm

/-- The actual parabolic for the standard module, on the same coarse
exponents as the open cell. -/
def coarseFlag (B : FlagTorus a j labels ρ) (hG : IsConnectedReductive G) (e : Fin k → ℝ) :=
  pointFlag hG (B.scale e 1 0)

theorem coarse_adjunction : ∃ (P' : Subgroup (rationalPoints G))
    (op : IsSemidirectDecomposition P' (B.coarseFlag hG e).M (B.coarseOpposite e))
    (h : IsClosed (B.coarseOpposite e : Set (rationalPoints G))),
    Nonempty (normalizedInductionFunctor.{u,max u v} (B.coarseFlag hG e).split (B.coarseFlag hG e).closed ⊣
      jacquetFunctor.{u,max u v} op h) := by
  unfold coarseOpposite
  rw [← B.coarse_inverse]
  exact ⟨_, opposite_split hG _, isClosed_unipotentPoints _, point_adjunction.{u,v} hG _⟩

end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed.FlagTorus
