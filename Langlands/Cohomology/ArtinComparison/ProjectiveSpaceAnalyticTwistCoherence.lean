import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicLocalStalk
import Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticTwisting
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherenceClosure
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOne.Converse
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorFiniteness

/-! # Coherence of projective analytic twists -/

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.SheafOfModules.TensorStalkRingedSpace (ringStalk)

namespace Langlands.Cohomology.ArtinComparison

attribute [local implicit_reducible] TopCat.Sheaf

local notation "P" n => complexProjectiveSpace n complexBasePoint

/-- Every integer twist of a coherent holomorphic module on complex projective space is
coherent. -/
def ProjectiveSpaceAnalyticTwistCoherenceStatement : Prop :=
  ∀ (n : ℕ) (d : ℤ) (F : SheafOfModules (complexHolomorphicRings (P n))),
    F.IsCoherent → ((complexProjectiveAnalyticTwist n d).obj F).IsCoherent

set_option backward.isDefEq.respectTransparency false in
/-- The opposite twist gives a tensor inverse, and an invertible module with local scalar
stalks is locally trivial. -/
private theorem twistLine_isLocallyTrivial (n : ℕ) (d : ℤ) :
    Stacks.SheafOfModules.Invertible.IsLocallyTrivial (complexProjectiveAnalyticTwistLine n d) := by
  let X := complexRingedSpace (P n)
  let L : SheafOfModules (structureSheafRing X) := complexProjectiveAnalyticTwistLine n d
  let : ∀ x : X.carrier, IsLocalRing (ringStalk X x) :=
    complexHolomorphicStalk_isLocalRing (Y := P n)
  let : Stacks.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X).property L :=
    (Stacks.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit L).mpr
      ⟨complexProjectiveAnalyticTwistLine n (-d),
        ⟨complexProjectiveAnalyticTwistLineAddIso n d (-d) ≪≫
          (eqToIso (congrArg (complexProjectiveAnalyticTwistLine n) (add_neg_cancel d))) ≪≫
          complexProjectiveAnalyticTwistLineZeroIso n⟩⟩
  exact Stacks.SheafOfModules.Invertible.isLocallyTrivial_of_isInvertible L

set_option backward.isDefEq.respectTransparency false in
/-- On each trivializing open for the twist line, the twisted module is isomorphic to the
restriction of the original coherent module. -/
theorem projectiveSpaceAnalyticTwistCoherence : ProjectiveSpaceAnalyticTwistCoherenceStatement := by
  intro n d F hF
  let L := complexProjectiveAnalyticTwistLine n d
  let M := (complexProjectiveAnalyticTwist n d).obj F
  let O : Sheaf (Opens.grothendieckTopology (complexPoints (P n))) CommRingCat :=
    ⟨(complexHolomorphicSheaf (P n)).presheaf, (complexHolomorphicSheaf (P n)).property⟩
  obtain ⟨I, U, hU, hL⟩ := (twistLine_isLocallyTrivial n d).exists_trivializing_cover
  let e (i : I) : M.over (U i) ≅ F.over (U i) :=
    (Stacks.SheafOfModules.TensorLocalProperties.tensorOverIso O (U i) F L).symm ≪≫
      ((Stacks.SheafOfModules.Tensor.sheafTensor (O.over (U i))).obj (F.over (U i))).mapIso
        (hL i).some ≪≫
      Stacks.SheafOfModules.tensorSheafUnitRightIso (O.over (U i)).obj
        (Stacks.SheafOfModules.Tensor.ringSheaf (O.over (U i))).property (F.over (U i))
  have hC : Stacks.SheafOfModules.IsCoherent F := ⟨hF.isFiniteType, hF.kernel_isFiniteType⟩
  have hM : Stacks.SheafOfModules.IsCoherent M :=
    Stacks.SheafOfModules.isCoherent_of_coversTop_of_mono M U hU (fun _ => F) (fun _ => hC)
      (fun i => by
        let := Stacks.SheafOfModules.isFiniteType_over_of_isFiniteType (U i) (M := F)
        exact Stacks.SheafOfModules.isFiniteType_of_iso (e i).symm)
      (fun i => (e i).hom) (fun i => inferInstance)
  exact ⟨hM.isFiniteType, hM.kernel_isFiniteType⟩

end Langlands.Cohomology.ArtinComparison
