import Langlands.Representation.RealReductive.CayleyCommonParameter
import Langlands.Representation.RealReductive.InnerOrbitalExtension

/-! # Wall induction on connected groups of inner type -/
set_option autoImplicit false
set_option Elab.async false
noncomputable section
namespace Langlands.RealReductive.RealReductiveGroup
open InnerOrbital Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal RealCartanRootTriple.wallLeviExtension_normal
set_option backward.isDefEq.respectTransparency false
open RealReductiveGroup RealCartanRootTriple Langlands.Archimedean
open private levi replay substConstants from Langlands.Representation.RealReductive.InnerOrbitalExtension
open Lean Meta Elab Tactic
universe u v w i k l

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- The centralizer density argument in the image works independently of the hull. -/
private theorem leviOfDense (P : ParabolicPair R) (_ : HullTorusCentralizerStatement.{u,v})
    (hR : DenseInner R) : DenseInner P.leviGroup := levi P hR

/-- The pair of wall identities at a compact-regular parameter. The first
starts with a signed limit coefficient. The second takes a signed extension
of an inner sum on the identity component of the zero Levi. -/
def HasWallDoubling (R : RealReductiveGroup A G) [ConnectedSpace G] : Prop :=
  ∀ {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    (C : R.RealCartanRootTriple h α) (hh : R.IsThetaStableCartan h)
    (ht : R.IsCompactCartan (C.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
    (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {S : Finset (C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ)}
    {lam : C.inverseCayleyCartan hh.1 →ₗ[ℝ] ℂ},
    R.IsRealCartanRoot h α → R.IsCompactRegularWall S (C.inverseCayleyRoot hh.1) lam →
    (∀ [Fintype (Q.zeroLeviSubgroup ⧸ C.wallLeviExtension hh ht Q hQ)]
       {σ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup},
       C.IsWallLeviLimit hh ht Q hQ S lam σ →
       R.HasLimitSumAt.{u,v,l,max v w} (C.inverseCayleyCartan hh.1) lam
         (Q.normalizedInduction σ 0) 2) ∧
    (∀ (P : ParabolicPair R) (hle : Q.splitPart ≤ P.splitPart)
       (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
       (τ : HilbertRepresentation.{v,k} (Q.zeroLeviParabolic P hle).componentPair.zeroLeviSubgroup),
       σ.IsUnitary → (∀ X, (ν X).re = 0) →
       (∀ ξ ∈ P.positiveRoots, 0 ≤ ξ (Submodule.inclusion hle Q.regularElement)) →
       (∀ X, ν (Submodule.inclusion hle X) = 0) →
       (Q.zeroLeviParabolic P hle).IsComponentExtensionInduction
         (Q.zeroLeviParabolicCoefficient P hle σ) τ (C.connectedComponent_le_wallLeviExtension hh ht Q hQ)
         (C.innerWallSign hh ht Q hQ (Q.zeroLeviParabolic P hle))
         (C.wallLeviExtensionSign hh ht Q hQ).property (wallResidualSign S (C.inverseCayleyRoot hh.1) lam) →
       ∀ {n : ℕ}, Q.zeroLevi.identityComponent.HasLimitSumAt.{u,v,i,max v k}
         (Q.zeroLevi.identityComponentCartanSubalgebra (Q.zeroLeviCartan zeroLeviLieAlgebra h))
         (C.wallLeviConnectedParameter hh Q hQ lam)
         ((Q.zeroLeviParabolic P hle).componentPair.normalizedInduction τ
           (Q.zeroLeviParabolicInnerParameter P hle ν)) n →
       R.HasLimitSumAt.{u,v,l,max v w} (C.inverseCayleyCartan hh.1) lam
         (P.normalizedInduction σ ν) (2 * n))

set_option maxHeartbeats 2000000 in
private theorem doubling_of_full [ConnectedSpace G] (hR : R.IsConnectedRealPoints) :
    HasWallDoubling.{u,v,w,i,k,l} R := by
  intro h α C hh ht Q hQ S lam hα hw
  constructor
  · intro _ σ hs
    exact C.hasLimitSumAt_of_wallLeviLimit hh ht Q hQ hα hR hw hs
  · intro P hle σ ν τ hu hν hclosed hz hm n hs
    exact C.hasLimitSumAt_of_innerInduction hh ht Q hQ P hle σ ν τ hα hR hu hν hclosed hz hw hm hs

/- Keep the hull centralizer theorem unchanged and substitute the direct
image argument at its use in the Levi lemma. Replay both proofs together. -/
local elab "replay_wall_doubling" : tactic => withMainContext do
  let n := ``doubling_of_full
  let m := ``ParabolicPair.leviGroup_isConnectedRealPoints
  let ls := (← getConstInfo m).levelParams
  let s₀ := (∅ : NameMap (Option (List Name × Expr))).insert ``HullTorusCentralizerStatement none
  let (_, s) ← (replay n).run (s₀.insert m (some (ls, mkConst ``leviOfDense (ls.map Level.param))))
  let result := substConstants s (mkConst n ((← getConstInfo n).levelParams.map Level.param))
  closeMainGoalUsing `replay_wall_doubling fun _ _ => pure result

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 9500 in
private theorem doubling_of_dense :
    ∀ {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] {R : RealReductiveGroup A G} [ConnectedSpace G],
      DenseInner R → HasWallDoubling.{u,v,w,i,k,l} R := by
  replay_wall_doubling

/-- Both wall identities hold on connected groups, including identity
components whose represented image can be smaller than the hull. -/
theorem hasWallDoubling (R : RealReductiveGroup A G) [ConnectedSpace G] :
    HasWallDoubling.{u,v,w,i,k,l} R :=
  doubling_of_dense (of_connected R R.isInnerType_of_connectedSpace)

end Langlands.RealReductive.RealReductiveGroup
