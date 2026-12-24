import Langlands.LocalField.PadicBridge
import Langlands.Representation.Aubert.General.GLBinaryPoints
import Langlands.Representation.Aubert.General.LocalFieldGLRationalFunctorsProof
import Langlands.Representation.Aubert.General.RationalOppositeInduction
import Langlands.Representation.Aubert.TerminalBinaryInput
import Langlands.Representation.Smooth.FiniteLengthGrothendieckTransport

/-! # Standard induction of the two-block rational input -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
universe u v
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL
open GroupScheme Langlands.AlgebraicGeometry.PointTopology Shahidi ActualCutComplex

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} (D : E.TopologicalData)
variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
local notation "k" => E.Carrier
local notation "C" => twoBlocks a b ha hb
local notation "G₀" => GroupScheme.GeneralLinear.groupScheme (Fin (a+b)) (CommRingCat.of k)
local notation "diagT" => GroupScheme.GeneralLinear.diagonalTorus (Fin (a+b)) (CommRingCat.of k)
local notation "ν" => upperCocharacter k (a+b)
local notation "hν" => upperCocharacter_strictAnti k (a+b)
local notation "hG" => isConnectedReductive_generalLinear k (Fin (a+b))
local notation "hi" => GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin (a+b)) k
local notation "gen" => upperCocharacter_generic k (a+b)
local notation "K" => binaryRoots k ha hb
local notation "θ" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv (a+b) k

/-- The two-block input on the actual rational Levi subgroup. -/
abbrev binaryInput :
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a k) →
    SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b k) →
    SmoothRep.{0,u,max (u+1) v} ℂ (levi diagT ν K) := by
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  exact fun A B => SmoothRep.pullback (binaryLeviBlocks k ha hb)
    (liftedBinaryInput.{u,v} D ha hb A B)

theorem binaryInput_finite :
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  ∀ (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a k))
    (B : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b k)), A.HasFiniteLength → B.HasFiniteLength →
    (binaryInput.{u,v} D ha hb A B).HasFiniteLength := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  intro A B hA hB
  exact SmoothRep.pullbackFunctor_preservesFiniteLength (binaryLeviBlocks k ha hb)
    (liftedBinaryInput.{u,v} D ha hb A B) (liftedBinaryInput_finite D ha hb A B hA hB)

private theorem binaryInduction_of_subgroupEquiv
    {H : Type u} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {P M U : Subgroup H}
    (d : IsSemidirectDecomposition P M U) (hu : IsClosed (U : Set H)) :
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  ∀ (e : H ≃ₜ* Langlands.GeneralLinear (a+b) k)
    (_hP : ∀ x, x ∈ P ↔ e x ∈ (C).parabolic k)
    (hL : ∀ x, x ∈ M ↔ e x ∈ (C).leviSubgroup k)
    (_hU : ∀ x, x ∈ U ↔ e x ∈ (C).unipotentSubgroup k)
    (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a k))
    (B : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b k)),
    let eL := (GroupTransport.subgroupEquiv e hL).trans ((C).leviEquivContinuous k).symm
    Nonempty (((normalizedInductionFunctor d hu).obj (SmoothRep.pullback eL
      (liftedBinaryInput.{u,v} D ha hb A B))).representation.Equiv
      (((D.binaryNormalizedProductFunctor a b).obj (A,B)).representation.comp e.toMonoidHom)) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  intro r hP hL hU A B
  obtain ⟨α, _⟩ := (localFieldGLFunctors_of_subgroupEquiv.{u,v} D.toLocalFieldData C d hu
    Parabolic.localFieldGeneralLinearModulusCompatibility r hP hL hU).1
  let e := SmoothRep.equivOfIso (α.app (liftedBinaryInput.{u,v} D ha hb A B)).symm
  let f := liftedBinaryInductionEquiv.{u,v} D ha hb A B
  exact ⟨e.trans (Representation.Equiv.mk f.toLinearEquiv (fun g => f.isIntertwining' (r g)))⟩

/-- Standard induction on rational points identifies with the matrix product
via the standard general linear coordinates. -/
def binaryInductionEquiv :
  letI := D.topology
  letI := D.valuativeRel
  letI := D.localField
  letI := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  ∀ (A : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear a k))
    (B : SmoothRep.{0,u,max u v} ℂ (Langlands.GeneralLinear b k)),
    ((canonicalStandardInductionFunctor hG diagT ν hi gen K).obj
        (binaryInput.{u,v} D ha hb A B)).representation.Equiv
      (((D.binaryNormalizedProductFunctor a b).obj (A,B)).representation.comp (θ).toMonoidHom) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let : TopologicalSpace (RationalPoint k (G₀).X) := pointTopology
  intro A B
  let : IsAffine (G₀).X.left := isAffine_of_isAffineHom (G₀).X.hom
  let : Smooth (G₀).X.hom := (hG).smooth
  let : LocallyCompactSpace (RationalPoint k (G₀).X) := rationalPoint_locallyCompactSpace k G₀
  let : NonarchimedeanGroup (RationalPoint k (G₀).X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G₀
  let d := isSemidirectDecomposition_of_standardCocharacterStatement diagT ν
    standardCocharacter hG hi gen K
  let hu := canonicalStandardUnipotent_isClosed hG diagT ν hi gen K
  apply Classical.choice
  exact binaryInduction_of_subgroupEquiv.{u,v} D ha hb d hu θ
    (fun x => SetLike.ext_iff.mp (parabolic_blockRootSubsetEquiv k ν hν C) x)
    (fun x => SetLike.ext_iff.mp (levi_blockRootSubsetEquiv k ν hν C) x)
    (fun x => SetLike.ext_iff.mp (unipotent_blockRootSubsetEquiv k ν hν C) x) A B

end Langlands.Aubert.General.RationalPointFamily.GL
