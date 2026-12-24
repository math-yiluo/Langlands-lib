import Langlands.Representation.Aubert.General.GLOppositeBlocks
import Langlands.Representation.Aubert.General.GLOppositeTransport
import Langlands.Representation.Aubert.General.RationalOppositeInduction

/-! # Canonical opposite induction for the two-block Levi of GL -/

noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RationalPointFamily.GL
open GroupScheme Langlands.AlgebraicGeometry.PointTopology Shahidi

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (D : F.TopologicalData)
variable {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
variable (ζ : cocharacterLattice (splitTorus.commGroupScheme
  (Spec (CommRingCat.of F.Carrier)) (ULift (Fin (a+b)))))
local notation "k" => F.Carrier
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin (a+b)) (CommRingCat.of k)
local notation "C" => twoBlocks a b ha hb
local notation "diagT" => GroupScheme.GeneralLinear.diagonalTorus (Fin (a+b)) (CommRingCat.of k)
local notation "ν" => upperCocharacter k (a+b)
local notation "hG" => isConnectedReductive_generalLinear k (Fin (a+b))
local notation "hi" => GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin (a+b)) k
local notation "gen" => upperCocharacter_generic k (a+b)
local notation "K" => binaryRoots k ha hb
local notation "θ" => GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv (a+b) k

/-- The canonical opposite induced representation in lower triangular matrix coordinates. -/
def binaryOppositeEquiv (hζ : IsStandardCocharacter diagT ν (rootSet diagT ν K) ζ) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    letI : TopologicalSpace (RationalPoint k (G).X) := pointTopology
    ∀ (σ : SmoothRep.{0,u,v} ℂ (levi diagT ν K)),
    ((canonicalOppositeInductionFunctor hG diagT ν hi gen K ζ hζ).obj σ).representation.Equiv
      (((D.normalizedOppositeParabolicInductionFunctor C).obj
        (SmoothRep.pullback (binaryLeviBlocks k ha hb).symm σ)).representation.comp
          (θ).toMonoidHom) := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  letI : TopologicalSpace (RationalPoint k (G).X) := pointTopology
  letI : IsAffine (G).X.left := isAffine_of_isAffineHom (G).X.hom
  letI : Smooth (G).X.hom := (hG).smooth
  letI : LocallyCompactSpace (RationalPoint k (G).X) := rationalPoint_locallyCompactSpace k G
  letI : NonarchimedeanGroup (RationalPoint k (G).X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  let d := opposite_isSemidirectDecomposition diagT ν standardCocharacter hG hi gen K ζ hζ
  let hu := isClosed_oppositeUnipotent_localField diagT ζ
  exact lowerInductionEquiv d hu C D θ (binaryLeviBlocks k ha hb)
    (fun x => (opposite_mem k C ζ hζ x).1) (fun x => (opposite_mem k C ζ hζ x).2)
    (binaryLeviBlocks_embedding k ha hb)

/-- A surjection along the two-block Levi chart induces a surjection from canonical
opposite induction to the matrix opposite induction along the ambient GL chart. -/
theorem binaryOpposite_surjective (hζ : IsStandardCocharacter diagT ν (rootSet diagT ν K) ζ) :
    letI := D.topology
    letI := D.valuativeRel
    letI := D.localField
    letI : TopologicalSpace (RationalPoint k (G).X) := pointTopology
    ∀ (σ : SmoothRep.{0,u,v} ℂ (levi diagT ν K)) (τ : SmoothRep.{0,u,w} ℂ ((C).Levi k))
      (f : σ →ₗ[ℂ] τ), Function.Surjective f →
    (∀ m x, f (σ.representation m x) = τ.representation (binaryLeviBlocks k ha hb m) (f x)) →
    ∃ g : ((canonicalOppositeInductionFunctor hG diagT ν hi gen K ζ hζ).obj σ).representation.IntertwiningMap
      (((D.normalizedOppositeParabolicInductionFunctor C).obj τ).representation.comp (θ).toMonoidHom),
      Function.Surjective g := by
  let := D.topology
  let := D.valuativeRel
  let := D.localField
  let := D.fieldT2
  let : TopologicalSpace (RationalPoint k (G).X) := pointTopology
  let : IsAffine (G).X.left := isAffine_of_isAffineHom (G).X.hom
  let : Smooth (G).X.hom := (hG).smooth
  let : LocallyCompactSpace (RationalPoint k (G).X) := rationalPoint_locallyCompactSpace k G
  let : NonarchimedeanGroup (RationalPoint k (G).X) :=
    Plancherel.rationalPoints_nonarchimedeanGroup G
  let d := opposite_isSemidirectDecomposition diagT ν standardCocharacter hG hi gen K ζ hζ
  let hu := isClosed_oppositeUnipotent_localField diagT ζ
  exact lowerInduction_surjective d hu C D θ (binaryLeviBlocks k ha hb)
    (fun x => (opposite_mem k C ζ hζ x).1) (fun x => (opposite_mem k C ζ hζ x).2)
    (binaryLeviBlocks_embedding k ha hb)

end Langlands.Aubert.General.RationalPointFamily.GL
