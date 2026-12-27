import Langlands.Endoscopy.CoTempered.InitialImage
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.GroupScheme.Rational.GeneralLinearProof

/-! # The general linear factor in rational Levi coordinates -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep GeneralLinear
open Aubert.General Aubert.General.RationalPointFamily GroupScheme
open scoped Classical CategoryTheory.MonObj
universe g u r
set_option maxHeartbeats 2500000

namespace InitialLinear

/-- The split chart with the upper triangular chamber. -/
def chart (F : Type g) [Field F] (n : ℕ) : LocalGroup.RationalChart F where
  G := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  reductive := isConnectedReductive_generalLinear F (Fin n)
  T := splitTorus.commGroupScheme (_root_.AlgebraicGeometry.Spec (CommRingCat.of F)) (ULift (Fin n))
  i := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
  maximal := GroupScheme.GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  ν := GL.upperCocharacter F n
  generic := GL.upperCocharacter_generic F n

/-- The usual identification of its points with matrices. -/
def matrices (F : Type g) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) : (chart F n).X ≃ₜ* GeneralLinear n F :=
  GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F

/-- Each proper standard radical maps to a proper block radical. -/
def BlockRadicals {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type u} [Field E] [TopologicalSpace E] {n : ℕ}
    (C : LocalGroup.RationalChart F) (a : C.X ≃ₜ* GeneralLinear n E) : Prop :=
  ∀ I : Finset C.Roots, I ≠ Finset.univ → ∃ B : BlockShape n,
    B.parabolic E ≠ ⊤ ∧ (unipotent C.i C.ν I).map a.toMonoidHom = B.unipotentSubgroup E

end InitialLinear
open InitialLinear

/-- The split chart has the required block correspondence. In any such coordinates
supercuspidality gives the vanishing used by the product formula. -/
def InitialLinearStatement : Prop :=
  ∀ {F : Type g} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F],
    (∀ n, BlockRadicals (chart F n) (matrices F n)) ∧
    ∀ {E : Type u} [Field E] [TopologicalSpace E] {n : ℕ}
      (C : LocalGroup.RationalChart F) (a : C.X ≃ₜ* GeneralLinear n E), BlockRadicals C a →
      ∀ Y : SmoothRep.{0,u,max (g+1) r} ℂ (GeneralLinear n E),
        IsSupercuspidal Y.representation → ∀ I : Finset C.Roots, I ≠ Finset.univ →
        _root_.CategoryTheory.Limits.IsZero ((jacquetFunctor ((InitialProduct.standard.{g,r} C).h I)
          ((InitialProduct.standard.{g,r} C).closed I)).obj (SmoothRep.pullback a Y))

end Langlands.Endoscopy.CoTempered
