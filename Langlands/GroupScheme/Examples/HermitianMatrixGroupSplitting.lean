import Langlands.GroupScheme.Examples.HermitianMatrixGroupScheme
import Langlands.GroupScheme.Examples.HermitianMatrixSplitting
import Langlands.GroupScheme.Examples.HermitianRootSplitting
import Langlands.GroupScheme.Reductive.SpecialLinear
import Langlands.GroupScheme.Reductive.SemisimpleFieldReflectionProof

/-! # Splitting and connected reductivity of the special unitary matrix group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.HermitianMatrix.GroupModel

open SU3Root Langlands.Shimura.AlgebraInvolution.SchemeModel
open HermitianRoot.SchemeModel (coefficientSplit coefficientSplit_bar)

attribute [local instance] sectionsSAlgebra sectionsScalarTower
  Algebra.TensorProduct.rightAlgebra

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  {I : Type} [Fintype I] [DecidableEq I]
  (H : Form (fieldInvolution k L) I)

local notation "β" => scalarBaseMap k L
local notation "G" => groupScheme k L H
abbrev scalarExtension := (GroupScheme.baseChange β).obj G

/-- Projection onto the first factor after splitting the coefficient algebra. -/
def splitPoints (T : Over (Spec (CommRingCat.of L))) :
    (T ⟶ (scalarExtension k L H).X) ≃* Matrix.SpecialLinearGroup I Γ(T.left, ⊤) :=
  let e := coefficientSplit k L T
  (baseChangePointsEquiv β G T).trans <| (pointsEquiv k L H ((Over.map β).obj T)).trans <|
    splitEquiv (SchemeModel.tensorForm k L H ((Over.map β).obj T))
      ((RingHom.fst _ _).comp e.toRingHom) ((RingHom.snd _ _).comp e.toRingHom)
      (fun a => (congrArg Prod.fst (coefficientSplit_bar k L T a)).symm)
      (fun _ _ h₁ h₂ => e.injective (Prod.ext h₁ h₂))
      (fun r s => ⟨e.symm (r, s), congrArg Prod.fst (e.apply_symm_apply (r, s)),
        congrArg Prod.snd (e.apply_symm_apply (r, s))⟩)

theorem splitPoints_apply (T : Over (Spec (CommRingCat.of L))) (x : T ⟶ (scalarExtension k L H).X) (i j : I) :
    (splitPoints k L H T x : Matrix I I Γ(T.left, ⊤)) i j =
      (coefficientSplit k L T
        (((pointsEquiv k L H ((Over.map β).obj T)
          (baseChangePointsEquiv β G T x)).1 : Matrix I I _) i j)).1 := rfl

theorem splitPoints_naturality {T T' : Over (Spec (CommRingCat.of L))} (a : T' ⟶ T)
    (x : T ⟶ (scalarExtension k L H).X) :
    splitPoints k L H T' (a ≫ x) =
      Matrix.SpecialLinearGroup.map a.left.appTop.hom (splitPoints k L H T x) := by
  apply Subtype.ext
  ext i j
  rw [splitPoints_apply]
  change _ = a.left.appTop ((splitPoints k L H T x : Matrix I I _) i j)
  rw [splitPoints_apply, baseChangePointsEquiv_naturality, pointsEquiv_naturality, Matrix.map_apply]
  have key := QuasiSplitUnitary.tensorSplit_coefficientMap_fst
    (R := restrictedSections k L T) (S := restrictedSections k L T')
    (conjugation k L) (conjugation_ne_one k L)
    ((algΓ (CommRingCat.of k)).map ((Over.map β).map a)).unop.hom
    (fun e => ((algΓ (CommRingCat.of L)).map a).unop.hom.commutes e)
  exact key _

/-- Over the quadratic field, the special unitary group becomes special linear. -/
def splittingIso : scalarExtension k L H ≅ SpecialLinear.groupScheme I (CommRingCat.of L) :=
  isoOfPointModels (fun T => Matrix.SpecialLinearGroup I Γ(T.left, ⊤))
    (fun a => Matrix.SpecialLinearGroup.map a.left.appTop.hom)
    (splitPoints k L H) (SpecialLinear.pointsEquiv I (CommRingCat.of L))
    (splitPoints_naturality k L H) (fun {_ _} a y => SpecialLinear.pointsEquiv_naturality a y)

theorem splittingIso_hom_points (T : Over (Spec (CommRingCat.of L))) (x : T ⟶ (scalarExtension k L H).X) :
    SpecialLinear.pointsEquiv I (CommRingCat.of L) T (x ≫ (splittingIso k L H).hom.hom.hom) =
      splitPoints k L H T x :=
  isoOfPointModels_hom _ _ _ _ (splitPoints_naturality k L H)
    (fun {_ _} a y => SpecialLinear.pointsEquiv_naturality a y) T x

/-- Connected reductivity descends from the special linear splitting. -/
theorem isConnectedReductive (p : I) : IsConnectedReductive G := by
  apply IsConnectedReductive.of_fieldExtension (K := L)
  exact (SpecialLinear.isConnectedReductive L I p).of_iso (splittingIso k L H)

end Langlands.GroupScheme.HermitianMatrix.GroupModel
