import Langlands.GroupScheme.AffineWeilUnitGalois
import Langlands.Shimura.Unitary.GroupSchemeBaseChange
import Langlands.Shimura.Unitary.PointsSplit
import Langlands.Shimura.Unitary.RationalGroupScheme

/-! # Tensor coordinates for restricted similitude points -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

universe u

variable {k L B I : Type u} [Field k] [Field L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Fintype I] (b : Module.Basis I k B)
  (s : AlgebraInvolution k B)
  {T U : Type u} [CommRing T] [CommRing U] [Algebra k T] [Algebra k U]

local notation "G" => groupScheme b s
local notation "H" => AffineWeil.groupScheme k L (AffineWeil.unitBaseChange k L G)
local notation "C" => CommRingCat.of k

/-- Tensor coordinates for points of the restricted group, with the test
algebra in the left tensor factor. -/
def restrictedPointsEquiv (T : Type u) [CommRing T] [Algebra k T] :
    (H).affinePoints (CommAlgCat.of C T) ≃* s.Points (T ⊗[k] L) :=
  (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C T)).trans
    ((affinePointsEquiv b s (CommAlgCat.of C (L ⊗[k] T))).trans
      (s.pointsEquiv (Algebra.TensorProduct.comm k L T)))

private theorem groundPoints_naturality (f : T →ₐ[k] U)
    (p : (H).affinePoints (CommAlgCat.of C T)) :
    AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C U)
        ((H).affinePointMap (CommAlgCat.ofHom f) p) =
      (G).affinePointMap
        (CommAlgCat.ofHom ((Algebra.TensorProduct.lTensor (S := L) L f).restrictScalars k))
        (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C T) p) := by
  let t := Algebra.TensorProduct.lTensor (S := L) L f
  let q := AffineWeil.pointsEquiv k L (AffineWeil.unitBaseChange k L G) T p
  apply (affinePointsBaseChangeMulEquiv k L (L ⊗[k] U) G).injective
  change affinePointsBaseChangeMulEquiv k L (L ⊗[k] U) G
      ((affinePointsBaseChangeMulEquiv k L (L ⊗[k] U) G).symm _) =
    affinePointsBaseChangeMulEquiv k L (L ⊗[k] U) G
      ((G).affinePointMap (CommAlgCat.ofHom (t.restrictScalars k))
        ((affinePointsBaseChangeMulEquiv k L (L ⊗[k] T) G).symm q))
  rw [MulEquiv.apply_symm_apply, ← affinePointsBaseChangeMulEquiv_naturality,
    MulEquiv.apply_symm_apply]
  exact AffineWeil.pointsEquiv_naturality k L (AffineWeil.unitBaseChange k L G) f p

/-- Changing the test algebra acts on the left coefficient factor. -/
theorem restrictedPointsEquiv_naturality (f : T →ₐ[k] U)
    (p : (H).affinePoints (CommAlgCat.of C T)) :
    restrictedPointsEquiv (L := L) b s U ((H).affinePointMap (CommAlgCat.ofHom f) p) =
      s.pointsMap (Algebra.TensorProduct.map f (AlgHom.id k L))
        (restrictedPointsEquiv (L := L) b s T p) := by
  let eT := Algebra.TensorProduct.comm k L T
  let eU := Algebra.TensorProduct.comm k L U
  let t := (Algebra.TensorProduct.lTensor (S := L) L f).restrictScalars k
  let p' := AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C T) p
  change s.pointsMap eU.toAlgHom
      (affinePointsEquiv b s (CommAlgCat.of C (L ⊗[k] U))
        (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C U)
          ((H).affinePointMap (CommAlgCat.ofHom f) p))) =
    s.pointsMap (Algebra.TensorProduct.map f (AlgHom.id k L))
      (s.pointsMap eT.toAlgHom (affinePointsEquiv b s (CommAlgCat.of C (L ⊗[k] T)) p'))
  rw [groundPoints_naturality b s f p]
  rw [show affinePointsEquiv b s (CommAlgCat.of C (L ⊗[k] U))
      ((G).affinePointMap (CommAlgCat.ofHom t) p') =
      s.pointsMap t (affinePointsEquiv b s (CommAlgCat.of C (L ⊗[k] T)) p')
      from affinePointsEquiv_naturality b s (CommAlgCat.ofHom t) p']
  rw [pointsMap_apply_apply, pointsMap_apply_apply]
  congr 2
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul a x => rfl
  | add x y hx hy =>
    simp only [map_add, hx, hy]

/-- The Galois action on the restricted group acts on the extension factor. -/
theorem restrictedPointsEquiv_galois (a : L ≃ₐ[k] L)
    (p : (H).affinePoints (CommAlgCat.of C T)) :
    restrictedPointsEquiv (L := L) b s T
        ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G a) _ p) =
      s.pointsMap (Algebra.TensorProduct.map (AlgHom.id k T) a.toAlgHom)
        (restrictedPointsEquiv (L := L) b s T p) := by
  let e := Algebra.TensorProduct.comm k L T
  let t := TensorGaloisPoint.coefficientConjugate k L T a
  let p' := AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C T) p
  let d := affinePointsEquiv b s (CommAlgCat.of C (L ⊗[k] T))
  change s.pointsMap e.toAlgHom
      (d (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C T)
        ((H).affinePointsTarget (AffineWeil.unitGaloisAction k L G a) _ p))) =
    s.pointsMap (Algebra.TensorProduct.map (AlgHom.id k T) a.toAlgHom)
      (s.pointsMap e.toAlgHom (d p'))
  rw [AffineWeil.unitGaloisAction_groundPoints]
  rw [show d (TensorGaloisPoint.conjugate k L (CommAlgCat.of C T) G a p') =
      s.pointsMap t (d p') from affinePointsEquiv_naturality b s (CommAlgCat.ofHom t) p']
  rw [pointsMap_apply_apply, pointsMap_apply_apply]
  congr 2
  apply AlgHom.ext
  intro z
  induction z using TensorProduct.inductionOn with
  | tmul y x => rfl
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The unit of restriction acts by inclusion of the test-algebra factor. -/
theorem restrictedPointsEquiv_unit (p : (G).affinePoints (CommAlgCat.of C T)) :
    restrictedPointsEquiv (L := L) b s T
        ((G).affinePointsTarget (AffineWeil.unit k L G) _ p) =
      s.pointsMap (Algebra.TensorProduct.includeLeft : T →ₐ[k] T ⊗[k] L)
        (affinePointsEquiv b s (CommAlgCat.of C T) p) := by
  let e := Algebra.TensorProduct.comm k L T
  let t : T →ₐ[k] L ⊗[k] T := Algebra.TensorProduct.includeRight
  let d := affinePointsEquiv b s (CommAlgCat.of C (L ⊗[k] T))
  change s.pointsMap e.toAlgHom
      (d (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of C T)
        ((G).affinePointsTarget (AffineWeil.unit k L G) _ p))) = _
  rw [AffineWeil.unitGroundPointsEquiv_unit]
  rw [show d (TensorGaloisPoint.extend k L (CommAlgCat.of C T) G p) =
      s.pointsMap t (affinePointsEquiv b s (CommAlgCat.of C T) p)
      from affinePointsEquiv_naturality b s (CommAlgCat.ofHom t) p]
  rw [pointsMap_apply_apply]
  rfl

end Langlands.Shimura.AlgebraInvolution.SchemeModel
