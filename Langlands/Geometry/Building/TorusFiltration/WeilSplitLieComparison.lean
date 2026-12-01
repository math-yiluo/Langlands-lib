import Langlands.BruhatTits.IntegralModels.WeilLieCoordinatesBaseChange
import Langlands.GroupScheme.Lie.SplitTorusCoordinates
import Langlands.GroupScheme.Torus.WeilRestrictionDecomposition

/-! # Tangent coefficients in the splitting of a multiplicative Weil restriction -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open scoped TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

namespace Langlands.GroupScheme.WeilGm

section Split

variable (k : Type u) [Field k] (I : Type u) [Fintype I]

local notation "A" => CommRingCat.of k
local notation "B" => (I → k)
local notation "W" => groupScheme (CommRingCat.of k) (I → k)

private local instance splitAffine : IsAffineHom (splitTorus (Spec A) I).X.hom :=
  isAffineHom_splitTorus_spec A I

private theorem splitIso_hom_affinePoints_val (R : Type u) [CommRing R] [Algebra k R]
    (x : Lie.AffinePoints W R) (i : I) :
    (splitTorus.algebraPointsEquiv I R (x ≫ (splitIso A I).hom.hom.hom) i : R) =
      piTensorEquiv A I R (affineUnitsEquiv A B (CommAlgCat.of k R) x).val i := by
  let U := (algSpec A).obj (op (CommAlgCat.of k R))
  let φ := (Corepresented.affineSectionsIso (R := A) (CommAlgCat.of k R)).hom.hom
  have h := Corepresented.map_affineSectionsIso_pointsEquiv
    (functor A B) (corepresentableBy A B) (CommAlgCat.of k R) x
  change Units.map (Algebra.TensorProduct.lTensor (S := B) B φ).toMonoidHom
      (pointsEquiv A B U x) = affineUnitsEquiv A B (CommAlgCat.of k R) x at h
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom
    (splitTorus.pointsEquiv I U (x ≫ (splitIso A I).hom.hom.hom) i).val = _
  rw [← show φ.toRingHom = _ from Corepresented.affineSectionsIso_hom_ringHom _]
  change φ (splitTorus.pointsEquiv I U (x ≫ (splitIso A I).hom.hom.hom) i).val = _
  rw [splitIso_hom_points]
  change φ (piTensorEquiv A I ((algΓ A).obj U).unop (pointsEquiv A B U x).val i) = _
  rw [← congrFun (piTensorEquiv_natural A I φ (pointsEquiv A B U x).val) i]
  exact congrArg (fun v : (B ⊗[k] R)ˣ => piTensorEquiv A I R v.val i) h

private theorem piTensorEquiv_dualNumber (z : B ⊗[k] DualNumber k) (i : I) :
    piTensorEquiv A I (DualNumber k) z i =
      GeneralLinear.DualNumber.coefficientMap (Pi.evalRingHom (fun _ : I => k) i)
        (DualNumberBaseChange.tensorTo k B z) := by
  induction z using TensorProduct.inductionOn with
  | tmul b d =>
    change b i • d = _
    ext <;> simp [DualNumberBaseChange.tensorTo_tmul, TrivSqZeroExt.fst_smul,
      TrivSqZeroExt.snd_smul, smul_eq_mul]
  | add z z' hz hz' => simp only [map_add, Pi.add_apply, hz, hz']

/-- The isomorphism from the split Weil restriction to the split torus
uses the same infinitesimal coordinates. -/
theorem lieKernelLinearEquiv_splitIso (X : Additive (lieKernel W k)) :
    lieKernelLinearEquiv (splitIso A I) k X =
      splitTorus.infinitesimalLinear I k (lieCoefficientEquiv k B X) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  apply (splitTorus.algebraPointsEquiv I (DualNumber k)).injective
  funext i
  apply Units.ext
  change (splitTorus.algebraPointsEquiv I (DualNumber k)
      (X.toMul.val ≫ (splitIso A I).hom.hom.hom) i).val =
    (splitTorus.algebraPointsEquiv I (DualNumber k)
      ((splitTorus.algebraPointsEquiv I (DualNumber k)).symm
        (fun j => splitTorus.infinitesimalUnit k (lieCoefficientEquiv k B X j))) i).val
  rw [MulEquiv.apply_symm_apply, splitIso_hom_affinePoints_val, piTensorEquiv_dualNumber]
  have h := dualUnitsEquiv_lieCoefficientEquiv k B X
  change DualNumberBaseChange.tensorTo k B
    (affineUnitsEquiv A B (CommAlgCat.of k (DualNumber k)) X.toMul.val).val =
      ⟨1, lieCoefficientEquiv k B X⟩ at h
  rw [h]
  rfl

end Split

section BaseChange

variable (A K B : Type u) [CommRing A] [Field K] [Algebra A K]
  [CommRing B] [Algebra A B] [Module.Finite A B] [Module.Projective A B]
  (I : Type u) [Fintype I] (e : K ⊗[A] B ≃ₐ[K] (I → K))

local notation "baseA" => CommRingCat.of A
local notation "baseK" => CommRingCat.of K
local notation "W" => groupScheme (CommRingCat.of A) B

private local instance splitBaseChangeAffine : IsAffineHom (splitTorus (Spec baseK) I).X.hom :=
  isAffineHom_splitTorus_spec baseK I

/-- In the splitting of an algebra decomposition, the extended tangent
vector has the coordinates of its extended Weil coefficient. -/
theorem decompositionIso_lie_baseChange (X : Additive (lieKernel W A)) :
    lieKernelLinearEquiv (decompositionIso baseA baseK B I e) K
      ((Lie.kernelBaseChangeLinearEquiv A K W K).symm
        (lieKernelMapLinear W (Algebra.ofId A K) X)) =
      splitTorus.infinitesimalLinear I K (e (1 ⊗ₜ lieCoefficientEquiv A B X)) := by
  let Y := (Lie.kernelBaseChangeLinearEquiv A K W K).symm
    (lieKernelMapLinear W (Algebra.ofId A K) X)
  let Z := lieKernelLinearEquiv (algebraBaseChangeIso baseA baseK B ≪≫ congrIso e) K Y
  have hZ : lieCoefficientEquiv K (I → K) Z = e (1 ⊗ₜ lieCoefficientEquiv A B X) :=
    lieCoefficientEquiv_baseChange A K B (I → K) e X
  have h : lieKernelLinearEquiv (decompositionIso baseA baseK B I e) K Y =
      lieKernelLinearEquiv (splitIso baseK I) K Z := by
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [lieKernelLinearEquiv_val, Z, decompositionIso, Iso.trans_hom,
      Grp.comp_hom_hom, Category.assoc]
  rw [h, lieKernelLinearEquiv_splitIso, hZ]

end BaseChange

end Langlands.GroupScheme.WeilGm
