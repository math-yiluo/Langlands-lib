import Langlands.GroupScheme.RestrictedAffinePointEndomorphism
import Langlands.Shimura.Unitary.HarrisUnitaryWeilRestriction
import Langlands.Shimura.Unitary.InvolutionUnitaryCentralizerPoints
import Langlands.Shimura.Unitary.PointsSplit

noncomputable section

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

namespace Langlands.Shimura.AlgebraInvolution.SchemeModel

variable {k L B : Type} [Field k] [Field L] [Algebra k L] [Ring B] [Algebra k B]
  {d : ℕ} (b : Module.Basis (Fin d) k B) (τ : AlgebraInvolution k B)

local notation "Test" => CommAlgCat (CommRingCat.of L)
local notation "G" => unitaryGroupScheme b τ
local notation "UGbase" => (GroupScheme.baseChange (Spec.algebraMap k (CommAlgCat.of k L))).obj G

private def testTensorCoefficients (R : Test) :
    RestrictedAffinePoints.res (CommAlgCat.of k L) R ≃ₐ[k] L ⊗[L] R := by
  letI : Algebra k R := Algebra.compHom R (algebraMap k L)
  letI : IsScalarTower k L R := IsScalarTower.of_algebraMap_eq' rfl
  exact (Algebra.TensorProduct.lid L R).symm.restrictScalars k

/-- Affine tests of a scalar-extended unitary scheme in tensor product coordinates. -/
def unitaryTestEquiv (R : Test) : (UGbase).affinePoints R ≃* (τ.baseChange (L ⊗[L] R)).unitary :=
  let F := CommAlgCat.of (CommRingCat.of k) L
  ((RestrictedAffinePoints.pointsEquiv F G R).trans
    (unitaryAffinePointsEquiv b τ (RestrictedAffinePoints.res F R))).trans
    (τ.unitaryMapEquiv (testTensorCoefficients R))

/-- Test morphisms act by change of coefficients in the tensor product. -/
theorem unitaryTestEquiv_naturality {R R' : Test} (f : R ⟶ R') (z : (UGbase).affinePoints R) :
    unitaryTestEquiv b τ R' ((UGbase).affinePointMap f z) =
      τ.unitaryMap ((Algebra.TensorProduct.map (AlgHom.id L L) f.hom).restrictScalars k)
        (unitaryTestEquiv b τ R z) := by
  let F := CommAlgCat.of (CommRingCat.of k) L
  have h : RestrictedAffinePoints.pointsEquiv F G R' ((UGbase).affinePointMap f z) =
      (G).affinePointMap (RestrictedAffinePoints.resHom F f)
        (RestrictedAffinePoints.pointsEquiv F G R z) := by
    obtain ⟨u, rfl⟩ := (RestrictedAffinePoints.pointsEquiv F G R).symm.surjective z
    rw [RestrictedAffinePoints.pointsEquiv_symm_naturality, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
  let x := RestrictedAffinePoints.pointsEquiv F G R z
  have he := (congrArg (unitaryAffinePointsEquiv b τ (RestrictedAffinePoints.res F R')) h).trans
    (unitaryAffinePointsEquiv_naturality b τ (RestrictedAffinePoints.resHom F f) x)
  refine (congrArg (τ.unitaryMap (testTensorCoefficients (k := k) R').toAlgHom) he).trans ?_
  change _ = τ.unitaryMap ((Algebra.TensorProduct.map (AlgHom.id L L) f.hom).restrictScalars k)
    (τ.unitaryMap (testTensorCoefficients (k := k) R).toAlgHom
      (unitaryAffinePointsEquiv b τ (RestrictedAffinePoints.res F R) x))
  apply Subtype.ext
  apply Units.ext
  simp only [unitaryMap_val, ← AlgHom.comp_apply, ← changeCoefficients_comp]
  rfl

variable {A : Type} [Ring A] [Algebra k A] (σ : AlgebraInvolution k A) (γ : σ.similitudes)
  {m : ℕ} (b₀ : Module.Basis (Fin m) k (σ.similitudeCentralizerAlgebra γ))

local notation "σC" => σ.similitudeCentralizerInvolution γ
local notation "Z" => (GroupScheme.baseChange (Spec.algebraMap k (CommAlgCat.of k L))).obj
  (unitaryGroupScheme b₀ σC)

/-- Affine tests of the unitary centralizer scheme as units of the ambient algebra. -/
def unitaryCentralizerTestEquiv (R : Test) :
    (Z).affinePoints R ≃* σ.diagonalUnitaryCentralizer γ (L ⊗[L] R) :=
  (unitaryTestEquiv b₀ σC R).trans (σ.unitaryCentralizerPointsEquiv γ (L ⊗[L] R))

theorem unitaryCentralizerTestEquiv_naturality {R R' : Test} (f : R ⟶ R')
    (z : (Z).affinePoints R) :
    (unitaryCentralizerTestEquiv σ γ b₀ R' ((Z).affinePointMap f z)).val =
      Units.map (changeCoefficients (A := A)
        ((Algebra.TensorProduct.map (AlgHom.id L L) f.hom).restrictScalars k)).toMonoidHom
        (unitaryCentralizerTestEquiv σ γ b₀ R z).val := by
  unfold unitaryCentralizerTestEquiv
  rw [MulEquiv.trans_apply, unitaryTestEquiv_naturality,
    unitaryCentralizerPointsEquiv_naturality]
  rfl

end Langlands.Shimura.AlgebraInvolution.SchemeModel
