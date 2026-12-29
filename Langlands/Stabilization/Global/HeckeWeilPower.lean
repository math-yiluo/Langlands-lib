import Langlands.Stabilization.Global.HeckeCentralPower
import Langlands.Stabilization.Spectral.PinnedDatum
import Langlands.GroupScheme.AffineWeilEvaluation
import Langlands.GroupScheme.AffineWeilRestrictionTopology
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.Rational.PointTopology

/-! # The determinant coordinate on restriction of scalars of the general linear group -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory Opposite AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj TensorProduct Matrix
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Endoscopy.Truncation Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Global.HeckeWeilPower

variable (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]

section Evaluation
variable (H : GroupScheme (Spec (CommRingCat.of E))) [IsAffine H.X.left]
  [LocallyOfFiniteType H.X.hom]
local notation "W" => AffineWeil.groupScheme F E H

attribute [local instance] AffineWeil.coefficientBaseAlgebra AffineWeil.coefficientScalarTower

private theorem coefficient (R : CommAlgCat.{0} E) (x : (W).affinePoints (CommAlgCat.of F F)) :
    H.affinePointMap (AffineWeil.evaluationCoefficientMap F E R)
      (AffineWeil.pointsEquiv F E H R
        ((W).affinePointMap (CommAlgCat.ofHom (Algebra.ofId F R)) x)) =
    H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId E R)) (AffineWeil.basePointsEquiv F E H x) := by
  rw [AffineWeil.pointsEquiv_naturality]
  change Lie.affineMap H _ (Lie.affineMap H _ _) =
    Lie.affineMap H _ (Lie.affineMap H (Algebra.TensorProduct.rid F E E).toAlgHom _)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  apply congrArg (fun f : E ⊗[F] F →ₐ[E] R =>
    Lie.affineMap H f (AffineWeil.pointsEquiv F E H F x))
  ext

private theorem projected (R : CommAlgCat.{0} E)
    (p : (baseChanged F E (W)).affinePoints R)
    (x : (W).affinePoints (CommAlgCat.of F F))
    (hp : p.left ≫ pullback.fst (W).X.hom (algebraBaseMap F E) =
      Spec.map (CommRingCat.ofHom (algebraMap F R)) ≫ x.left) :
    p ≫ (AffineWeil.evaluation F E H).hom.hom =
      H.affinePointMap (CommAlgCat.ofHom (Algebra.ofId E R))
        (AffineWeil.basePointsEquiv F E H x) := by
  rw [AffineWeil.evaluation_affinePoints, ← coefficient F E H R x]
  apply congrArg (H.affinePointMap (AffineWeil.evaluationCoefficientMap F E R))
  apply congrArg (AffineWeil.pointsEquiv F E H R)
  apply Over.OverMorphism.ext
  exact (affinePointsBaseChangeMulEquiv_symm_left F E R (W) p).trans hp

/-- Scalar extension followed by the evaluation morphism recovers the
coefficient point of the original group over the large field. -/
theorem evaluation_extend (x : rationalPoints (W)) :
    rationalCoeffEquiv E H
      (rationalPoints.map (AffineWeil.evaluation F E H) (rationalExtend F E (W) x)) =
      AffineWeil.basePointsEquiv F E H (rationalCoeffEquiv F (W) x) := by
  rw [rationalCoeffEquiv_map, affinePointsTarget_apply]
  have hp : (rationalCoeffEquiv E (baseChanged F E (W)) (rationalExtend F E (W) x)).left ≫
      pullback.fst (W).X.hom (algebraBaseMap F E) =
      baseMap F E ≫ (rationalCoeffEquiv F (W) x).left := by
    rw [rationalCoeffEquiv_left, rationalExtend_fst]
    change baseMap F E ≫ x.left = baseMap F E ≫ (rationalCoeffEquiv F (W) x).left
    rw [rationalCoeffEquiv_left]
  rw [projected F E H (CommAlgCat.of E E) _ _ hp]
  apply Over.OverMorphism.ext
  change Spec.map (𝟙 (CommRingCat.of E)) ≫ _ = _
  rw [Spec.map_id, Category.id_comp]

end Evaluation

variable (n : ℕ)

abbrev group := AffineWeil.groupScheme F E (Pinned.group E n)
local notation "G" => group F E n
local notation "H" => Pinned.group E n

/-- Evaluate a rational point as a matrix over `E`. -/
def coordinates : rationalPoints (G) ≃* GL (Fin n) E :=
  ((rationalCoeffEquiv F (G)).trans (AffineWeil.basePointsEquiv F E (H))).trans
    (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E) (CommAlgCat.of E E))

/-- The determinant on the factor indexed by the identity embedding. -/
def determinant : rationalCharacters (baseChanged F E (G)) :=
  characterRestrict (AffineWeil.evaluation F E (H))
    (GeneralLinear.determinantCharacter (Fin n) (CommRingCat.of E))

theorem determinant_eval (x : rationalPoints (G)) :
    rationalCharacterEval (determinant F E n) (rationalExtend F E (G) x) =
      (coordinates F E n x).det := by
  rw [determinant, rationalCharacterEval_characterRestrict,
    rationalCharacterEval_coeff, evaluation_extend]
  let S := CommAlgCat.of (CommRingCat.of E) E
  let y := AffineWeil.basePointsEquiv F E (H) (rationalCoeffEquiv F (G) x)
  let e := GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E) S
  have h := GeneralLinear.characterOnAffineMatrices_determinantCharacter
    (R := CommRingCat.of E) (n := Fin n) S (e y)
  change Gm.affineUnitsEquiv (CommRingCat.of E) S
    (e.symm (e y) ≫ (GeneralLinear.determinantCharacter (Fin n)
      (CommRingCat.of E)).toMul.hom.hom) = _ at h
  rw [MulEquiv.symm_apply_apply] at h
  exact h

section Twist
variable (σ : E ≃ₐ[F] E)
abbrev Coeff := CommAlgCat.{0} (CommRingCat.of F)
local notation "Test" => Coeff F
local notation "φ" => Matrix.GeneralLinearGroup.map

def tensor (R : Test) : (G).affinePoints R ≃* GL (Fin n) (E ⊗[F] R) :=
  (AffineWeil.pointsEquiv F E (H) R).trans
    (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E)
      (CommAlgCat.of E (E ⊗[F] R)))

theorem tensor_map {R S : Test} (a : R ⟶ S) (x : (G).affinePoints R) :
    tensor F E n S ((G).affinePointMap a x) =
      φ (Algebra.TensorProduct.lTensor (S := E) E a.hom).toRingHom (tensor F E n R x) := by
  unfold tensor
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  refine (congrArg (GeneralLinear.affinePointsEquiv (Fin n) (CommRingCat.of E)
    (CommAlgCat.of E (E ⊗[F] S)))
    (AffineWeil.pointsEquiv_naturality F E (H) a.hom x)).trans ?_
  exact GeneralLinear.affinePointsEquiv_naturality (n := Fin n) (R := CommRingCat.of E)
    (CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := E) E a.hom))
    (AffineWeil.pointsEquiv F E (H) R x)

omit [FiniteDimensional F E] in
def onTensor (R : Test) : E ⊗[F] R →+* E ⊗[F] R :=
  (Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F R)).toRingHom

omit [FiniteDimensional F E] in
theorem onTensor_natural {R S : Test} (a : R ⟶ S) (x : E ⊗[F] R) :
    onTensor F E σ S (Algebra.TensorProduct.lTensor (S := E) E a.hom x) =
      Algebra.TensorProduct.lTensor (S := E) E a.hom (onTensor F E σ R x) := by
  induction x with
  | tmul b r => simp [onTensor]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- Field conjugation on the first tensor factor followed by the pinned twist. -/
def onPoints (R : Test) : (G).affinePoints R →* (G).affinePoints R :=
  (tensor F E n R).symm.toMonoidHom.comp ((pinnedMatrix n _).toMonoidHom.comp
    ((φ (onTensor F E σ R)).comp (tensor F E n R).toMonoidHom))

theorem tensor_onPoints (R : Test) (x : (G).affinePoints R) :
    tensor F E n R (onPoints F E n σ R x) =
      pinnedMatrix n _ (φ (onTensor F E σ R) (tensor F E n R x)) :=
  (tensor F E n R).apply_symm_apply _

theorem onPoints_map {R S : Test} (a : R ⟶ S) (x : (G).affinePoints R) :
    onPoints F E n σ S ((G).affinePointMap a x) =
      (G).affinePointMap a (onPoints F E n σ R x) := by
  apply (tensor F E n S).injective
  rw [tensor_onPoints, tensor_map, tensor_map, tensor_onPoints, ← pinnedMatrix_map]
  apply congrArg (pinnedMatrix n _)
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply]
  exact onTensor_natural F E σ a _

def transformation : (G).affinePointFunctor ⟶ (G).affinePointFunctor where
  app R := GrpCat.ofHom (onPoints F E n σ R)
  naturality R S a := by
    ext x
    exact onPoints_map F E n σ a x

omit [FiniteDimensional F E] in
theorem onTensor_sq (hσ : Function.Involutive σ) (R : Test) (x : E ⊗[F] R) :
    onTensor F E σ R (onTensor F E σ R x) = x := by
  induction x with
  | tmul b r => simp [onTensor, hσ b]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem onPoints_sq (hσ : Function.Involutive σ) (R : Test) (x : (G).affinePoints R) :
    onPoints F E n σ R (onPoints F E n σ R x) = x := by
  apply (tensor F E n R).injective
  rw [tensor_onPoints, tensor_onPoints, ← pinnedMatrix_map, pinnedMatrix_involutive]
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply]
  exact onTensor_sq F E σ hσ R _

theorem transformation_sq (hσ : Function.Involutive σ) :
    transformation F E n σ ≫ transformation F E n σ = 𝟙 (G).affinePointFunctor := by
  ext R x
  exact onPoints_sq F E n σ hσ R x

open Langlands.AlgebraicGeometry.PointTopology

instance affine : IsAffine (G).X.left :=
  affineWeilRestriction_isAffine F E (H).X

instance finiteType : LocallyOfFiniteType (G).X.hom :=
  affineWeilRestriction_locallyOfFiniteType F E (H).X

def twist (hσ : Function.Involutive σ) : (G) ≅ (G) :=
  AffinePointComparison.iso ⟨transformation F E n σ, transformation F E n σ,
    transformation_sq F E n σ hσ, transformation_sq F E n σ hσ⟩

local notation "UnitRing" => CommAlgCat.of (CommRingCat.of F) F

theorem coordinates_eq (x : rationalPoints (G)) :
    coordinates F E n x = φ (Algebra.TensorProduct.rid F E E).toAlgHom.toRingHom
      (tensor F E n (UnitRing) (rationalCoeffEquiv F (G) x)) :=
  GeneralLinear.affinePointsEquiv_naturality (n := Fin n) (R := CommRingCat.of E)
    (CommAlgCat.ofHom (Algebra.TensorProduct.rid F E E).toAlgHom)
    (AffineWeil.pointsEquiv F E (H) F (rationalCoeffEquiv F (G) x))

omit [FiniteDimensional F E] in
theorem specialize (x : E ⊗[F] F) :
    Algebra.TensorProduct.rid F E E (onTensor F E σ (UnitRing) x) =
      σ (Algebra.TensorProduct.rid F E E x) := by
  induction x with
  | tmul b r => simp [onTensor, Algebra.smul_def]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

theorem twist_map (hσ : Function.Involutive σ) (x : rationalPoints (G)) :
    rationalCoeffEquiv F (G) (rationalPoints.map (twist F E n σ hσ).hom x) =
      onPoints F E n σ (UnitRing) (rationalCoeffEquiv F (G) x) := by
  rw [rationalCoeffEquiv_map, affinePointsTarget_apply]
  exact AffinePointComparison.map_points (transformation F E n σ) (UnitRing)
    (rationalCoeffEquiv F (G) x)

theorem coordinates_twist (hσ : Function.Involutive σ) (x : rationalPoints (G)) :
    coordinates F E n (rationalPoints.map (twist F E n σ hσ).hom x) =
      pinnedMatrix n E (φ σ.toRingEquiv.toRingHom (coordinates F E n x)) := by
  rw [coordinates_eq, coordinates_eq, twist_map, tensor_onPoints, ← pinnedMatrix_map]
  apply congrArg (pinnedMatrix n E)
  apply Units.ext
  ext i j
  simp only [Matrix.GeneralLinearGroup.map_apply]
  exact specialize F E σ _

theorem killed (hσ : Function.Involutive σ) :
    HeckeCentralPower.Killed (twist F E n σ hσ) n :=
  HeckeCentralPower.matrix (twist F E n σ hσ) σ (coordinates F E n)
    (determinant F E n) (determinant_eval F E n) (coordinates_twist F E n σ hσ)

theorem killed_of_eq (hσ : Function.Involutive σ) {θ : (G) ≅ (G)}
    (hw : θ = twist F E n σ hσ) : HeckeCentralPower.Killed θ n :=
  Eq.mpr (congrArg (fun t : (G) ≅ (G) => HeckeCentralPower.Killed t n) hw)
    (killed F E n σ hσ)

end Twist

end Langlands.Stabilization.Global.HeckeWeilPower

namespace Langlands.Stabilization.Global
open HeckeWeilPower Spectral

/-- Central normalization on the conjugate pinned restriction of scalars. -/
def HeckeWeilPowerStatement : Prop :=
  ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [NumberField F] (n : ℕ) [IsAffineHom (group F E n).X.hom]
    (σ : E ≃ₐ[F] E) (hσ : Function.Involutive σ), 0 < n →
    ∀ {T : AdelicTwist F (group F E n)} (D : HeckeData F (group F E n))
      (M : AdelicDiscreteModel T),
      (∀ x, D.θ x = Langlands.TraceFormula.AdelicGroupAutomorphism.adelicAut F T.theta x) →
      T.theta.asIso = HeckeWeilPower.twist F E n σ hσ →
      HeckeCentralPower.Killed T.theta.asIso n ∧ HeckeCentralPower.Conclusion D M

end Langlands.Stabilization.Global
