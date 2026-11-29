import Langlands.BruhatTits.IntegralModels.WeilLieCoordinates
import Langlands.GroupScheme.IntegralModel.LieLattice

/-! # Tangent coordinates and base change of multiplicative Weil restriction -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.WeilGm

variable (A K C B : Type u) [CommRing A] [Field K] [Algebra A K]
  [CommRing C] [Algebra A C] [Module.Finite A C] [Module.Projective A C]
  [CommRing B] [Algebra K B] [Module.Finite K B]
  (e : K ⊗[A] C ≃ₐ[K] B)

local notation "baseA" => CommRingCat.of A
local notation "baseK" => CommRingCat.of K
local notation "W" => groupScheme (CommRingCat.of A) C
local notation "W'" => groupScheme (CommRingCat.of K) B

private theorem affineUnitsEquiv_of_baseChange (S : Type u) [CommRing S]
    [Algebra A S] [Algebra K S] [IsScalarTower A K S]
    (x : Lie.AffinePoints ((GroupScheme.baseChange (baseMap baseA baseK)).obj W) S) :
    (affineUnitsEquiv baseK B (CommAlgCat.of K S)
      ((x ≫ (algebraBaseChangeIso baseA baseK C).hom.hom.hom) ≫ (congrIso e).hom.hom.hom)).val =
    Algebra.TensorProduct.congr e (AlgEquiv.refl (R := K) (A₁ := S))
      (baseChangeTensorEquiv A K C S
        (affineUnitsEquiv baseA C (CommAlgCat.of A S)
          (Lie.affineBaseChangeEquiv A K W S x)).val) := by
  let T := (algSpec baseK).obj (op (CommAlgCat.of K S))
  let U := (algSpec baseA).obj (op (CommAlgCat.of A S))
  let : Algebra K (restrictedSections baseA baseK T) := restrictedSectionsAlgebra baseA baseK T
  let : IsScalarTower A K (restrictedSections baseA baseK T) :=
    restrictedSectionsScalarTower baseA baseK T
  let a := (Lie.affineBaseTestIso A K S).inv
  let y := GroupScheme.baseChangePointsEquiv (baseMap baseA baseK) W T x
  let z := (x ≫ (algebraBaseChangeIso baseA baseK C).hom.hom.hom) ≫ (congrIso e).hom.hom.hom
  let cA := (Corepresented.affineSectionsIso (R := baseA) (CommAlgCat.of A S)).hom.hom
  let cK := (Corepresented.affineSectionsIso (R := baseK) (CommAlgCat.of K S)).hom.hom
  have hA := Corepresented.map_affineSectionsIso_pointsEquiv
    (functor baseA C) (corepresentableBy baseA C) (CommAlgCat.of A S) (a ≫ y)
  have hK := Corepresented.map_affineSectionsIso_pointsEquiv
    (functor baseK B) (corepresentableBy baseK B) (CommAlgCat.of K S) z
  change Units.map (Algebra.TensorProduct.lTensor (S := C) C cA).toMonoidHom
      (pointsEquiv baseA C U (a ≫ y)) = affineUnitsEquiv baseA C (CommAlgCat.of A S) (a ≫ y) at hA
  change Units.map (Algebra.TensorProduct.lTensor (S := B) B cK).toMonoidHom
      (pointsEquiv baseK B T z) = affineUnitsEquiv baseK B (CommAlgCat.of K S) z at hK
  change (affineUnitsEquiv baseK B (CommAlgCat.of K S) z).val =
    Algebra.TensorProduct.congr e (AlgEquiv.refl (R := K) (A₁ := S))
      (baseChangeTensorEquiv A K C S (affineUnitsEquiv baseA C (CommAlgCat.of A S) (a ≫ y)).val)
  rw [← hK, ← hA, pointsEquiv_naturality baseA C a y]
  dsimp only [z]
  rw [congrIso_hom_points, algebraBaseChangeIso_hom_points baseA baseK C T x]
  have hc (r : ((algΓ baseK).obj T).unop) :
      cA (((algΓ baseA).map a).unop.hom r) = cK r := by
    change cA.toRingHom (((algΓ baseA).map a).unop.hom r) = cK.toRingHom r
    rw [show cA.toRingHom = _ from Corepresented.affineSectionsIso_hom_ringHom _,
      show cK.toRingHom = _ from Corepresented.affineSectionsIso_hom_ringHom _]
    change (Scheme.ΓSpecIso (CommRingCat.of S)).hom
      (Scheme.Hom.appTop (𝟙 (Spec (CommRingCat.of S))) r) =
      (Scheme.ΓSpecIso (CommRingCat.of S)).hom r
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply]
  let w := (pointsEquiv baseA C _ y).val
  change Algebra.TensorProduct.lTensor (S := B) B cK
      (Algebra.TensorProduct.congr e AlgEquiv.refl
        (baseChangeTensorEquiv A K C (restrictedSections baseA baseK T) w)) =
    Algebra.TensorProduct.congr e AlgEquiv.refl
      (baseChangeTensorEquiv A K C S
        (Algebra.TensorProduct.lTensor (S := C) C cA
          (Algebra.TensorProduct.lTensor (S := C) C ((algΓ baseA).map a).unop.hom w)))
  induction w using TensorProduct.inductionOn with
  | tmul b r =>
    simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
      baseChangeTensorEquiv_tmul, Algebra.TensorProduct.congr_apply, hc]
    rfl
  | add b b' hb hb' => simp only [map_add, hb, hb']

omit [Module.Finite A C] [Module.Projective A C] [Module.Finite K B] in
private theorem tensorTo_baseChange_snd (z : C ⊗[A] DualNumber A) :
    (DualNumberBaseChange.tensorTo K B
      (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := K) (A₁ := DualNumber K))
        (baseChangeTensorEquiv A K C (DualNumber K)
          (Algebra.TensorProduct.lTensor (S := C) C
            (GeneralLinear.DualNumber.coefficientAlgMap (R := baseA) (Algebra.ofId A K)) z)))).snd =
      e (1 ⊗ₜ (DualNumberBaseChange.tensorTo A C z).snd) := by
  induction z using TensorProduct.inductionOn with
  | tmul b d =>
    simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
      baseChangeTensorEquiv_tmul, Algebra.TensorProduct.congr_apply,
      DualNumberBaseChange.tensorTo_tmul, DualNumber.snd_mul, TrivSqZeroExt.snd_inl,
      TrivSqZeroExt.fst_inl, GeneralLinear.DualNumber.coefficientMap_snd, zero_mul, add_zero]
    change e ((1 : K) ⊗ₜ[A] b) * algebraMap K B (algebraMap A K d.snd) =
      e (1 ⊗ₜ[A] (b * algebraMap A C d.snd))
    rw [← e.commutes (algebraMap A K d.snd), ← map_mul]
    congr 1
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one, Algebra.algebraMap_self_apply, mul_comm b (algebraMap A C d.snd)]
    simpa only [Algebra.smul_def, mul_one] using
      (TensorProduct.smul_tmul (R := A) d.snd (1 : K) b)
  | add z z' hz hz' =>
    simp only [map_add, TrivSqZeroExt.snd_add, TensorProduct.tmul_add, hz, hz']

/-- Base change of a tangent vector extends its Weil coefficient. -/
theorem lieCoefficientEquiv_baseChange (X : Additive (lieKernel W A)) :
    lieCoefficientEquiv K B
      (lieKernelLinearEquiv (algebraBaseChangeIso baseA baseK C ≪≫ congrIso e) K
        ((Lie.kernelBaseChangeLinearEquiv A K W K).symm
          (lieKernelMapLinear W (Algebra.ofId A K) X))) =
      e (1 ⊗ₜ lieCoefficientEquiv A C X) := by
  let Y := lieKernelMapLinear W (Algebra.ofId A K) X
  let Z := (Lie.kernelBaseChangeLinearEquiv A K W K).symm Y
  have hZ : Lie.affineBaseChangeEquiv A K W (DualNumber K) Z.toMul.val =
      Y.toMul.val :=
    congrArg (fun P : Additive (lieKernel W K) => P.toMul.val)
      ((Lie.kernelBaseChangeLinearEquiv A K W K).apply_symm_apply Y)
  change (DualNumberBaseChange.tensorTo K B
      (affineUnitsEquiv baseK B (CommAlgCat.of K (DualNumber K))
        (Z.toMul.val ≫ (algebraBaseChangeIso baseA baseK C ≪≫ congrIso e).hom.hom.hom)).val).snd =
      e (1 ⊗ₜ (DualNumberBaseChange.tensorTo A C
        (affineUnitsEquiv baseA C (CommAlgCat.of A (DualNumber A)) X.toMul.val).val).snd)
  simp only [Iso.trans_hom, Grp.comp_hom_hom, ← Category.assoc]
  rw [affineUnitsEquiv_of_baseChange A K C B e, hZ]
  change (DualNumberBaseChange.tensorTo K B
      (Algebra.TensorProduct.congr e (AlgEquiv.refl (R := K) (A₁ := DualNumber K))
        (baseChangeTensorEquiv A K C (DualNumber K)
          (affineUnitsEquiv baseA C (CommAlgCat.of A (DualNumber K))
            (Lie.affineMap W (GeneralLinear.DualNumber.coefficientAlgMap
              (R := baseA) (Algebra.ofId A K)) X.toMul.val)).val))).snd = _
  rw [Lie.affineMap_apply, affineUnitsEquiv_naturality]
  exact tensorTo_baseChange_snd A K C B e _

variable [IsDomain A] [IsFractionRing A K]

/-- The Lie map of the integral Weil restriction extends the tangent coefficient. -/
theorem lieCoefficientEquiv_lieMap (X : (integralModel A K C B e).LieModule) :
    lieCoefficientEquiv K B (GenericLie.equiv A W' ((integralModel A K C B e).lieMap X)) =
      e (1 ⊗ₜ lieCoefficientEquiv A C X) :=
  lieCoefficientEquiv_baseChange A K C B e X

end Langlands.GroupScheme.WeilGm
