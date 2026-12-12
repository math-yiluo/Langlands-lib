import Langlands.Representation.Archimedean.ComplexJacquetTranslationMinors
import Langlands.Representation.Archimedean.GKModuleTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationTensor
import Langlands.Representation.RealReductive.FiniteTranslationRepresentation
import Langlands.Representation.RealReductive.Vogan.BlockRealThetaParabolic

/-! # The finite translation module on the real group -/

set_option autoImplicit false

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.RealReductive HarishChandraPair
open scoped TensorProduct Matrix.Norms.Operator
open Module
open private translationWedgeBasis wedgeTranslationRep from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationTensor
attribute [local instance 100] LieRing.ofAssociativeRing

private theorem continuous_minorMat {n p : ℕ} (a b : TranslationSubset n p) :
    Continuous fun M : Matrix (Fin n) (Fin n) ℂ => JacquetTranslation.minorMat M a b := by
  simp only [JacquetTranslation.minorMat_apply, Matrix.det_apply, Matrix.of_apply,
    Units.smul_def, zsmul_eq_mul]
  exact continuous_finsetSum _ fun π _ => continuous_const.mul
    (continuous_finsetProd _ fun i _ =>
      (continuous_apply (JacquetTranslation.enum b i)).comp
        (continuous_apply (JacquetTranslation.enum a (π i))))

set_option maxHeartbeats 1300000 in
private theorem translationTensorMatrix {n p m : ℕ} (g : Langlands.GeneralLinear n ℂ)
    (a b : TranslationTensorIndex n p m) :
    (translationTensorBasis n p m).repr (translationTensorRep n p m g
      (translationTensorBasis n p m b)) a =
      ∏ j, JacquetTranslation.minorMat (g : Matrix (Fin n) (Fin n) ℂ) (a j).1 (b j).1 *
        JacquetTranslation.minorMat (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) (b j).2 (a j).2 := by
  let w := translationWedgeBasis n p
  rw [translationTensorBasis, Basis.piTensorProduct_apply]
  change (Basis.piTensorProduct (fun _ : Fin m => w.tensorProduct w.dualBasis)).repr
    (PiTensorProduct.map (fun _ : Fin m => ((wedgeTranslationRep n p).tprod
      (wedgeTranslationRep n p).dual) g) (PiTensorProduct.tprod ℂ _)) a = _
  rw [PiTensorProduct.map_tprod, Basis.piTensorProduct_repr_tprod_apply]
  apply Finset.prod_congr rfl
  intro j _
  simp only [Representation.tprod_apply, Basis.tensorProduct_apply', TensorProduct.map_tmul]
  rw [← (show ((a j).1, (a j).2) = a j from Prod.mk.eta),
    Basis.tensorProduct_repr_tmul_apply, Basis.dualBasis_repr,
    Representation.dual_apply, Module.Dual.transpose_apply, Basis.coe_dualBasis]
  have h (G : Langlands.GeneralLinear n ℂ) (i k : TranslationSubset n p) :
      w.repr (wedgeTranslationRep n p G (w k)) i = JacquetTranslation.minorMat (↑G) i k := by
    rw [JacquetTranslation.minorMat, LinearMap.toMatrix_apply]
    rfl
  simp only [LinearMap.comp_apply, smul_eq_mul, Basis.coord_apply]
  change w.repr (wedgeTranslationRep n p g⁻¹ (w (a j).2)) (b j).2 *
      w.repr (wedgeTranslationRep n p g (w (b j).1)) (a j).1 = _
  rw [h, h, mul_comm]

private theorem continuous_translationTensorMatrix {n p m : ℕ} (a b : TranslationTensorIndex n p m) :
    Continuous fun g : Langlands.GeneralLinear n ℂ =>
      (translationTensorBasis n p m).repr (translationTensorRep n p m g
        (translationTensorBasis n p m b)) a := by
  simp only [translationTensorMatrix]
  exact continuous_finsetProd _ fun j _ =>
    ((continuous_minorMat (a j).1 (b j).1).comp Units.continuous_val).mul
      ((continuous_minorMat (b j).2 (a j).2).comp Units.continuous_coe_inv)

/-- The homomorphism of matrix groups in the paired basis. -/
def realTranslationMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) :
    Langlands.GeneralLinear n ℝ →* Langlands.GeneralLinear n ℂ where
  toFun := glRealPairedMatrixUnit σ hσ
  map_one' := by simp [glRealPairedMatrixUnit]
  map_mul' x y := by simp [glRealPairedMatrixUnit, mul_assoc]

theorem continuous_realTranslationMatrix {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : Function.Involutive σ) : Continuous (realTranslationMatrix σ hσ) := by
  have h : Continuous fun g : Langlands.GeneralLinear n ℝ =>
      (realTranslationMatrix σ hσ g : Matrix (Fin n) (Fin n) ℂ) := by
    simp only [realTranslationMatrix, MonoidHom.coe_mk, OneHom.coe_mk, glRealPairedMatrixUnit_val]
    have hmap : Continuous fun g : Langlands.GeneralLinear n ℝ =>
        (g : Matrix (Fin n) (Fin n) ℝ).map Complex.ofReal := by
      apply continuous_pi
      intro i
      apply continuous_pi
      intro j
      have hentry : Continuous fun M : Matrix (Fin n) (Fin n) ℝ => M i j :=
        (continuous_apply j).comp (continuous_apply i)
      exact Complex.continuous_ofReal.comp (hentry.comp Units.continuous_val)
    exact (continuous_const.mul hmap).mul continuous_const
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simpa only [Function.comp_def, map_inv] using h.comp continuous_inv

/-- The exterior tensor written in its exterior and dual exterior basis. -/
def translationCoordinates (n p m : ℕ) :
    TranslationTensor n p m ≃ₗ[ℂ] (TranslationTensorIndex n p m → ℂ) :=
  (translationTensorBasis n p m).equivFun

private def coordinateAction {n : ℕ} (p m : ℕ) (σ : Equiv.Perm (Fin n))
    (hσ : Function.Involutive σ) :
    Langlands.GeneralLinear n ℝ →* ((TranslationTensorIndex n p m → ℂ) →L[ℂ]
      (TranslationTensorIndex n p m → ℂ)) where
  toFun g := LinearMap.toContinuousLinearMap
    ((translationCoordinates n p m).conj (translationTensorRep n p m (realTranslationMatrix σ hσ g)))
  map_one' := by ext v : 1; simp
  map_mul' x y := by ext v : 1; simp [LinearEquiv.conj_apply]

private theorem coordinateAction_apply {n p m : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : Function.Involutive σ) (g : Langlands.GeneralLinear n ℝ)
    (v : TranslationTensor n p m) :
    coordinateAction p m σ hσ g (translationCoordinates n p m v) =
      translationCoordinates n p m (translationTensorRep n p m (realTranslationMatrix σ hσ g) v) := by
  change (translationCoordinates n p m)
    (translationTensorRep n p m (realTranslationMatrix σ hσ g)
      ((translationCoordinates n p m).symm ((translationCoordinates n p m) v))) = _
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1300000 in
private theorem coordinateAction_continuous {n p m : ℕ} (σ : Equiv.Perm (Fin n))
    (hσ : Function.Involutive σ) : IsJointlyContinuous (coordinateAction p m σ hσ) := by
  let b := Pi.basisFun ℂ (TranslationTensorIndex n p m)
  have h : ∀ j, Continuous fun g : Langlands.GeneralLinear n ℝ => coordinateAction p m σ hσ g (b j) := by
    intro j
    apply continuous_pi
    intro i
    have hb : b j = translationCoordinates n p m (translationTensorBasis n p m j) := by
      ext a
      classical
      simp [b, translationCoordinates, Pi.single_apply, eq_comm]
    have hEntry (g : Langlands.GeneralLinear n ℝ) :
        coordinateAction p m σ hσ g (b j) i =
          (translationTensorBasis n p m).repr (translationTensorRep n p m (realTranslationMatrix σ hσ g)
            (translationTensorBasis n p m j)) i := by
      rw [hb]
      exact congrFun (coordinateAction_apply σ hσ g (translationTensorBasis n p m j)) i
    rw [funext hEntry]
    exact (continuous_translationTensorMatrix (n := n) (p := p) (m := m) i j).comp
      (continuous_realTranslationMatrix σ hσ)
  have heq : (fun z : Langlands.GeneralLinear n ℝ × (TranslationTensorIndex n p m → ℂ) =>
      coordinateAction p m σ hσ z.1 z.2) = fun z =>
        ∑ j, z.2 j • coordinateAction p m σ hσ z.1 (b j) := by
    funext z
    conv_lhs => rw [← b.sum_repr z.2]
    simp only [map_sum, map_smul, b, Pi.basisFun_repr]
  rw [IsJointlyContinuous, heq]
  exact continuous_finsetSum _ fun j _ =>
    ((continuous_apply j).comp continuous_snd).smul ((h j).comp continuous_fst)

private abbrev translationFrechet {n : ℕ} (p m : ℕ) (σ : Equiv.Perm (Fin n))
    (hσ : Function.Involutive σ) : FrechetRepresentation (Langlands.GeneralLinear n ℝ) where
  Space := TranslationTensorIndex n p m → ℂ
  locallyConvexSpace := by
    have he : (Module.restrictScalars ℝ ℂ (TranslationTensorIndex n p m → ℂ) :
        Module ℝ (TranslationTensorIndex n p m → ℂ)) = Pi.module _ _ _ := by
      refine Module.ext' _ _ fun r f => ?_
      funext i
      change (r : ℂ) * f i = r • f i
      rw [Complex.real_smul]
    rw [he]
    exact NormedSpace.toLocallyConvexSpace
  action := coordinateAction p m σ hσ
  continuous_action := coordinateAction_continuous σ hσ

private theorem translationHarishChandraSpace_eq_top {n : ℕ} (p m : ℕ)
    (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) :
    harishChandraSpace (glReal n) (translationFrechet p m σ hσ) = ⊤ := by
  let π := translationFrechet p m σ hσ
  let : FiniteDimensional ℂ π.Space :=
    inferInstanceAs (FiniteDimensional ℂ (TranslationTensorIndex n p m → ℂ))
  rw [eq_top_iff]
  intro v _
  have hK : v ∈ kFiniteVectors π.linearRepresentation (glReal n).maximalCompact :=
    (mem_kFiniteVectors_iff _ _ v).2 inferInstance
  have hAdm : IsAdmissibleLC π.action (glReal n).maximalCompact := fun _ _ _ => inferInstance
  exact ⟨hK, kFiniteVectors_le_smoothVectorsFrechet _ _ hAdm hK⟩

private def translationHarishChandraEquiv {n : ℕ} (p m : ℕ)
    (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) :
    harishChandraSpace (glReal n) (translationFrechet p m σ hσ) ≃ₗ[ℂ]
      (TranslationTensorIndex n p m → ℂ) :=
  LinearEquiv.ofTop _ (translationHarishChandraSpace_eq_top p m σ hσ)

/-- The pair module on the exterior tensor, with the complexified differentiated action. -/
abbrev realTranslationTensorPair (n p m : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ) :
    HarishChandraPair.ModuleRep (glReal n).harishChandraPair where
  Space := TranslationTensorIndex n p m → ℂ
  groupAction := (translationFrechet p m σ hσ).linearRepresentation.comp (glReal n).maximalCompact.subtype
  lieAction := transportLie (translationHarishChandraEquiv p m σ hσ)
    (harishChandraLieAction (glReal n) (translationFrechet p m σ hσ))
  isGKModule := by
    let e := translationHarishChandraEquiv p m σ hσ
    let π := translationFrechet p m σ hσ
    have h := isGKModule_transport _ (isGKModule_harishChandra (glReal n) π) e
    have hK : Langlands.Clifford.transportRep e (harishChandraKAction (glReal n) π) =
        π.linearRepresentation.comp (glReal n).maximalCompact.subtype := by
      ext k v : 2
      rfl
    rw [hK] at h
    exact h

/-- The finite-dimensional pair coefficient has the original action of the compact group. -/
def RealSegmentTranslationModuleStatement : Prop :=
  ∀ (n p m : ℕ) (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ),
    let E := realTranslationTensorPair n p m σ hσ
    Nonempty (FiniteDimensional ℂ E.Space) ∧
      ∀ k (v : TranslationTensor n p m),
        E.groupAction k (translationCoordinates n p m v) =
          translationCoordinates n p m (translationTensorRep n p m (realTranslationMatrix σ hσ k) v)

theorem realSegmentTranslationModule : RealSegmentTranslationModuleStatement := by
  intro n p m σ hσ
  exact ⟨⟨inferInstanceAs (FiniteDimensional ℂ (TranslationTensorIndex n p m → ℂ))⟩,
    fun k v => coordinateAction_apply σ hσ k v⟩

#check RealSegmentTranslationModuleStatement

end Langlands.NormalizedIntertwining.Archimedean
