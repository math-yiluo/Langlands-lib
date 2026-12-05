import Langlands.BaseChange.CyclicInductionCentralizer
import Langlands.Global.AdelicGL
import Langlands.Global.NumberFieldAdeleTensorNorm

/-!
# Restriction of scalars over coefficient algebras

See `RestrictionMatrixBaseChange.md`.
-/

noncomputable section

open NumberField
open scoped TensorProduct

namespace Langlands.BaseChange

section Matrix

variable {R S R' S' : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [CommRing R'] [CommRing S'] [Algebra R' S'] {d m : ℕ}

/-- In the basis `b`, replace each matrix entry by its multiplication matrix. -/
def restrictionMatrixOver (b : Module.Basis (Fin d) R S) (m : ℕ) :
    Matrix (Fin m) (Fin m) S →ₐ[R] Matrix (Fin (m * d)) (Fin (m * d)) R :=
  (Matrix.reindexAlgEquiv R R finProdFinEquiv).toAlgHom.comp
    ((Matrix.compAlgEquiv (Fin m) (Fin d) R R).toAlgHom.comp
      (Algebra.leftMulMatrix b).mapMatrix)

/-- Restriction of scalars on the units of the matrix algebras. -/
def restrictionOver (b : Module.Basis (Fin d) R S) (m : ℕ) :
    GeneralLinear m S →* GeneralLinear (m * d) R :=
  Units.map (restrictionMatrixOver b m).toMonoidHom

theorem restrictionMatrixOver_entry (b : Module.Basis (Fin d) R S)
    (A : Matrix (Fin m) (Fin m) S) (i j : Fin m) (k l : Fin d) :
    restrictionMatrixOver b m A (finProdFinEquiv (i, k)) (finProdFinEquiv (j, l)) =
      b.repr (A i j * b l) k := by
  let e : Fin m × Fin d ≃ Fin (m * d) := finProdFinEquiv
  change (Algebra.leftMulMatrix b (A (e.symm (e (i, k))).1 (e.symm (e (j, l))).1))
      (e.symm (e (i, k))).2 (e.symm (e (j, l))).2 = _
  rw [e.symm_apply_apply, e.symm_apply_apply, Algebra.leftMulMatrix_eq_repr_mul]

/-- Restriction of scalars over `R` is faithful. -/
theorem restrictionMatrixOver_injective (b : Module.Basis (Fin d) R S) :
    Function.Injective (restrictionMatrixOver b m) := by
  intro A B h
  let reindex := Matrix.reindexAlgEquiv R R
    (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d))
  let comp := Matrix.compAlgEquiv (Fin m) (Fin d) R R
  change reindex (comp (A.map (Algebra.leftMulMatrix b))) =
    reindex (comp (B.map (Algebra.leftMulMatrix b))) at h
  have h' := comp.injective (reindex.injective h)
  ext i j
  apply Algebra.leftMulMatrix_injective b
  exact congrArg (fun M : Matrix (Fin m) (Fin m) (Matrix (Fin d) (Fin d) R) => M i j) h'

/-- Restriction commutes with coefficient maps that carry a basis and its coordinates. -/
theorem restrictionMatrixOver_map
    (b : Module.Basis (Fin d) R S) (b' : Module.Basis (Fin d) R' S')
    (f : R →+* R') (g : S →+* S') (hb : ∀ l, g (b l) = b' l)
    (hcoord : ∀ x k, b'.repr (g x) k = f (b.repr x k)) (A : Matrix (Fin m) (Fin m) S) :
    restrictionMatrixOver b' m (A.map g) = (restrictionMatrixOver b m A).map f := by
  ext i j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.map_apply, restrictionMatrixOver_entry, restrictionMatrixOver_entry,
    Matrix.map_apply, ← hb, ← map_mul, hcoord]

theorem restrictionOver_map
    (b : Module.Basis (Fin d) R S) (b' : Module.Basis (Fin d) R' S')
    (f : R →+* R') (g : S →+* S') (hb : ∀ l, g (b l) = b' l)
    (hcoord : ∀ x k, b'.repr (g x) k = f (b.repr x k)) (A : GeneralLinear m S) :
    restrictionOver b' m (Matrix.GeneralLinearGroup.map g A) =
      Matrix.GeneralLinearGroup.map f (restrictionOver b m A) := by
  apply Units.ext
  exact restrictionMatrixOver_map b b' f g hb hcoord A.val

open Algebra.TensorProduct in
/-- Extension of coefficients sends the restricted matrix to its entrywise image. -/
theorem restrictionOver_baseChange (b : Module.Basis (Fin d) R S) [Algebra R R']
    (A : GeneralLinear m S) :
    restrictionOver (b.baseChange R') m
        (Matrix.GeneralLinearGroup.map (includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom A) =
      Matrix.GeneralLinearGroup.map (algebraMap R R') (restrictionOver b m A) :=
  restrictionOver_map b (b.baseChange R') (algebraMap R R')
    (includeRight : S →ₐ[R] R' ⊗[R] S).toRingHom
    (fun l => (b.baseChange_apply R' l).symm)
    (fun x k => by simp [Module.Basis.baseChange_repr_tmul, Algebra.smul_def]) A

/-- Restriction is continuous for the module topology on the extension algebra. -/
theorem continuous_restrictionOver [TopologicalSpace R] [IsTopologicalRing R]
    [TopologicalSpace S] [IsModuleTopology R S] [IsTopologicalRing S]
    (b : Module.Basis (Fin d) R S) :
    Continuous (restrictionOver b m) := by
  apply Continuous.units_map
  change Continuous (restrictionMatrixOver b m)
  apply continuous_matrix
  intro i j
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective j
  simp only [restrictionMatrixOver_entry]
  exact (IsModuleTopology.continuous_of_linearMap (b.coord k)).comp
    ((continuous_id.matrix_elem i j).mul continuous_const)

/-- Over a coefficient ring the determinant of restriction is still the norm. -/
theorem det_restrictionMatrixOver (b : Module.Basis (Fin d) R S)
    (A : Matrix (Fin m) (Fin m) S) :
    (restrictionMatrixOver b m A).det = Algebra.norm R A.det := by
  change (Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((A.map (Algebra.leftMulMatrix b)).comp (Fin m) (Fin m) (Fin d) (Fin d) R)).det = _
  rw [Matrix.det_reindex_self]
  exact (Matrix.det_det A (Algebra.leftMulMatrix b).toRingHom).symm.trans
    (Algebra.norm_eq_matrix_det b A.det).symm

end Matrix

section Adelic

open Global AdelicFunctoriality JacquetLanglands

universe u

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
  {d m : ℕ}

/-- The determinant of an adelic centralizer element of a regular rational restriction
lies in the image of the idele norm. -/
theorem exists_ideleNorm_eq_det_of_commute_restriction
    (b : Module.Basis (Fin d) K L) (t : GeneralLinear m L)
    (ht : IsRegularSemisimple (restrictionEmbedding b m t))
    (x : AdelicGL K (m * d))
    (hx : Commute x (AdelicGL.rational K (m * d) (restrictionEmbedding b m t))) :
    ∃ z : Ideles L, ideleNorm (K := K) (L := L) z = AdelicGL.determinant K (m * d) x := by
  classical
  let R := Adeles K
  let S := R ⊗[K] L
  let M := restrictionMatrixOver (b.baseChange R) m
  let T := Matrix.GeneralLinearGroup.map
    (Algebra.TensorProduct.includeRight : L →ₐ[K] S).toRingHom t
  let a := AdelicGL.rational K (m * d) (restrictionEmbedding b m t)
  have hT : M T.val = a.val := by
    exact congrArg Units.val (restrictionOver_baseChange (R' := R) b t)
  obtain ⟨v, hv⟩ := regularCyclicBasis K (m * d) (restrictionEmbedding b m t).val ht
  have hvA : IsUnit (cyclicBasisMatrix a.val (diagonal K ∘ v)) := by
    change IsUnit (cyclicBasisMatrix ((restrictionEmbedding b m t).val.map (diagonal K))
      (diagonal K ∘ v))
    rw [← cyclicBasisMatrix_map]
    exact hv.map (diagonal K).mapMatrix
  have hmatrix (y : GeneralLinear (m * d) R) (hy : Commute y a) :
      ∃ Y : Matrix (Fin m) (Fin m) S, M Y = y.val := by
    obtain ⟨c, hc⟩ := exists_sum_pow_of_commute hvA (hy.map (Units.coeHom _))
    change y.val = _ at hc
    refine ⟨∑ j : Fin (m * d), c j • T.val ^ (j : ℕ), ?_⟩
    rw [map_sum, hc]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul, M.commutes, map_pow, hT, ← Algebra.smul_def]
  obtain ⟨X, hX⟩ := hmatrix x hx
  obtain ⟨Y, hY⟩ := hmatrix x⁻¹ hx.inv_left
  have hXY : X * Y = 1 := by
    apply restrictionMatrixOver_injective (b.baseChange R)
    change M (X * Y) = M 1
    rw [map_mul, hX, hY, map_one, ← Units.val_mul, mul_inv_cancel]
    rfl
  have hYX : Y * X = 1 := by
    apply restrictionMatrixOver_injective (b.baseChange R)
    change M (Y * X) = M 1
    rw [map_mul, hX, hY, map_one, ← Units.val_mul, inv_mul_cancel]
    rfl
  let U : GeneralLinear m S := ⟨X, Y, hXY, hYX⟩
  let z := Units.map (Algebra.TensorProduct.comm K R L).toMonoidHom
    (GeneralLinear.determinant U)
  refine ⟨Units.map (numberFieldAdeleTensorEquiv K L).toMonoidHom z, ?_⟩
  rw [← numberFieldAdeleTensorNormUnits_eq]
  apply Units.ext
  change Algebra.norm R ((Algebra.TensorProduct.comm K R L).symm
    (Algebra.TensorProduct.comm K R L X.det)) = x.val.det
  rw [AlgEquiv.symm_apply_apply, ← det_restrictionMatrixOver (b.baseChange R), hX]

end Adelic

end Langlands.BaseChange
