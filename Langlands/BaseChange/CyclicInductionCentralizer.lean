import Langlands.BaseChange.CyclicInductionTransfer
import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof
import Langlands.ClassFieldTheory.Local.Norms

/-! # The common centralizer in cyclic automorphic induction -/

noncomputable section

namespace Langlands.BaseChange

open Langlands.JacquetLanglands

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
  {d m : ℕ} (b : Module.Basis (Fin d) F E)

/-- The determinant of the restricted matrix is the field norm of its determinant. -/
theorem det_restrictionMatrixAlgHom (A : Matrix (Fin m) (Fin m) E) :
    (restrictionMatrixAlgHom b m A).det = Algebra.norm F A.det := by
  change (Matrix.reindex finProdFinEquiv finProdFinEquiv
    ((A.map (Algebra.leftMulMatrix b)).comp (Fin m) (Fin m) (Fin d) (Fin d) F)).det = _
  rw [Matrix.det_reindex_self]
  exact (Matrix.det_det A (Algebra.leftMulMatrix b).toRingHom).symm.trans
    (Algebra.norm_eq_matrix_det b A.det).symm

/-- Restriction of scalars on matrices is faithful. -/
theorem restrictionMatrixAlgHom_injective : Function.Injective (restrictionMatrixAlgHom b m) := by
  intro A B h
  let reindex := Matrix.reindexAlgEquiv F F
    (finProdFinEquiv : Fin m × Fin d ≃ Fin (m * d))
  let comp := Matrix.compAlgEquiv (Fin m) (Fin d) F F
  change reindex (comp (A.map (Algebra.leftMulMatrix b))) =
    reindex (comp (B.map (Algebra.leftMulMatrix b))) at h
  have h' := comp.injective (reindex.injective h)
  ext i j
  apply Algebra.leftMulMatrix_injective b
  exact congrArg (fun M : Matrix (Fin m) (Fin m) (Matrix (Fin d) (Fin d) F) => M i j) h'

variable [FiniteDimensional F E]

/-- On general linear groups the determinant of restriction is the norm on units. -/
theorem determinant_restrictionEmbedding (x : GeneralLinear m E) :
    GeneralLinear.determinant (restrictionEmbedding b m x) =
      LocalClassField.normUnits F E (GeneralLinear.determinant x) := by
  apply Units.ext
  exact det_restrictionMatrixAlgHom b x.val

/-- The image of the centralizer over `E` is the full centralizer of the restricted matrix
when the latter is regular semisimple. -/
theorem glCentralizer_map_restrictionEmbedding (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ)) :
    (glCentralizer γ).map (restrictionEmbedding b m) =
      glCentralizer (restrictionEmbedding b m γ) := by
  let f := restrictionMatrixAlgHom b m
  rw [glCentralizer_eq_centralizer, glCentralizer_eq_centralizer]
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    have hComm : Commute y γ := Subgroup.mem_centralizer_singleton_iff.mp hy
    exact Subgroup.mem_centralizer_singleton_iff.mpr (hComm.map (restrictionEmbedding b m)).eq
  · intro hx
    have hComm : Commute x (restrictionEmbedding b m γ) :=
      Subgroup.mem_centralizer_singleton_iff.mp hx
    have hx' : Commute x.val (f γ.val) := hComm.map (Units.coeHom _)
    obtain ⟨a, ha⟩ := (regularMatrixCentralizerAlgebra F _ (f γ.val) hγ).2.2.2 x.val |>.mpr hx'
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective a
    rw [charpolyRootEvaluation_mk, Polynomial.aeval_algHom_apply] at ha
    let A : Matrix (Fin m) (Fin m) E := Polynomial.aeval γ.val q
    have hdet : A.det ≠ 0 := by
      intro hzero
      have hxdet := (GeneralLinear.determinant x).ne_zero
      change x.val.det ≠ 0 at hxdet
      change f A = x.val at ha
      rw [← ha, det_restrictionMatrixAlgHom b A, hzero, Algebra.norm_zero] at hxdet
      exact hxdet rfl
    let y := Matrix.GeneralLinearGroup.mkOfDetNeZero A hdet
    have hy : restrictionEmbedding b m y = x := Units.ext ha
    refine ⟨y, Subgroup.mem_centralizer_singleton_iff.mpr ?_, hy⟩
    apply Units.ext
    apply restrictionMatrixAlgHom_injective b
    change f (y.val * γ.val) = f (γ.val * y.val)
    have hy' : f y.val = x.val := ha
    rw [map_mul, map_mul, hy']
    exact hx'.eq

/-- The weight `κ ∘ det` is trivial on the common regular centralizer when `κ` has
kernel the norm subgroup. -/
theorem kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding
    (κ : Fˣ →* Circle) (hκ : κ.ker = LocalClassField.normSubgroup F E)
    (γ : GeneralLinear m E) (hγ : IsRegularSemisimple (restrictionEmbedding b m γ))
    {x : GeneralLinear (m * d) F} (hx : x ∈ glCentralizer (restrictionEmbedding b m γ)) :
    (κ.comp GeneralLinear.determinant) x = 1 := by
  rw [← glCentralizer_map_restrictionEmbedding b γ hγ] at hx
  obtain ⟨y, _, rfl⟩ := hx
  change GeneralLinear.determinant (restrictionEmbedding b m y) ∈ κ.ker
  rw [determinant_restrictionEmbedding, hκ]
  exact ⟨GeneralLinear.determinant y, rfl⟩

/-- The determinant and centralizer comparisons for the embedding used in cyclic induction. -/
def CyclicInductionCentralizerStatement : Prop :=
  ∀ (F : Type u) [Field F] (E : Type v) [Field E] [Algebra F E] [FiniteDimensional F E]
    (d m : ℕ) (b : Module.Basis (Fin d) F E),
    (∀ x : GeneralLinear m E, GeneralLinear.determinant (restrictionEmbedding b m x) =
      LocalClassField.normUnits F E (GeneralLinear.determinant x)) ∧
    ∀ γ : GeneralLinear m E, IsRegularSemisimple (restrictionEmbedding b m γ) →
      (glCentralizer γ).map (restrictionEmbedding b m) =
        glCentralizer (restrictionEmbedding b m γ) ∧
      ∀ κ : Fˣ →* Circle, κ.ker = LocalClassField.normSubgroup F E →
        ∀ x ∈ glCentralizer (restrictionEmbedding b m γ),
          (κ.comp GeneralLinear.determinant) x = 1

theorem cyclicInductionCentralizer : CyclicInductionCentralizerStatement.{u, v} := by
  intro F _ E _ _ _ d m b
  refine ⟨determinant_restrictionEmbedding b, ?_⟩
  intro γ hγ
  refine ⟨glCentralizer_map_restrictionEmbedding b γ hγ, ?_⟩
  intro κ hκ x hx
  exact kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hκ γ hγ hx

end Langlands.BaseChange
