import Langlands.Endoscopy.Real.ProductCMFamily
import Langlands.Endoscopy.Real.CMQuadraticParity
import Langlands.ClassFieldTheory.Global.Artin.FiniteArtinUnramified
import Langlands.ClassFieldTheory.Global.Artin.IdeleNormComparison
import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.Global.AdelicFunctoriality.AlmostEverywhereSplitNormProof

/-! # Quadratic Artin determinants of the auxiliary planes -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM

open Global Global.AdelicFunctoriality ClassFieldTheory.Global ClassFieldTheory.Global.Artin
open scoped Global.AdelicFunctoriality.FiniteExtension

universe u v
variable {K : Type u} [Field K] [NumberField K]

namespace AuxiliaryField

variable (L : AuxiliaryField K)

local instance : IsAbelianGalois K L.E where
  is_comm := ⟨fun x y => (IsCyclic.commGroup (α := L.E ≃ₐ[K] L.E)).mul_comm x y⟩

open private quadraticGaloisSign from Langlands.ClassFieldTheory.Global.QuadraticIdeleNormObstruction

/-- The sign of the arithmetic Artin symbol of the quadratic extension. -/
def determinant : HeckeCharacter K :=
  let : TopologicalSpace (L.E ≃ₐ[K] L.E) := ⊥
  let ε : (L.E ≃ₐ[K] L.E) →ₜ* ℂˣ := {
    toMonoidHom := (quadraticGaloisSign K L.E).toHomUnits
    continuous_toFun := continuous_of_discreteTopology }
  ε.comp (arithmeticFiniteArtinBot K L.E)

theorem determinant_apply (x : IdeleClasses K) :
    (L.determinant x : ℂ) = if arithmeticFiniteArtin K L.E x = 1 then 1 else -1 := rfl

theorem determinant_eq_one (x : IdeleClasses K) :
    L.determinant x = 1 ↔ arithmeticFiniteArtin K L.E x = 1 := by
  rw [← Units.val_inj, determinant_apply]
  split <;> simp_all
  norm_num

theorem determinant_normKernel : L.determinant.HasNormKernel L.E := by
  intro x
  rw [determinant_eq_one, ← MonoidHom.mem_ker, arithmeticFiniteArtin_ker_ideleClassNorm]
  rfl

theorem determinant_sq : L.determinant ^ 2 = 1 := by
  have h := L.determinant_normKernel.isTrivialOnNorm.pow_finrank_eq_one L.E
  rwa [Algebra.IsQuadraticExtension.finrank_eq_two] at h

variable (v : FinitePlace K)

theorem determinant_finite (x : (FiniteCompletion K v)ˣ) :
    (L.determinant.finiteComponent v x : ℂ) = Unitary.omegaFin K L.E v x := by
  change (L.determinant (finiteClassInclusion K v x) : ℂ) = _
  rw [determinant_apply, arithmeticFiniteArtin_apply,
    nyllIdeleClassEquiv_symm_finiteClassInclusion]
  rfl

theorem determinant_local_kernel (q : FinitePlacesAbove L.E v) :
    (L.determinant.finiteComponent v).toMonoidHom.ker =
      (FiniteExtension.localUnitNorm v q.1).toMonoidHom.range :=
  HeckeCharacter.finiteComponent_ker_eq_localNorm v q.1 L.determinant_normKernel

theorem determinant_of_split (h : L.Split v) : L.determinant.finiteComponent v = 1 := by
  let q := placeAbove L.E v
  apply ContinuousMonoidHom.ext
  intro x
  change x ∈ (L.determinant.finiteComponent v).toMonoidHom.ker
  rw [L.determinant_local_kernel v q]
  exact ⟨_, localNorm_units_completionMap_of_finrank_eq_one v q.1 (h q) x⟩

theorem determinant_unramified : Unramified (L.determinant.finiteComponent v) ↔
    v ∉ L.ramified := by
  rw [L.notMem_ramified]
  simp only [Ideal.ramificationIdx_eq_one_iff]
  rw [← arithmeticFiniteArtin_finiteClassInclusion_units_eq_one_iff]
  constructor
  · intro h x hx
    apply (L.determinant_eq_one _).mp
    exact h ((Submonoid.ofClass (v.adicCompletionIntegers K)).unitsEquivUnitsType ⟨x, hx⟩)
  · intro h a
    apply (L.determinant_eq_one _).mpr
    exact h _ ⟨a.val.property, a.inv.property⟩

theorem pair_ramified (a : ℂˣ) (j : Fin 2) :
    ¬ Unramified (planePair v a (L.determinant.finiteComponent v) j) ↔
      j = 1 ∧ v ∈ L.ramified := by
  rw [planePair_unramified, L.determinant_unramified]
  fin_cases j <;> simp

private theorem compare_infinite (w : InfinitePlace K) (x : w.Completionˣ) :
    nyllIdeleClassEquiv K (IdeleGroup.infinitePlaceIdeleClass w x) =
      infiniteClassInclusion K w x := by
  rw [nyllIdeleClassEquiv_apply]
  change ideleClassMap K (IdeleGroup.equivAdeleRingUnits (IdeleGroup.infinitePlaceIdele w x)) =
    ideleClassMap K (infiniteIdeleInclusion K w x)
  apply congrArg (ideleClassMap K)
  apply (ideleProductEquiv K).injective
  apply Prod.ext
  · apply Units.ext
    funext u
    change ((Pi.mulSingle (M := fun t : InfinitePlace K => t.Completionˣ) w x u).val) =
      Pi.mulSingle (M := fun t : InfinitePlace K => t.Completion) w x.val u
    by_cases h : u = w
    · subst u
      simp
    · rw [Pi.mulSingle_eq_of_ne h, Pi.mulSingle_eq_of_ne h]
      rfl
  · exact map_one (IdeleGroup.finiteEquivFiniteAdeleUnits (K := K))

theorem determinant_infinite (w : InfinitePlace K) (x : w.Completionˣ) :
    (L.determinant (infiniteClassInclusion K w x) : ℂ) = Unitary.omegaArch K L.E w x := by
  rw [determinant_apply, arithmeticFiniteArtin_apply, ← compare_infinite,
    ContinuousMulEquiv.symm_apply_apply]
  rfl

variable [NumberField.IsTotallyReal K]

theorem determinant_real (w : InfinitePlace K) (x : w.Completionˣ) :
    L.determinant (infiniteClassInclusion K w x) =
      if realChart w x.val < 0 then -1 else 1 := by
  have hp (y : w.Completionˣ) (hy : 0 ≤ realChart w y.val) :
      L.determinant (infiniteClassInclusion K w y) = 1 := by
    let z := (realChart w).symm (Real.sqrt (realChart w y.val))
    have hz : z ^ 2 = y.val := by
      apply (realChart w).injective
      rw [map_pow, show realChart w z = _ from (realChart w).apply_symm_apply _,
        Real.sq_sqrt hy]
    have hz0 : z ≠ 0 := fun h => y.ne_zero (by rw [← hz, h]; norm_num)
    let a := Units.mk0 z hz0
    rw [← show a ^ 2 = y from Units.ext (by rw [sq]; exact (sq z).symm.trans hz),
      map_pow, map_pow, ← ContinuousMonoidHom.pow_apply, L.determinant_sq]
    rfl
  split
  · next h =>
      have hn : L.determinant (infiniteClassInclusion K w (-1)) = -1 := by
        apply Units.ext
        rw [determinant_infinite]
        exact quadraticIdeleNormSign_infinitePlaceIdele_neg_one K L.E w
          (NumberField.InfinitePlace.isRamified_iff.mpr
            ⟨NumberField.IsTotallyComplex.isComplex _, NumberField.IsTotallyReal.isReal _⟩)
      have he := hp (-x) (by rw [Units.val_neg, map_neg]; exact neg_nonneg.mpr h.le)
      calc
        _ = L.determinant (infiniteClassInclusion K w (-1 * -x)) := by simp
        _ = -1 := by rw [map_mul, map_mul, hn, he, mul_one]
  · next h => exact hp x (le_of_not_gt h)

end AuxiliaryField

namespace Family

variable {I : Type v} (F : Family K I) (v : FinitePlace K)

theorem determinant_sparse :
    {i | ¬ Unramified ((F.ext i).determinant.finiteComponent v)}.Subsingleton := by
  simp only [AuxiliaryField.determinant_unramified, not_not]
  exact F.sparse v

theorem pairs_sparse (a : I → ℂˣ) :
    {p : I × Fin 2 | ¬ Unramified (planePair v (a p.1)
      ((F.ext p.1).determinant.finiteComponent v) p.2)}.Subsingleton :=
  planePairs_sparse v a (fun i => (F.ext i).determinant.finiteComponent v)
    (F.determinant_sparse v)

theorem determinant_injective : Function.Injective fun i => (F.ext i).determinant := by
  intro i j h
  have hi : ¬ Unramified ((F.ext i).determinant.finiteComponent (F.ext i).p) := by
    rw [AuxiliaryField.determinant_unramified, not_not]
    exact (F.ext i).p_mem
  apply F.determinant_sparse (F.ext i).p hi
  rw [show (F.ext i).determinant = (F.ext j).determinant from h] at hi
  exact hi

end Family
end Langlands.Endoscopy.Real.ProductGlobalization.CM
