import Langlands.ClassFieldTheory.Global.IdeleClassNormGaloisProductProof
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof
import Langlands.ClassFieldTheory.Global.CompletionTower
import Langlands.GroupScheme.Examples.SU3RootParametersQuadratic
import Langlands.Global.Adelic

/-! # The finite idele norm of a quadratic extension -/

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField

namespace Langlands.Global.AdelicFunctoriality

open Langlands.ClassFieldTheory.Global Langlands.GroupScheme.SU3Root

variable {K E F : Type*} [Field K] [NumberField K] [Field E] [NumberField E]
  [Field F] [NumberField F] [Algebra E F]

/-- The finite-adele inclusions compose in a tower of number fields. -/
theorem finiteAdeleInclusion_tower [Algebra K E] [Algebra K F] [IsScalarTower K E F]
    (x : FiniteAdeles K) :
    finiteAdeleInclusion (K := E) (L := F) (finiteAdeleInclusion (K := K) (L := E) x) =
      finiteAdeleInclusion (K := K) (L := F) x := by
  apply FiniteAdeleRing.ext
  intro v
  let w := v.under (𝓞 E)
  let p := w.under (𝓞 K)
  have : v.asIdeal.LiesOver p.asIdeal := Ideal.LiesOver.trans v.asIdeal w.asIdeal p.asIdeal
  rw [IdeleGaloisDescentProof.finiteAdeleInclusion_apply_of_liesOver _ w v,
    IdeleGaloisDescentProof.finiteAdeleInclusion_apply_of_liesOver _ p w,
    IdeleGaloisDescentProof.finiteAdeleInclusion_apply_of_liesOver _ p v]
  exact DFunLike.congr_fun (CompletionTower.completionMap_comp p w v) (x p)

variable [Algebra.IsQuadraticExtension E F] [Algebra.IsSeparable E F]

/-- Including the finite-adelic norm of an idele gives the product with
its quadratic conjugate, on the actual finite adeles. -/
theorem finiteAdeleInclusion_norm_quadratic (z : FiniteIdeles F) :
    finiteAdeleInclusion (K := E) (L := F) (finiteAdeleNorm (K := E) (z : FiniteAdeles F)) =
      (z : FiniteAdeles F) * finiteAdeleEquiv (conjugation E F).toRingEquiv z := by
  classical
  let : Fintype (F ≃ₐ[E] F) := Fintype.ofFinite _
  let x := finiteIdelesInclusion F z
  have h : ideleInclusion (ideleNorm (K := E) x) =
      ∏ σ : F ≃ₐ[E] F, ideleEquiv σ.toRingEquiv x :=
    ideleInclusion_ideleNorm_eq_prod (K := E) x
  have hu : (Finset.univ : Finset (F ≃ₐ[E] F)) = {1, conjugation E F} := by
    ext σ
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases hσ : σ = 1
    · exact Or.inl hσ
    · exact Or.inr (conjugation_unique E F σ hσ)
  rw [hu, Finset.prod_insert, Finset.prod_singleton] at h
  · change ideleInclusion (ideleNorm (K := E) x) =
      ideleEquiv (RingEquiv.refl F) x * ideleEquiv (conjugation E F).toRingEquiv x at h
    rw [ideleEquiv_refl, ContinuousMulEquiv.refl_apply] at h
    exact congrArg (fun y : Ideles F => (y : Adeles F).2) h
  · exact Finset.notMem_singleton.mpr (Ne.symm (conjugation_ne_one E F))

end Langlands.Global.AdelicFunctoriality
