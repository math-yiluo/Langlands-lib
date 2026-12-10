import Langlands.ClassFieldTheory.Global.QuadraticNormBaseChange
import Langlands.ClassFieldTheory.Global.CofiniteAdelicFieldNorm

/-! # Quadratic norm representation by finite adelic coordinates -/

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain Filter
open scoped TensorProduct QuadraticAlgebra
  Langlands.Global.AdelicFunctoriality.FiniteExtension
  Langlands.Global.AdelicFunctoriality.FiniteAdeleExtension

namespace Langlands.ClassFieldTheory.Global

open Langlands.Global (FiniteAdeles)
open Langlands.Global.AdelicFunctoriality Langlands.Global.FiniteAlgebraAdelicCoordinates

universe u

variable {F K : Type u} [Field F] [NumberField F] [Field K] [NumberField K]

private theorem exists_cofinite_adeleQuadraticNorm (d : K) (hd : d ≠ 0) (a : Kˣ) :
    ∃ x y : FiniteAdeles K, ∀ᶠ q : Langlands.Global.FinitePlace K in cofinite,
      (x ^ 2 - algebraMap K (FiniteAdeles K) d * y ^ 2) q =
        algebraMap K (q.adicCompletion K) (a : K) := by
  let R := FiniteAdeles K
  let ι := algebraMap K R
  by_cases hs : IsSquare d
  · obtain ⟨r, hr⟩ := hs
    have hr0 : r ≠ 0 := fun h => hd (by simp [hr, h])
    let x := ((a : K) + 1) / 2
    let y := ((a : K) - 1) / (2 * r)
    have h : x ^ 2 - d * y ^ 2 = (a : K) := by
      dsimp only [x, y]
      rw [hr]
      field_simp [hr0]
      ring
    refine ⟨ι x, ι y, Eventually.of_forall fun q => ?_⟩
    rw [← map_pow, ← map_pow, ← map_mul, ← map_sub, h]
    rfl
  · let : Fact (¬ IsSquare d) := ⟨hs⟩
    let L := QuadraticAlgebra K d 0
    let : NumberField L := NumberField.of_module_finite K L
    obtain ⟨z, hz⟩ := exists_cofinite_adelicTensorNorm (L := L) a
    let e := quadraticBaseChange (R := R) d
    have h := Algebra.norm_eq_of_algEquiv e z
    rw [Algebra.norm_apply] at h
    change (DistribSMul.toLinearMap R _ (e z)).det = _ at h
    rw [QuadraticAlgebra.det_toLinearMap_eq_norm] at h
    have h' : (e z).re ^ 2 - ι d * (e z).im ^ 2 = Algebra.norm R z := by
      simpa only [QuadraticAlgebra.norm_def, map_zero, zero_mul, add_zero, pow_two, mul_assoc] using h
    exact ⟨(e z).re, (e z).im, hz.mono fun q hq => h' ▸ hq⟩

/-- Two finite adeles whose quadratic norm form equals a principal unit almost everywhere. -/
def cofiniteAdelicQuadraticNormLift (d : K) (hd : d ≠ 0) (a : Kˣ) :
    FiniteAdeles K × FiniteAdeles K :=
  let h := exists_cofinite_adeleQuadraticNorm d hd a
  ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

theorem cofiniteAdelicQuadraticNormLift_spec (d : K) (hd : d ≠ 0) (a : Kˣ) :
    ∀ᶠ q : Langlands.Global.FinitePlace K in cofinite,
      ((cofiniteAdelicQuadraticNormLift d hd a).1 ^ 2 -
        algebraMap K (FiniteAdeles K) d * (cofiniteAdelicQuadraticNormLift d hd a).2 ^ 2) q =
        algebraMap K (q.adicCompletion K) (a : K) :=
  Classical.choose_spec (Classical.choose_spec (exists_cofinite_adeleQuadraticNorm d hd a))

variable [Algebra F K]

private theorem finiteAdeleTensorEquiv_apply_eq_finiteTensorMap (p : Langlands.Global.FinitePlace F)
    (q : FinitePlacesAbove K p) (x : FiniteAdeles F ⊗[F] K) :
    finiteAdeleTensorEquiv F K x q.1 = finiteTensorMap (L := K) p (evalTensor p x) q := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [finiteAdeleTensorEquiv_tmul_apply, evalTensor, Algebra.TensorProduct.map_tmul,
      AlgHom.id_apply, finiteTensorMap_tmul]
    obtain ⟨q, hq⟩ := q
    have hu : q.under (𝓞 F) = p := finitePlacesAbove_under p ⟨q, hq⟩
    subst p
    rfl
  | add x y hx hy =>
    simp only [map_add, Pi.add_apply, ← hx, ← hy]
    rfl

/-- The quadratic norm form over an extension field has a single solution in
finite adelic tensor coordinates, with the norm equation at almost every base place. -/
theorem exists_cofinite_adelicQuadraticNorm_of_field (d : K) (hd : d ≠ 0) (a : Kˣ) :
    ∃ x y : FiniteAdeles F ⊗[F] K, ∀ᶠ p : Langlands.Global.FinitePlace F in cofinite,
      evalTensor p (x ^ 2 - ((1 : FiniteAdeles F) ⊗ₜ[F] d) * y ^ 2) =
        (1 : p.adicCompletion F) ⊗ₜ[F] (a : K) := by
  classical
  let e := finiteAdeleTensorEquiv F K
  let z := cofiniteAdelicQuadraticNormLift d hd a
  have h := cofiniteAdelicQuadraticNormLift_spec d hd a
  let P (q : Langlands.Global.FinitePlace K) := (z.1 ^ 2 -
    algebraMap K (FiniteAdeles K) d * z.2 ^ 2) q = algebraMap K (q.adicCompletion K) (a : K)
  have hP : ∀ᶠ p : Langlands.Global.FinitePlace F in cofinite,
      ∀ q : FinitePlacesAbove K p, P q.1 := by
    refine eventually_cofinite.mpr
      (((eventually_cofinite.mp (show ∀ᶠ q in cofinite, P q from h)).image
        (fun q => q.under (𝓞 F))).subset ?_)
    intro p hp
    obtain ⟨q, hq⟩ := not_forall.mp hp
    exact ⟨q.1, hq, finitePlacesAbove_under p q⟩
  refine ⟨e.symm z.1, e.symm z.2, hP.mono fun p hp => ?_⟩
  apply ((completedTensorComparison F K).1 p).injective
  funext q
  rw [← finiteAdeleTensorEquiv_apply_eq_finiteTensorMap]
  rw [finiteTensorMap_one_tmul, map_sub, map_pow, map_mul, map_pow, e.apply_symm_apply,
    e.apply_symm_apply]
  have hd' : e ((1 : FiniteAdeles F) ⊗ₜ[F] d) = algebraMap K (FiniteAdeles K) d := by
    rw [finiteAdeleTensorEquiv_tmul, map_one, one_mul]
  rw [hd']
  exact hp q

end Langlands.ClassFieldTheory.Global
