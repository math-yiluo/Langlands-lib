import Langlands.LinearAlgebra.RealFormMultilinearExtension
import Mathlib.LinearAlgebra.Charpoly.ToMatrix

/-! # Characteristic polynomials on a real form and its complexification -/

noncomputable section

open Complex
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.ComplexRealForm

variable {S M : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup M]
  [Module ℝ M] [Module ℂ M] [IsScalarTower ℝ ℂ M] (P : ComplexRealForm S M)
  {ι : Type*} [Fintype ι]

private theorem smul_incl_eq (z : ℂ) (s : S) :
    z • P.incl s = z.re • P.incl s + z.im • (I • P.incl s) := by
  conv_lhs => rw [← Complex.re_add_im z]
  rw [add_smul, mul_smul]
  change (algebraMap ℝ ℂ z.re) • P.incl s + (algebraMap ℝ ℂ z.im) • (I • P.incl s) = _
  simp only [algebraMap_smul]

private def complexBasisSum (b : Module.Basis ι ℝ S) : (ι → ℂ) →ₗ[ℂ] M where
  toFun x := ∑ i, x i • P.incl (b i)
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' z x := by simp [smul_smul, Finset.smul_sum]

private theorem complexBasisSum_re (b : Module.Basis ι ℝ S) (x : ι → ℂ) :
    P.re (P.complexBasisSum b x) = ∑ i, (x i).re • b i := by
  change P.re (∑ i, x i • P.incl (b i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_incl_eq P (x i) (b i), map_add, map_smul, map_smul, P.re_incl, P.re_I_smul_incl,
    smul_zero, add_zero]

private theorem complexBasisSum_im (b : Module.Basis ι ℝ S) (x : ι → ℂ) :
    P.im (P.complexBasisSum b x) = ∑ i, (x i).im • b i := by
  change P.im (∑ i, x i • P.incl (b i)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_incl_eq P (x i) (b i), map_add, map_smul, map_smul, P.im_incl, P.im_I_smul_incl,
    smul_zero, zero_add]

private theorem complexBasisSum_bijective (b : Module.Basis ι ℝ S) :
    Function.Bijective (P.complexBasisSum b) := by
  constructor
  · intro x y heq
    funext i
    apply Complex.ext
    · have hre := congrArg (fun z => b.repr (P.re z) i) heq
      simpa only [complexBasisSum_re, Module.Basis.repr_sum_self] using hre
    · have him := congrArg (fun z => b.repr (P.im z) i) heq
      simpa only [complexBasisSum_im, Module.Basis.repr_sum_self] using him
  · intro z
    let c (i : ι) := (b.repr (P.re z) i : ℂ) + (b.repr (P.im z) i : ℂ) * I
    refine ⟨c, ?_⟩
    have hre : P.re (P.complexBasisSum b c) = P.re z := by
      rw [complexBasisSum_re]
      simpa only [c, add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero] using b.sum_repr (P.re z)
    have him : P.im (P.complexBasisSum b c) = P.im z := by
      rw [complexBasisSum_im]
      simpa only [c, add_im, ofReal_im, mul_I_im, ofReal_re, zero_add] using b.sum_repr (P.im z)
    rw [← P.incl_re_add_I_smul_incl_im (P.complexBasisSum b c), hre, him,
      P.incl_re_add_I_smul_incl_im]

/-- The images of a real basis of the real form constitute a complex basis. -/
def basisComplex (b : Module.Basis ι ℝ S) : Module.Basis ι ℂ M :=
  Module.Basis.ofEquivFun (LinearEquiv.ofBijective (P.complexBasisSum b)
    (P.complexBasisSum_bijective b)).symm

@[simp]
theorem basisComplex_apply (b : Module.Basis ι ℝ S) (i : ι) :
    P.basisComplex b i = P.incl (b i) := by
  classical
  rw [basisComplex, Module.Basis.coe_ofEquivFun]
  change (∑ j, (Pi.single i (1 : ℂ) : ι → ℂ) j • P.incl (b j)) = _
  simp [Pi.single_apply, Finset.sum_ite_eq']

/-- A complex-linear endomorphism extending a real-linear endomorphism of
a finite-dimensional real form has the scalar-extended characteristic polynomial. -/
def CharpolyOfRealFormStatement
    {S M : Type*} [AddCommGroup S] [Module ℝ S] [AddCommGroup M] [Module ℝ M] [Module ℂ M]
    [IsScalarTower ℝ ℂ M] (P : ComplexRealForm S M) [FiniteDimensional ℝ S] [FiniteDimensional ℂ M] : Prop :=
  ∀ (T : Module.End ℝ S) (L : Module.End ℂ M), (∀ x, L (P.incl x) = P.incl (T x)) →
    L.charpoly = T.charpoly.map (algebraMap ℝ ℂ)

theorem charpolyOfRealForm [FiniteDimensional ℝ S] [FiniteDimensional ℂ M] :
    CharpolyOfRealFormStatement P := by
  intro T L h
  let b := Module.finBasis ℝ S
  let c := P.basisComplex b
  rw [← LinearMap.charpoly_toMatrix L c, ← LinearMap.charpoly_toMatrix T b, ← Matrix.charpoly_map]
  congr 1
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.map_apply, LinearMap.toMatrix_apply]
  have hc (i : Fin (Module.finrank ℝ S)) : c i = P.incl (b i) := P.basisComplex_apply b i
  rw [hc, h]
  have hs : P.incl (T (b j)) = ∑ k, (b.repr (T (b j)) k : ℂ) • c k := by
    simp only [hc]
    change _ = ∑ k, (algebraMap ℝ ℂ (b.repr (T (b j)) k)) • P.incl (b k)
    simp only [algebraMap_smul, ← map_smul, ← map_sum, b.sum_repr]
  rw [hs, Module.Basis.repr_sum_self]
  rfl

end Langlands.ComplexRealForm
