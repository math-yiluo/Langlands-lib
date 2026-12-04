import Langlands.Shimura.PEL.HodgeDeterminant
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.Algebra.MvPolynomial.Funext

/-! # Characteristic polynomials and the determinant of a rational action -/

noncomputable section

namespace Langlands.Shimura.HodgeDeterminant

variable {A : Type*} [Ring A]
  {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- The basis-independent homogeneous determinant applied to a finite
family in the original rational algebra. -/
def rationalActionDeterminant {ι : Type*} [Fintype ι]
    (ρ : A →+* Module.End ℂ V) (a : ι → A) : MvPolynomial ι ℂ :=
  polynomial (Module.finBasis ℂ V) (ρ ∘ a)

@[simp] theorem eval_rationalActionDeterminant {ι : Type*} [Fintype ι]
    (ρ : A →+* Module.End ℂ V) (a : ι → A) (z : ι → ℂ) :
    MvPolynomial.eval z (rationalActionDeterminant ρ a) =
      LinearMap.det (∑ i, z i • ρ (a i)) :=
  eval_polynomial _ _ _

private theorem eval_charpoly_end (f : Module.End ℂ V) (z : ℂ) :
    f.charpoly.eval z = LinearMap.det (z • (1 : Module.End ℂ V) - f) := by
  let b := Module.finBasis ℂ V
  rw [← LinearMap.charpoly_toMatrix f b, Matrix.eval_charpoly, ← LinearMap.det_toMatrix b]
  simp only [map_sub, map_smul, LinearMap.toMatrix_one]
  rw [Matrix.smul_one_eq_diagonal, Matrix.scalar]
  rfl

omit [Module.Finite ℂ V] in
private theorem sum_int_smul_eq {ι : Type*} [Fintype ι]
    (ρ : A →+* Module.End ℂ V) (a : ι → A) (q : ι → ℤ) :
    (∑ i, (q i : ℂ) • ρ (a i)) = ρ (∑ i, q i • a i) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Int.cast_smul_eq_zsmul, map_zsmul]

private theorem eval_map_ringEquiv {ι : Type*} (p : MvPolynomial ι ℂ)
    (g : ℂ ≃+* ℂ) (z : ι → ℂ) :
    MvPolynomial.eval (fun i => g.toRingHom (z i)) (MvPolynomial.map g.toRingHom p) =
      g.toRingHom (MvPolynomial.eval z p) := by
  simpa only [MvPolynomial.eval_map, MvPolynomial.eval₂_id, RingHom.comp_id] using
    (MvPolynomial.hom_eval₂ p (RingHom.id _) g.toRingHom z).symm

/-- Equality of the characteristic polynomials for the rational
endomorphisms up to a change of complex coefficients gives the same
coefficient change for the homogeneous determinant families. -/
theorem rationalActionDeterminant_eq_map_of_charpoly {ι : Type*} [Fintype ι]
    (g : ℂ ≃+* ℂ)
    (ρ : A →+* Module.End ℂ V) (τ : A →+* Module.End ℂ W)
    (h : ∀ a : A, (ρ a).charpoly = (τ a).charpoly.map g.toRingHom) (a : ι → A) :
    rationalActionDeterminant ρ a = MvPolynomial.map g.toRingHom (rationalActionDeterminant τ a) := by
  apply MvPolynomial.funext_set (fun _ => Set.range (fun q : ℤ => (q : ℂ)))
    (fun _ => Set.infinite_range_of_injective (Int.cast_injective (α := ℂ)))
  intro x hx
  choose q hq using fun i => hx i (Set.mem_univ i)
  have hxq : x = fun i => (q i : ℂ) := funext fun i => (hq i).symm
  have hg (i : ι) : g.toRingHom (q i : ℂ) = (q i : ℂ) := map_intCast g.toRingHom _
  have he := eval_map_ringEquiv (rationalActionDeterminant τ a) g (fun i => (q i : ℂ))
  simp only [hg] at he
  have hd : Module.finrank ℂ V = Module.finrank ℂ W := by
    have h1 := congrArg Polynomial.natDegree (h 1)
    rwa [LinearMap.charpoly_natDegree, Polynomial.natDegree_map_eq_of_injective
      (show Function.Injective g.toRingHom from g.injective), LinearMap.charpoly_natDegree] at h1
  rw [hxq, he, eval_rationalActionDeterminant, eval_rationalActionDeterminant,
    sum_int_smul_eq, sum_int_smul_eq,
    LinearMap.det_eq_sign_charpoly_coeff, LinearMap.det_eq_sign_charpoly_coeff,
    hd, h, Polynomial.coeff_map, map_mul, map_pow, map_neg, map_one]

/-- The two-element families consisting of the identity and one rational
endomorphism recover all the characteristic polynomials. -/
theorem charpoly_eq_map_of_rationalActionDeterminant (g : ℂ ≃+* ℂ)
    (ρ : A →+* Module.End ℂ V) (τ : A →+* Module.End ℂ W)
    (h : ∀ a : Fin 2 → A,
      rationalActionDeterminant ρ a = MvPolynomial.map g.toRingHom (rationalActionDeterminant τ a))
    (a : A) : (ρ a).charpoly = (τ a).charpoly.map g.toRingHom := by
  apply Polynomial.funext
  intro gz
  obtain ⟨z, rfl⟩ := g.surjective gz
  have he := congrArg (MvPolynomial.eval (fun j => g.toRingHom (![z, -1] j))) (h ![1, a])
  rw [eval_map_ringEquiv] at he
  rw [show g z = g.toRingHom z from rfl, Polynomial.eval_map_apply,
    eval_charpoly_end, eval_charpoly_end]
  simpa [eval_rationalActionDeterminant, Fin.sum_univ_two, neg_smul, sub_eq_add_neg] using he

/-- A ring map of coefficients carries the determinant polynomial of a
family of endomorphisms to that of a family whose matrices are the images. -/
theorem map_polynomial_of_toMatrix {R R' M M' : Type*} [CommRing R] [CommRing R']
    [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
    {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (σ : R →+* R')
    (b : Module.Basis κ R M) (b' : Module.Basis κ R' M')
    (f : ι → Module.End R M) (f' : ι → Module.End R' M')
    (h : ∀ l j k, σ (LinearMap.toMatrix b b (f l) j k) = LinearMap.toMatrix b' b' (f' l) j k) :
    MvPolynomial.map σ (polynomial b f) = polynomial b' f' := by
  unfold polynomial
  rw [RingHom.map_det]
  refine congrArg Matrix.det ?_
  ext j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, matrix, map_sum,
    map_mul, MvPolynomial.map_C, MvPolynomial.map_X, h]

end Langlands.Shimura.HodgeDeterminant
