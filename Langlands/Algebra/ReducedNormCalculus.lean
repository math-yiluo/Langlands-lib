import Langlands.Algebra.ReducedNormDifferential
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialMultiplicative
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! # The analytic differential of the reduced norm -/

noncomputable section

set_option autoImplicit false

namespace Langlands.CentralSimple

open Filter MvPolynomial Langlands.ReducedNorm
open scoped TensorProduct Topology

private theorem hasFDerivAt_eval₂_dualNumber
    {F S R V ι : Type*} [NontriviallyNormedField F] [CommRing S] [NormedCommRing R]
    [NormedAlgebra F R] [NormedAddCommGroup V] [NormedSpace F V]
    (φ : S →+* R) (a : ι → V →L[F] R) (P : MvPolynomial ι S) (x : V) :
    ∃ D : V →L[F] R, HasFDerivAt (fun z => eval₂ φ (fun i => a i z) P) D x ∧
      ∀ w, (eval₂ ((TrivSqZeroExt.inlHom R R).comp φ)
        (fun i => (TrivSqZeroExt.inl (a i x) + TrivSqZeroExt.inr (a i w) : DualNumber R)) P).snd =
          D w := by
  let eval (Q : MvPolynomial ι S) (z : V) := eval₂ φ (fun i => a i z) Q
  let dual (Q : MvPolynomial ι S) (w : V) :=
    eval₂ ((TrivSqZeroExt.inlHom R R).comp φ)
      (fun i => (TrivSqZeroExt.inl (a i x) + TrivSqZeroExt.inr (a i w) : DualNumber R)) Q
  have fst_dual (Q : MvPolynomial ι S) (w : V) : (dual Q w).fst = eval Q x := by
    change (TrivSqZeroExt.fstHom R R R).toRingHom (dual Q w) = _
    dsimp only [dual]
    rw [MvPolynomial.hom_eval₂]
    change eval₂ ((TrivSqZeroExt.fstHom R R R).toRingHom.comp
      ((TrivSqZeroExt.inlHom R R).comp φ)) _ Q = _
    have hφ : (TrivSqZeroExt.fstHom R R R).toRingHom.comp
        ((TrivSqZeroExt.inlHom R R).comp φ) = φ := by
      ext s
      rfl
    rw [hφ]
    change eval₂ φ (fun i =>
      (TrivSqZeroExt.inl (a i x) + TrivSqZeroExt.inr (a i w) : DualNumber R).fst) Q = _
    simp only [eval, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, add_zero]
  change ∃ D, HasFDerivAt (eval P) D x ∧ ∀ w, (dual P w).snd = D w
  induction P using MvPolynomial.induction_on with
  | C s =>
    refine ⟨0, ?_, ?_⟩
    · simpa only [eval, eval₂_C] using! hasFDerivAt_const (𝕜 := F) (φ s) x
    · intro w
      simp only [dual, eval₂_C, RingHom.comp_apply, TrivSqZeroExt.inlHom_apply,
        TrivSqZeroExt.snd_inl]
      rfl
  | add P Q hP hQ =>
    obtain ⟨D, hD, hdualD⟩ := hP
    obtain ⟨E, hE, hdualE⟩ := hQ
    refine ⟨D + E, ?_, ?_⟩
    · simpa only [eval, eval₂_add] using! hD.add hE
    · intro w
      have heval : dual (P + Q) w = dual P w + dual Q w := eval₂_add _ _
      simp only [heval, TrivSqZeroExt.snd_add, hdualD, hdualE, add_apply]
  | mul_X P i hP =>
    obtain ⟨D, hD, hdualD⟩ := hP
    refine ⟨eval P x • a i + a i x • D, ?_, ?_⟩
    · simpa only [eval, eval₂_mul, eval₂_X] using! hD.fun_mul (a i).hasFDerivAt
    · intro w
      let ai : DualNumber R := TrivSqZeroExt.inl (a i x) + TrivSqZeroExt.inr (a i w)
      have heval : dual (P * X i) w = dual P w * ai := by
        simp only [dual, eval₂_mul, eval₂_X, ai]
      rw [heval, DualNumber.snd_mul, fst_dual, hdualD, add_apply, smul_apply, smul_apply]
      simp only [ai, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, zero_add,
        add_zero, smul_eq_mul]
      exact congrArg (eval P x * a i w + ·) (mul_comm _ _)

universe u uR uF uC

variable (K A : Type u) [Field K] [Ring A] [Algebra K A]
  [FiniteDimensional K A] [Algebra.IsCentral K A] [IsSimpleRing A]
  (F : Type uF) [NontriviallyNormedField F] [CompleteSpace F]
  (R : Type uR) [NormedCommRing R] [Algebra K R] [NormedAlgebra F R]
  {C : Type uC} [NormedRing C] [NormedAlgebra F C] [Algebra R C]
  [IsScalarTower F R C] [FiniteDimensional F C]
  (e : C ≃ₐ[R] (R ⊗[K] A))

/-- Continuity of the extended reduced trace in finite-dimensional normed coordinates. -/
def reducedTraceContinuous : C →L[F] R :=
  (((reducedTraceBaseChange K A R).comp e.toLinearMap).restrictScalars F).toContinuousLinearMap

/-- The Fréchet derivative at one of the reduced norm polynomial is the reduced trace. -/
theorem hasFDerivAt_reducedNorm_one :
    HasFDerivAt (fun z => reducedNorm K A R (e z)) (reducedTraceContinuous K A F R e) 1 := by
  let b := Module.finBasis K A
  let l i := (Finsupp.lapply i).comp ((b.baseChange R).repr.toLinearMap.comp e.toLinearMap)
  let a i := ((l i).restrictScalars F).toContinuousLinearMap
  let P := reducedNormPolynomial K A b
  obtain ⟨D, hD, hdual⟩ := hasFDerivAt_eval₂_dualNumber (algebraMap K R) a P (1 : C)
  have hn (z : C) : eval₂ (algebraMap K R) (fun i => a i z) P = reducedNorm K A R (e z) :=
    (reducedNorm_eq_polynomialValue K A b R (e z)).symm
  have hD' : HasFDerivAt (fun z => reducedNorm K A R (e z)) D 1 := hD.congr_of_eventuallyEq
    (Eventually.of_forall fun z => (hn z).symm)
  let ι : R →ₐ[K] DualNumber R := (Algebra.ofId R (DualNumber R)).restrictScalars K
  let j := Algebra.TensorProduct.map ι (AlgHom.id K A)
  have hcoord (w : C) (i : Fin (Module.finrank K A)) :
      (b.baseChange (DualNumber R)).repr (1 + (DualNumber.eps : DualNumber R) • j (e w)) i =
        TrivSqZeroExt.inl (a i 1) + TrivSqZeroExt.inr (a i w) := by
    rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, ← map_one j,
      coordinates_naturality, coordinates_naturality]
    ext <;> simp [ι, a, l, TrivSqZeroExt.algebraMap_eq_inl]
  have hlin : D = reducedTraceContinuous K A F R e := by
    ext w
    have h := hdual w
    have he :
        eval₂ ((TrivSqZeroExt.inlHom R R).comp (algebraMap K R))
          (fun i => TrivSqZeroExt.inl (a i 1) + TrivSqZeroExt.inr (a i w)) P =
          reducedNorm K A (DualNumber R) (1 + (DualNumber.eps : DualNumber R) • j (e w)) := by
      rw [reducedNorm_eq_polynomialValue K A b, polynomialValue]
      have hvars := funext (hcoord w)
      rw [hvars]
      congr 1
    rw [he, reducedNorm_one_add_smul_of_sq_zero K A DualNumber.eps_mul_eps,
      reducedTraceBaseChange_naturality] at h
    simpa [ι, reducedTraceContinuous, TrivSqZeroExt.algebraMap_eq_inl] using h.symm
  exact hlin ▸ hD'

/-- Over an ultrametric scalar field, the reduced norm of a sufficiently small exponential
is the exponential of its extended reduced trace. -/
theorem reducedNorm_exp_eventually [CharZero F] [IsUltrametricDist F]
    [IsUltrametricDist C] [CompleteSpace C] [IsUltrametricDist R]
    [CompleteSpace R] {p : ℕ} (hp : p ≠ 0) (hpn : ‖(p : F)‖ < 1) :
    ∀ᶠ x in 𝓝 (0 : C),
      reducedNorm K A R (e (NormedSpace.exp x)) =
        NormedSpace.exp (reducedTraceBaseChange K A R (e x)) :=
  HarmonicAnalysis.UnitConjugation.commutesWithExponentialNearZero_of_hasFDerivAt
    ((reducedNorm K A R).toMonoidHom.comp e.toMonoidHom) (reducedTraceContinuous K A F R e)
    (hasFDerivAt_reducedNorm_one K A F R e) hp hpn

end Langlands.CentralSimple
