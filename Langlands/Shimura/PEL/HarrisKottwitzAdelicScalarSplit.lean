import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre
import Langlands.AbelianScheme.Tate.AdelicPrimeScalars
import Mathlib.LinearAlgebra.TensorProduct.Prod

/-! # The finite-adelic coefficient splitting at the Harris prime -/

open scoped NumberField TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global

variable (p : ℕ) [Fact p.Prime]

private abbrev PrimePlaces :=
  {v : FinitePlace ℚ // (p : 𝓞 ℚ) ∈ v.asIdeal}

private def primePlace : PrimePlaces p :=
  ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩

private instance : Unique (PrimePlaces p) where
  default := primePlace p
  uniq v := Subtype.ext (eq_rationalPrimePlace p v.property)

private def evalPrimePlace :
    (∀ v : PrimePlaces p, FiniteCompletion ℚ v.1) ≃ₐ[ℚ]
      FiniteCompletion ℚ (rationalPrimePlace p) :=
  AlgEquiv.ofBijective (Pi.evalAlgHom ℚ _ (primePlace p)) ((Equiv.piUnique _).bijective)

/-- Rational finite adeles split as the actual `p`-adic field and the
prime-to-`p` finite adeles. -/
def finiteAdelesPrimeAwayEquiv :
    FiniteAdeles ℚ ≃ₐ[ℚ] ℚ_[p] × PrimeToFiniteAdeles p :=
  (ratFiniteAdelesSplit p (Fact.out : p.Prime).ne_zero).toAlgEquiv.trans
    (AlgEquiv.prodCongr ((evalPrimePlace p).trans (rationalPlaceCompletionEquiv p).toAlgEquiv)
      (AlgEquiv.refl : PrimeToFiniteAdeles p ≃ₐ[ℚ] PrimeToFiniteAdeles p))

@[simp] theorem finiteAdelesPrimeAwayEquiv_fst_apply (a : FiniteAdeles ℚ) :
    (finiteAdelesPrimeAwayEquiv p a).1 =
      rationalPlaceCompletionEquiv p (a (rationalPrimePlace p)) := rfl

@[simp] theorem finiteAdelesPrimeAwayEquiv_snd_apply (a : FiniteAdeles ℚ) :
    (finiteAdelesPrimeAwayEquiv p a).2 = primeToFiniteRestriction p a := rfl

private theorem integralEquiv_primeProjection (h : RationalProfiniteIntegerAdeleComparison)
    (a : ProfiniteIntegerRing) :
    (finiteAdelesPrimeAwayEquiv p (RationalProfiniteIntegerAdeleComparison.integralEquiv h a :
      FiniteAdeles ℚ)).1 = (ProfiniteIntegerRing.toPadic p a : ℚ_[p]) := by
  let e := RationalProfiniteIntegerAdeleComparison.integralEquiv h
  let f (z : ProfiniteIntegerRing) :=
    rationalPlaceCompletionEquiv p ((e z : FiniteAdeles ℚ) (rationalPrimePlace p))
  let g (z : ProfiniteIntegerRing) := (ProfiniteIntegerRing.toPadic p z : ℚ_[p])
  have hinc : Continuous (fun z : integralFiniteAdeles ℚ => (z : FiniteAdeles ℚ)) :=
    continuous_subtype_val
  have hf : Continuous f :=
    (rationalPlaceCompletionEquiv p).continuous.comp
      ((RestrictedProduct.continuous_eval (rationalPrimePlace p)).comp
        (hinc.comp h.choose_spec.1))
  have hg : Continuous g := continuous_subtype_val.comp (ProfiniteIntegerRing.continuous_toPadic p)
  change f a = g a
  apply congrFun (residue_integer_dense.equalizer hf hg ?_) a
  funext z
  change rationalPlaceCompletionEquiv p
      ((e (ProfiniteIntegerRing.intCastHom z) : FiniteAdeles ℚ) (rationalPrimePlace p)) =
    (ProfiniteIntegerRing.toPadic p (ProfiniteIntegerRing.intCastHom z) : ℚ_[p])
  rw [show (e (ProfiniteIntegerRing.intCastHom z) : FiniteAdeles ℚ) =
    algebraMap ℚ (FiniteAdeles ℚ) (z : ℚ) from h.choose_spec.2.2.1 z]
  simp
  exact map_intCast (rationalPlaceCompletionEquiv p).toAlgEquiv z

/-- The prime coefficient of a rationalized residue scalar agrees with the
canonical projection used in the prime Tate module. -/
theorem rationalEquiv_primeProjection (h : RationalProfiniteIntegerAdeleComparison)
    (a : ℚ ⊗[ℤ] ProfiniteIntegerRing) :
    (finiteAdelesPrimeAwayEquiv p (RationalProfiniteIntegerAdeleComparison.rationalEquiv h a)).1 =
      ProfiniteIntegerRing.rationalToPadic p a := by
  let f := (AlgHom.fst ℚ ℚ_[p] (PrimeToFiniteAdeles p)).comp
    (finiteAdelesPrimeAwayEquiv p).toAlgHom
  change f _ = _
  refine DFunLike.congr_fun (ProfiniteIntegerRing.rationalToPadic_unique p
    (f.comp (RationalProfiniteIntegerAdeleComparison.rationalEquiv h).toAlgHom) ?_) a
  intro q z
  change f (RationalProfiniteIntegerAdeleComparison.rationalEquiv h (q ⊗ₜ[ℤ] z)) = _
  rw [RationalProfiniteIntegerAdeleComparison.rationalEquiv_tmul, map_mul, AlgHom.commutes]
  exact congrArg ((q : ℚ_[p]) * ·) (integralEquiv_primeProjection p h z)

variable (V : Type*) [AddCommGroup V] [Module ℚ V]

/-- Scalar extension of the reference space splits with the coefficient algebra. -/
def adelicTensorPrimeAwayEquiv :
    (FiniteAdeles ℚ ⊗[ℚ] V) ≃ₗ[ℚ]
      (ℚ_[p] ⊗[ℚ] V) × (PrimeToFiniteAdeles p ⊗[ℚ] V) :=
  (TensorProduct.congr (finiteAdelesPrimeAwayEquiv p).toLinearEquiv (LinearEquiv.refl ℚ V)).trans
    (TensorProduct.prodLeft ℚ ℚ ℚ_[p] (PrimeToFiniteAdeles p) V)

@[simp] theorem adelicTensorPrimeAwayEquiv_tmul (a : FiniteAdeles ℚ) (x : V) :
    adelicTensorPrimeAwayEquiv p V (a ⊗ₜ[ℚ] x) =
      ((finiteAdelesPrimeAwayEquiv p a).1 ⊗ₜ[ℚ] x,
        (finiteAdelesPrimeAwayEquiv p a).2 ⊗ₜ[ℚ] x) := rfl

/-- The source bilinear form extended to the full adeles is the pair of its
scalar extensions to the two factors. -/
theorem adelicTensorPrimeAwayEquiv_baseChange (ψ : LinearMap.BilinForm ℚ V)
    (x y : FiniteAdeles ℚ ⊗[ℚ] V) :
    finiteAdelesPrimeAwayEquiv p (ψ.baseChange (FiniteAdeles ℚ) x y) =
      (ψ.baseChange ℚ_[p] (adelicTensorPrimeAwayEquiv p V x).1
          (adelicTensorPrimeAwayEquiv p V y).1,
        ψ.baseChange (PrimeToFiniteAdeles p) (adelicTensorPrimeAwayEquiv p V x).2
          (adelicTensorPrimeAwayEquiv p V y).2) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x =>
    induction y using TensorProduct.inductionOn with
    | tmul b y =>
      simp only [LinearMap.BilinForm.baseChange_tmul, adelicTensorPrimeAwayEquiv_tmul,
        map_smul, map_mul]
      rfl
    | add y z hy hz =>
      simp only [map_add, Prod.fst_add, Prod.snd_add] at *
      rw [hy, hz]
      rfl
  | add x z hx hz =>
    simp only [map_add, LinearMap.add_apply, Prod.fst_add, Prod.snd_add] at *
    rw [hx, hz]
    rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
