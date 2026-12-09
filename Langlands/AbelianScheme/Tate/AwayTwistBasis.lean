import Langlands.AbelianScheme.Tate.GeometricAdelicRankProof
import Langlands.AbelianScheme.Tate.TwistAwayRationalScalars
import Langlands.AbelianScheme.Tate.TwistPrimeComparisonProof
import Langlands.AbelianScheme.Tate.TwistPrimeScalars
import Langlands.AbelianScheme.Tate.TwistRankProof

/-! # A basis of the integral away Tate twist -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.TateTwist.Divisibility

open Global _root_.AlgebraicGeometry
open PrimeToRationalProfiniteIntegerAdeleComparison (integralEquiv rationalEquiv rationalEquiv_tmul)

universe u

variable {m : ℕ}

local notation "ZR" => PrimeToProfiniteIntegerRing m
local notation "Af" => PrimeToFiniteAdeles m
local notation "P" => (fun n : ℕ => Nat.Coprime n m)

variable (K : Type u) [Field K] [IsAlgClosed K]

local instance awayPrimeFact (q : AwayPrime m) : Fact q.val.val.Prime := ⟨q.val.property⟩

private theorem nonempty_awayIntegralBasis
    (hu : ∀ q : AwayPrime m, (q.val.val : K) ≠ 0) :
    Nonempty (ZR ≃ₗ[ZR] Away K m) := by
  obtain ⟨t, ht, _, _⟩ := awayPrimeProductComparison K m
  let b (q : AwayPrime m) :
      (Fin 1 → PadicInt q.val.val) ≃ₗ[PadicInt q.val.val] TateTwist.Integral K q.val.val :=
    (LinearEquiv.funUnique (Fin 1) (PadicInt q.val.val) (PadicInt q.val.val)).trans
      (Classical.choice (integralRankOne K q.val.val inferInstance (hu q)))
  have he (x : Away K m) : t x = toAwayPrimeProduct K m x := DFunLike.congr_fun ht x
  refine ⟨(LinearEquiv.funUnique (Fin 1) ZR ZR).symm.trans
    (TateAdelicRank.assemble 1 (TateAdelicRank.awayScalarEquiv m) t ?_ b)⟩
  intro a x q
  rw [he, he]
  exact toAwayPrimeProduct_smul_apply K m a x q

/-- Over an algebraically closed field with all retained primes invertible, the
away Tate twist is free of rank one over the away profinite integers. -/
def awayIntegralBasis (hu : ∀ q : AwayPrime m, (q.val.val : K) ≠ 0) :
    ZR ≃ₗ[ZR] Away K m :=
  Classical.choice (nonempty_awayIntegralBasis K hu)

/-- The integral basis over the ring of global functions of an algebraically
closed geometric point. -/
def geometricAwayIntegralBasis
    (hu : ∀ q : AwayPrime m, (q.val.val : K) ≠ 0) :
    ZR ≃ₗ[ZR] Away Γ(Spec (CommRingCat.of K), ⊤) m :=
  (awayIntegralBasis K hu).trans
    (awayLinearEquiv m (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm)

variable {R : Type u} [CommRing R] {h : RationalProfiniteIntegerAdeleComparison}

/-- Rationalizing an integral basis yields a basis over the away finite adeles. -/
def awayAdeleBasisOf (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h m)
    (b : ZR ≃ₗ[ZR] Away R m) :
    letI := primeToFiniteAdeleModule R hAway
    Af ≃ₗ[Af] RationalAway R m := by
  letI := primeToFiniteAdeleModule R hAway
  letI := primeToFiniteAdeleModule_scalarTower R hAway
  let f := LinearMap.toSpanSingleton Af (RationalAway R m) (toRational R P (b 1))
  let e : (ℚ ⊗[ℤ] ZR) ≃ₗ[ℚ] RationalAway R m :=
    (b.toAddEquiv.toIntLinearEquiv).baseChange ℤ ℚ ZR (Away R m)
  have he₀ : (((f.restrictScalars ℚ).comp (rationalEquiv hAway).toLinearMap).restrictScalars ℤ) =
      e.toLinearMap.restrictScalars ℤ := by
    apply TensorProduct.ext'
    intro q a
    change f (rationalEquiv hAway (q ⊗ₜ[ℤ] a)) = q ⊗ₜ[ℤ] b a
    rw [rationalEquiv_tmul, LinearMap.toSpanSingleton_apply, mul_smul]
    change primeToFiniteAdeleAction R hAway (algebraMap ℚ Af q)
      (primeToFiniteAdeleAction R hAway (integralEquiv hAway a) ((1 : ℚ) ⊗ₜ[ℤ] b 1)) = _
    rw [primeToFiniteAdeleAction_integral_tmul, primeToFiniteAdeleAction_diagonal,
      TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← b.map_smul, smul_eq_mul, mul_one]
  have he : ⇑f = e ∘ (rationalEquiv hAway).symm := by
    funext a
    obtain ⟨z, rfl⟩ := (rationalEquiv hAway).surjective a
    rw [Function.comp_apply, AlgEquiv.symm_apply_apply]
    exact DFunLike.congr_fun he₀ z
  exact LinearEquiv.ofBijective f (he ▸ e.bijective.comp (rationalEquiv hAway).symm.bijective)

/-- Integral scalars act through the original integral basis. -/
theorem awayAdeleBasisOf_integral (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h m)
    (b : ZR ≃ₗ[ZR] Away R m) (a : ZR) :
    letI := primeToFiniteAdeleModule R hAway
    awayAdeleBasisOf hAway b (integralEquiv hAway a) = toRational R P (b a) := by
  let := primeToFiniteAdeleModule R hAway
  change primeToFiniteAdeleAction R hAway (integralEquiv hAway a)
    ((1 : ℚ) ⊗ₜ[ℤ] b 1) = (1 : ℚ) ⊗ₜ[ℤ] b a
  rw [primeToFiniteAdeleAction_integral_tmul, ← b.map_smul, smul_eq_mul, mul_one]

end Langlands.TateTwist.Divisibility
