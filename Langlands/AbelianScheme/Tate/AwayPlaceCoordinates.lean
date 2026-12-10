import Langlands.Global.PrimeToFiniteAdeleCoordinates
import Langlands.AbelianScheme.Tate.RestrictedProductComparison
import Langlands.AbelianScheme.Tate.RationalPrimeHom
import Langlands.AbelianScheme.Tate.TwistAwayRationalScalars
import Langlands.AbelianScheme.Tate.TwistRationalPrimeScalars
import Langlands.AbelianScheme.Tate.TwistPrimeComparisonProof
import Langlands.AbelianScheme.Tate.PrimeTwistNormalization

/-! # Away Tate modules in coordinates at the retained places -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry Filter NumberField IsDedekindDomain
open scoped TensorProduct CategoryTheory.MonObj

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Global.PrimeToFiniteAdeleCoordinates

open Langlands.TateTwist.Divisibility (AwayPrime)

variable (p : ℕ)

/-- The place of a prime coprime to `p` is retained. -/
theorem natCast_not_mem_primesEquiv_symm (q : Nat.Primes) (hq : Nat.Coprime q p) :
    (p : 𝓞 ℚ) ∉ ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q).asIdeal := by
  intro hmem
  have h1 : ((p : ℕ) : ℤ) ∈ ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q).asIdeal.map
      (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) := by
    simpa using Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) hmem
  have h2 := (Rat.HeightOneSpectrum.natGenerator_dvd_iff _).mpr h1
  have h3 : Rat.HeightOneSpectrum.natGenerator
      ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q) = (q : ℕ) :=
    congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply q)
  rw [h3] at h2
  exact (Nat.Prime.coprime_iff_not_dvd q.2).mp hq h2

/-- Retained places correspond to the primes coprime to `p`. -/
def placeAwayPrimeEquiv : PrimeToFinitePlace p ≃ AwayPrime p where
  toFun v := ⟨placePrime p v, coprime_placePrime p v⟩
  invFun q := ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm q.1,
    natCast_not_mem_primesEquiv_symm p q.1 q.2⟩
  left_inv v := Subtype.ext (Rat.HeightOneSpectrum.primesEquiv.symm_apply_apply v.1)
  right_inv q := Subtype.ext (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply q.1)

@[simp] theorem placeAwayPrimeEquiv_apply_val (v : PrimeToFinitePlace p) :
    (placeAwayPrimeEquiv p v).val = placePrime p v := rfl

include p in
/-- Prime-to-`p` finite adeles are determined by their `ℓ`-adic values. -/
theorem ext_padicEval {a c : PrimeToFiniteAdeles p} (h : ∀ v, padicEval p v a = padicEval p v c) :
    a = c := by
  apply RestrictedProduct.ext
  intro v
  exact (placeEquiv p v).injective (h v)

end Langlands.Global.PrimeToFiniteAdeleCoordinates

namespace Langlands.GroupScheme.Tate.AwayPlace

universe u

open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.GroupScheme.Tate.PrimeComparison
open Langlands.TateTwist.Divisibility (AwayPrime)

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S) (p : ℕ)

/-- The `ℓ`-adic coordinate of the rational away Tate module at a retained place. -/
def tateEval (v : PrimeToFinitePlace p) :
    RationalAway G T p →ₗ[ℚ] PrimeAdic.Rational G T (placePrime p v) :=
  rationalAwayToPrime G T (placePrime p v) p (coprime_placePrime p v)

/-- The `ℓ`-adic coordinates detect equality in the rational away Tate module. -/
theorem ext_tateEval {x y : RationalAway G T p}
    (h : ∀ v, tateEval G T p v x = tateEval G T p v y) : x = y := by
  apply (rationalAwayRestrictedProductEquiv G T p).injective
  apply RestrictedProduct.ext
  intro q
  obtain ⟨v, rfl⟩ := (placeAwayPrimeEquiv p).surjective q
  rw [rationalAwayRestrictedProductEquiv_apply, rationalAwayRestrictedProductEquiv_apply]
  exact h v

/-- Re-index a family over the retained places by the primes coprime to `p`. -/
def reindex (z : ∀ v : PrimeToFinitePlace p, PrimeAdic.Rational G T (placePrime p v)) :
    ∀ q : AwayPrime p, PrimeAdic.Rational G T (q.val : ℕ) :=
  Equiv.piCongrLeft (fun q : AwayPrime p => PrimeAdic.Rational G T (q.val : ℕ))
    (placeAwayPrimeEquiv p) z

theorem reindex_apply (z : ∀ v : PrimeToFinitePlace p, PrimeAdic.Rational G T (placePrime p v))
    (v : PrimeToFinitePlace p) : reindex G T p z (placeAwayPrimeEquiv p v) = z v :=
  Equiv.piCongrLeft_apply_apply _ _ _ _

/-- Assemble a family of `ℓ`-adic Tate vectors, integral at almost every retained place, into
a rational away Tate vector. -/
def ofTate (z : ∀ v : PrimeToFinitePlace p, PrimeAdic.Rational G T (placePrime p v))
    (hz : ∀ᶠ v in cofinite, z v ∈ PrimeAdic.integralImage G T (placePrime p v)) :
    RationalAway G T p :=
  (rationalAwayRestrictedProductEquiv G T p).symm ⟨reindex G T p z, by
    have h' := (placeAwayPrimeEquiv p).symm.injective.tendsto_cofinite.eventually hz
    refine h'.mono fun q hq => ?_
    have key : ∀ v, z v ∈ PrimeAdic.integralImage G T (placePrime p v) →
        reindex G T p z (placeAwayPrimeEquiv p v) ∈
          PrimeAdic.integralImage G T ((placeAwayPrimeEquiv p v).val : ℕ) := fun v hv => by
      rw [reindex_apply]
      exact hv
    have := key _ hq
    rw [Equiv.apply_symm_apply] at this
    exact this⟩

@[simp] theorem tateEval_ofTate
    (z : ∀ v : PrimeToFinitePlace p, PrimeAdic.Rational G T (placePrime p v))
    (hz : ∀ᶠ v in cofinite, z v ∈ PrimeAdic.integralImage G T (placePrime p v))
    (v : PrimeToFinitePlace p) : tateEval G T p v (ofTate G T p z hz) = z v :=
  (rationalAwayRestrictedProductEquiv_symm_apply G T p _ (placeAwayPrimeEquiv p v)).trans
    (reindex_apply G T p z v)

/-- The `ℓ`-adic coordinates of a rational away Tate vector are integral at almost every
retained place. -/
theorem eventually_tateEval_mem (x : RationalAway G T p) :
    ∀ᶠ v in cofinite, tateEval G T p v x ∈ PrimeAdic.integralImage G T (placePrime p v) := by
  have h := (rationalAwayRestrictedProductEquiv G T p x).2
  refine ((placeAwayPrimeEquiv p).injective.tendsto_cofinite.eventually h).mono fun v hv => ?_
  have hv' : rationalAwayRestrictedProductEquiv G T p x (placeAwayPrimeEquiv p v) ∈
      PrimeAdic.integralImage G T (placePrime p v) := hv
  rw [rationalAwayRestrictedProductEquiv_apply] at hv'
  exact hv'

/-- The `ℓ`-adic coordinate is semilinear for the prime-to-`p` finite-adelic action, along the
evaluation of finite adeles at the place. -/
theorem tateEval_primeToFiniteAdeleAction (hp : p ≠ 0)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) (v : PrimeToFinitePlace p)
    (a : PrimeToFiniteAdeles p) (x : RationalAway G T p) :
    tateEval G T p v (primeToFiniteAdeleAction G T hAway a x) =
      padicEval p v a • tateEval G T p v x := by
  change rationalAwayToPrime G T (placePrime p v) p (coprime_placePrime p v)
      (rationalAwayScalarAction G T p
        ((PrimeToRationalProfiniteIntegerAdeleComparison.rationalEquiv hAway).symm a) x) = _
  rw [rationalAwayToPrime_scalarAction, rationalToPadic_rationalEquiv_symm p hp hAway]
  rfl

end Langlands.GroupScheme.Tate.AwayPlace

namespace Langlands.AbelianScheme.Tate.AwayPlace

universe u

open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates

variable {S : Scheme.{u}} (T : Over S) (p : ℕ)

/-- The `ℓ`-adic coordinates commute with rational homomorphisms of abelian schemes. -/
theorem tateEval_homMap {A B : AbelianScheme S} (f : Rationalization.Hom A B)
    (v : PrimeToFinitePlace p) (x : RationalAway A T p) :
    GroupScheme.Tate.AwayPlace.tateEval B.toGrp T p v
        (rationalHomMap T (fun n => Nat.Coprime n p) f x) =
      PrimeAdic.rationalHomMap T (placePrime p v) f
        (GroupScheme.Tate.AwayPlace.tateEval A.toGrp T p v x) :=
  PrimeComparison.rationalToPrime_homMap T (fun n => Nat.Coprime n p) (placePrime p v)
    (fun n => (coprime_placePrime p v).pow_left n) f x

end Langlands.AbelianScheme.Tate.AwayPlace

namespace Langlands.TateTwist.AwayPlace

universe u

open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.TateTwist.Divisibility

variable (R : Type u) [CommRing R] (p : ℕ)

/-- The `ℓ`-adic coordinate of the rational away Tate twist at a retained place. -/
def twistEval (v : PrimeToFinitePlace p) :
    RationalAway R p →ₗ[ℚ] TateTwist.Rational R (placePrime p v) :=
  rationalAwayToPrime R (placePrime p v) p (coprime_placePrime p v)

theorem twistEval_tmul (v : PrimeToFinitePlace p) (q : ℚ) (x : Away R p) :
    twistEval R p v (q ⊗ₜ[ℤ] x) =
      (q : ℚ_[placePrime p v]) ⊗ₜ[ℤ_[placePrime p v]]
        awayToPrime R (placePrime p v) p (coprime_placePrime p v) x :=
  rationalAwayToPrime_tmul R (placePrime p v) p (coprime_placePrime p v) q x

/-- The twist coordinate is semilinear for the prime-to-`p` finite-adelic action. -/
theorem twistEval_primeToFiniteAdeleAction (hp : p ≠ 0)
    {h : RationalProfiniteIntegerAdeleComparison}
    (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p) (v : PrimeToFinitePlace p)
    (a : PrimeToFiniteAdeles p) (x : RationalAway R p) :
    twistEval R p v (primeToFiniteAdeleAction R hAway a x) =
      padicEval p v a • twistEval R p v x := by
  change rationalAwayToPrime R (placePrime p v) p (coprime_placePrime p v)
      (rationalAwayScalarAction R p
        ((PrimeToRationalProfiniteIntegerAdeleComparison.rationalEquiv hAway).symm a) x) = _
  rw [rationalAwayToPrime_scalarAction, rationalToPadic_rationalEquiv_symm p hp hAway]
  rfl

/-- Every element of a rationalized abelian group is an integer element divided by a positive
integer. -/
theorem exists_inv_natCast_tmul {M : Type*} [AddCommGroup M] (y : ℚ ⊗[ℤ] M) :
    ∃ (N : ℕ) (z : M), 0 < N ∧ y = ((N : ℚ)⁻¹) ⊗ₜ[ℤ] z := by
  induction y using TensorProduct.inductionOn with
  | tmul q m =>
    refine ⟨q.den, q.num • m, q.den_pos, ?_⟩
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', zsmul_eq_mul, ← div_eq_mul_inv,
      Rat.num_div_den]
  | add x y hx hy =>
    obtain ⟨N, z, hN, rfl⟩ := hx
    obtain ⟨N', z', hN', rfl⟩ := hy
    refine ⟨N * N', N' • z + N • z', Nat.mul_pos hN hN', ?_⟩
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    have hN0' : (N' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN'.ne'
    rw [TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', nsmul_eq_mul, nsmul_eq_mul]
    congr 2 <;> push_cast <;> field_simp

section Trivialization

variable {R p}
variable (b : ∀ v : PrimeToFinitePlace p,
  ℤ_[placePrime p v] ≃ₗ[ℤ_[placePrime p v]] TateTwist.Integral R (placePrime p v))

/-- The integral away twist vector whose `ℓ`-adic coordinates are the chosen generators. -/
def generator : Away R p :=
  (awayPrimeProductComparison R p).choose.symm
    (Equiv.piCongrLeft (fun q : AwayPrime p => TateTwist.Integral R (q.val : ℕ))
      (placeAwayPrimeEquiv p) (fun v => b v 1))

theorem awayToPrime_generator (v : PrimeToFinitePlace p) :
    awayToPrime R (placePrime p v) p (coprime_placePrime p v) (generator b) = b v 1 := by
  have hspec := (awayPrimeProductComparison R p).choose_spec.1
  have h := DFunLike.congr_fun hspec (generator b)
  have h2 : (awayPrimeProductComparison R p).choose (generator b) =
      Equiv.piCongrLeft (fun q : AwayPrime p => TateTwist.Integral R (q.val : ℕ))
        (placeAwayPrimeEquiv p) (fun v => b v 1) :=
    AddEquiv.apply_symm_apply _ _
  have h3 := congrFun (h.symm.trans h2) (placeAwayPrimeEquiv p v)
  exact h3.trans (Equiv.piCongrLeft_apply_apply _ _ _ _)

/-- The coordinates of an element of the integral twist through a trivialization. -/
theorem toRational_eq (v : PrimeToFinitePlace p) (c : ℤ_[placePrime p v]) :
    TateTwist.toRational R (placePrime p v) (b v c) =
      primeTwistTrivialization (placePrime p v) (b v)
        (algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v] c) :=
  (primeTwistTrivialization_algebraMap (placePrime p v) (b v) c).symm

theorem twistEval_generator (v : PrimeToFinitePlace p) :
    twistEval R p v ((1 : ℚ) ⊗ₜ[ℤ] generator b) =
      primeTwistTrivialization (placePrime p v) (b v) 1 := by
  rw [twistEval_tmul, awayToPrime_generator, Rat.cast_one]
  have := toRational_eq b v 1
  rw [(algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v]).map_one] at this
  exact this

include b in
/-- The `ℓ`-adic twist coordinates determine an element of the rational away twist. -/
theorem ext_twistEval {x y : RationalAway R p}
    (h : ∀ v, twistEval R p v x = twistEval R p v y) : x = y := by
  rw [← sub_eq_zero]
  obtain ⟨N, z, hN, hz⟩ := exists_inv_natCast_tmul (x - y)
  rw [hz]
  have hzero : z = 0 := by
    apply (awayPrimeProductComparison R p).choose.injective
    rw [map_zero]
    funext q
    obtain ⟨v, rfl⟩ := (placeAwayPrimeEquiv p).surjective q
    have hspec := DFunLike.congr_fun (awayPrimeProductComparison R p).choose_spec.1 z
    change (awayPrimeProductComparison R p).choose z (placeAwayPrimeEquiv p v) = 0
    rw [show (awayPrimeProductComparison R p).choose z = toAwayPrimeProduct R p z from hspec]
    change awayToPrime R (placePrime p v) p (coprime_placePrime p v) z = 0
    have hv : twistEval R p v (x - y) = 0 := by rw [map_sub, h v, sub_self]
    rw [hz, twistEval_tmul] at hv
    set w := awayToPrime R (placePrime p v) p (coprime_placePrime p v) z
    have hw : w = b v ((b v).symm w) := ((b v).apply_symm_apply w).symm
    rw [hw] at hv ⊢
    have hN' : (((N : ℚ)⁻¹ : ℚ) : ℚ_[placePrime p v]) ≠ 0 :=
      Rat.cast_ne_zero.mpr (inv_ne_zero (Nat.cast_ne_zero.mpr hN.ne'))
    have hv2 : (((N : ℚ)⁻¹ : ℚ) : ℚ_[placePrime p v]) •
        TateTwist.toRational R (placePrime p v) (b v ((b v).symm w)) = 0 := by
      rw [← hv, TateTwist.toRational_apply]
      change ((((N : ℚ)⁻¹ : ℚ) : ℚ_[placePrime p v]) * 1) ⊗ₜ[ℤ_[placePrime p v]]
        (b v ((b v).symm w)) = _
      rw [mul_one]
    rw [toRational_eq, ← map_smul, smul_eq_mul] at hv2
    have hc := (primeTwistTrivialization (placePrime p v) (b v)).map_eq_zero_iff.mp hv2
    have hc' : algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v] ((b v).symm w) = 0 :=
      (mul_eq_zero.mp hc).resolve_left hN'
    have hc'' : (b v).symm w = 0 :=
      IsFractionRing.injective ℤ_[placePrime p v] ℚ_[placePrime p v] (by rw [hc', map_zero])
    rw [hc'', map_zero]
  rw [hzero, TensorProduct.tmul_zero]

variable (hp : p ≠ 0) {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

/-- The prime-to-`p` finite-adelic multiples of the generator. -/
def twistTrivializationMap : PrimeToFiniteAdeles p →ₗ[ℚ] RationalAway R p where
  toFun a := primeToFiniteAdeleAction R hAway a ((1 : ℚ) ⊗ₜ[ℤ] generator b)
  map_add' a c := by rw [map_add, LinearMap.add_apply]
  map_smul' q a := by
    rw [← algebraMap_smul (PrimeToFiniteAdeles p) q a, smul_eq_mul, map_mul,
      Module.End.mul_apply, primeToFiniteAdeleAction_diagonal, RingHom.id_apply]

include hp in
theorem twistEval_twistTrivializationMap (v : PrimeToFinitePlace p) (a : PrimeToFiniteAdeles p) :
    twistEval R p v (twistTrivializationMap b hAway a) =
      primeTwistTrivialization (placePrime p v) (b v) (padicEval p v a) := by
  change twistEval R p v (primeToFiniteAdeleAction R hAway a ((1 : ℚ) ⊗ₜ[ℤ] generator b)) = _
  rw [twistEval_primeToFiniteAdeleAction R p hp hAway, twistEval_generator, ← map_smul,
    smul_eq_mul, mul_one]

include hp in
theorem twistTrivializationMap_bijective :
    Function.Bijective (twistTrivializationMap b hAway) := by
  constructor
  · intro a c hac
    apply ext_padicEval p
    intro v
    apply (primeTwistTrivialization (placePrime p v) (b v)).injective
    rw [← twistEval_twistTrivializationMap b hp hAway, ← twistEval_twistTrivializationMap b hp hAway,
      hac]
  · intro y
    obtain ⟨N, z, hN, rfl⟩ := exists_inv_natCast_tmul y
    let α (v : PrimeToFinitePlace p) : ℤ_[placePrime p v] :=
      (b v).symm (awayToPrime R (placePrime p v) p (coprime_placePrime p v) z)
    let a' : PrimeToFiniteAdeles p :=
      ⟨fun v => (placeEquiv p v).symm (algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v] (α v)),
        Eventually.of_forall fun v => by
          refine (placeEquiv_mem_range_iff p v _).mp ?_
          rw [AlgEquiv.apply_symm_apply]
          exact ⟨α v, rfl⟩⟩
    refine ⟨algebraMap ℚ (PrimeToFiniteAdeles p) ((N : ℚ)⁻¹) * a', ?_⟩
    apply ext_twistEval b
    intro v
    rw [twistEval_twistTrivializationMap b hp hAway, map_mul, AlgHom.commutes, twistEval_tmul]
    have ha' : padicEval p v a' = algebraMap ℤ_[placePrime p v] ℚ_[placePrime p v] (α v) :=
      (placeEquiv p v).apply_symm_apply _
    rw [ha', ← smul_eq_mul, map_smul, ← toRational_eq, (b v).apply_symm_apply,
      TateTwist.toRational_apply]
    change (algebraMap ℚ ℚ_[placePrime p v] (N : ℚ)⁻¹ * 1) ⊗ₜ[ℤ_[placePrime p v]]
      (awayToPrime R (placePrime p v) p (coprime_placePrime p v) z) = _
    rw [mul_one, eq_ratCast]

/-- A trivialization of the rational away twist over the prime-to-`p` finite adeles, from
trivializations of the integral `ℓ`-adic twists at all retained places. -/
def twistTrivialization :
    letI := primeToFiniteAdeleModule R hAway
    PrimeToFiniteAdeles p ≃ₗ[PrimeToFiniteAdeles p] RationalAway R p :=
  letI := primeToFiniteAdeleModule R hAway
  { LinearEquiv.ofBijective (twistTrivializationMap b hAway)
      (twistTrivializationMap_bijective b hp hAway) with
    map_smul' := fun a c => by
      change primeToFiniteAdeleAction R hAway (a * c) ((1 : ℚ) ⊗ₜ[ℤ] generator b) =
        primeToFiniteAdeleAction R hAway a
          (primeToFiniteAdeleAction R hAway c ((1 : ℚ) ⊗ₜ[ℤ] generator b))
      rw [map_mul, Module.End.mul_apply] }

theorem twistTrivialization_apply (a : PrimeToFiniteAdeles p) :
    twistTrivialization b hp hAway a = twistTrivializationMap b hAway a := rfl

theorem twistEval_twistTrivialization (v : PrimeToFinitePlace p) (a : PrimeToFiniteAdeles p) :
    twistEval R p v (twistTrivialization b hp hAway a) =
      primeTwistTrivialization (placePrime p v) (b v) (padicEval p v a) :=
  twistEval_twistTrivializationMap b hp hAway v a

end Trivialization

end Langlands.TateTwist.AwayPlace
