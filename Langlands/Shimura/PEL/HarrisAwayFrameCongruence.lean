import Langlands.Shimura.PEL.HarrisAwayFrameTuple
import Langlands.AbelianScheme.Tate.PrimeAdicEvaluationKernel

/-! # Congruence of away frames modulo `k` from their `ℓ`-adic coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped TensorProduct CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.GroupScheme.Tate.PrimeAdic

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S)
  (p : ℕ) [Fact p.Prime]

/-- A multiple `a • t` of an element `t` of the integral image is also `(a * m) • t'` for some
`t'` in the integral image, when `m` is prime to `p`. -/
theorem exists_mem_integralImage_nsmul_mul_eq {y t : Rational G T p} (a m : ℕ)
    (hm : p.Coprime m) (ht : t ∈ integralImage G T p) (hy : y = a • t) :
    ∃ t' ∈ integralImage G T p, y = (a * m) • t' := by
  obtain ⟨w, hw⟩ : IsUnit (m : ℤ_[p]) :=
    PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr hm)
  refine ⟨(↑w⁻¹ : ℤ_[p]) • t, Submodule.smul_mem _ _ ht, ?_⟩
  rw [hy, mul_smul, ← Nat.cast_smul_eq_nsmul ℤ_[p] m, ← hw, smul_smul, Units.mul_inv, one_smul]

end Langlands.GroupScheme.Tate.PrimeAdic

namespace Langlands.Global.PrimeToFiniteAdeleCoordinates

/-- Distinct retained places lie over distinct primes. -/
theorem placePrime_injective (p : ℕ) : Function.Injective (placePrime p) := fun _ _ hvw =>
  Subtype.ext (Rat.HeightOneSpectrum.primesEquiv.injective hvw)

end Langlands.Global.PrimeToFiniteAdeleCoordinates

namespace Langlands.GroupScheme.Tate.AwayPlace

open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates

variable {S : Scheme.{u}} (G : Grp (Over S)) [IsCommMonObj G.X] (T : Over S) (p : ℕ)

/-- An element of the rational away Tate module whose `ℓ`-adic coordinate is `k` times an
element of the integral `ℓ`-adic Tate image at every retained place is `k` times an element of
the integral away image. -/
theorem exists_mem_awayIntegralImage_nsmul_eq (k : ℕ) (w : RationalAway G T p)
    (h : ∀ v : PrimeToFinitePlace p, ∃ t ∈ PrimeAdic.integralImage G T (placePrime p v),
      tateEval G T p v w = k • t) :
    ∃ t ∈ awayIntegralImage G T p, w = k • t := by
  choose t ht hw using h
  rcases eq_or_ne k 0 with rfl | hk
  · refine ⟨0, zero_mem _, ?_⟩
    rw [zero_smul]
    exact ext_tateEval G T p fun v => by rw [hw v, zero_smul, map_zero]
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  refine ⟨(k : ℚ)⁻¹ • w, ?_, ?_⟩
  · rw [mem_awayIntegralImage]
    intro v
    rw [map_smul, hw v, ← Nat.cast_smul_eq_nsmul ℚ k, smul_smul, inv_mul_cancel₀ hk', one_smul]
    exact ht v
  · rw [← Nat.cast_smul_eq_nsmul ℚ k, smul_smul, mul_inv_cancel₀ hk', one_smul]

end Langlands.GroupScheme.Tate.AwayPlace

namespace Langlands.AbelianScheme.Tate.PrimeAdic

open Langlands.AlgebraicGeometry.FiniteEtale

variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  {hs : ∀ Y : Cover S, Finite (Fiber s Y)} {ht : ∀ Y : Cover S, Finite (Fiber t Y)}
  (htor : TorsionFiniteEtaleStatement.{u}) (A : AbelianScheme S)
  (p : ℕ) [Fact p.Prime] (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))

/-- If the transport of an integral element along a finite étale path and an integral element at
the target have the same level-`p ^ N` coordinate, their rational images differ by `p ^ N` times
an element of the integral image. -/
theorem exists_rationalTransport_sub_eq_nsmul (e : fiberFunctor s hs ≅ fiberFunctor t ht)
    (N : ℕ) (z : Integral A (Over.mk s) p) (z' : Integral A (Over.mk t) p)
    (h : evaluation A (Over.mk t) p N (transport htor A p hu e z) =
      evaluation A (Over.mk t) p N z') :
    ∃ y ∈ GroupScheme.Tate.PrimeAdic.integralImage A.toGrp (Over.mk t) p,
      rationalTransport htor A p hu e (toRational A (Over.mk s) p z) -
        toRational A (Over.mk t) p z' = (p ^ N) • y := by
  obtain ⟨y, hy⟩ := GroupScheme.Tate.PrimeAdic.exists_smul_eq_of_evaluation_eq_zero A.toGrp
    (Over.mk t) p (transport htor A p hu e z - z') N (by rw [map_sub, h, sub_self])
  refine ⟨toRational A (Over.mk t) p y, ⟨y, rfl⟩, ?_⟩
  rw [← toRational_transport, ← map_sub, ← hy, map_smul, Nat.cast_smul_eq_nsmul]

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.GroupScheme.Tate.AwayPlace (awayIntegralImage tateEval)
open Langlands.TateTwist.Divisibility (primePowerIndex)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ}

local notation "R" => Global.PrimeToFiniteAdeles p

section Point

variable [Fact p.Prime] {S : Scheme.{0}}

/-- Over a prime-local base, the powers of the prime below a retained place are units. -/
theorem placePrime_pow_isUnit (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))
    (v : PrimeToFinitePlace p) (m : ℕ) :
    IsUnit (((placePrime p v : ℕ) ^ m : ℕ) : Γ(S, ⊤)) :=
  awayIndex_isUnit s (primePowerIndex (fun k => Nat.Coprime k p) (placePrime p v)
    (fun k => (coprime_placePrime p v).pow_left k) m)

end Point

variable [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {S : Scheme.{0}} {s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p))}
    (X : HarrisKottwitzPrimeLocalTuple Dat P s)
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- Transport of the rational `ℓ`-adic Tate module of the tuple's abelian scheme along a finite
étale path between geometric points, at the prime `ℓ` below a retained place. -/
def primePath (v : PrimeToFinitePlace p) {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers) :
    Tate.PrimeAdic.Rational X.abelian (Over.mk a.hom) (placePrime p v) ≃ₗ[ℚ_[(placePrime p v : ℕ)]]
      Tate.PrimeAdic.Rational X.abelian (Over.mk a'.hom) (placePrime p v) :=
  Tate.PrimeAdic.rationalTransport torsionFiniteEtale X.abelian (placePrime p v)
    (placePrime_pow_isUnit s v) c

/-- The `ℓ`-adic coordinates of away transport are the `ℓ`-adic transports. -/
theorem tateEval_awayPath (v : PrimeToFinitePlace p) {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (z : X.AwayTate a) :
    tateEval X.abelian.toGrp (Over.mk a'.hom) p v (X.awayPath c z) =
      X.primePath v c (tateEval X.abelian.toGrp (Over.mk a.hom) p v z) :=
  Tate.AwayPlace.tateEval_rationalAwayTransport torsionFiniteEtale X.abelian p
    (awayIndex_isUnit s) c v z

/-- Transport between two geometric points of an element of the integral `ℓ`-adic image differs
from any element of the integral `ℓ`-adic image at the target by `k` times an element of the
integral image, when `k` is prime to `ℓ`. -/
theorem exists_primePath_sub_eq_nsmul_of_coprime (k : ℕ) (v : PrimeToFinitePlace p)
    (hk : (placePrime p v : ℕ).Coprime k) {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    {y : Tate.PrimeAdic.Rational X.abelian (Over.mk a.hom) (placePrime p v)}
    {y' : Tate.PrimeAdic.Rational X.abelian (Over.mk a'.hom) (placePrime p v)}
    (hy : y ∈ GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom)
      (placePrime p v))
    (hy' : y' ∈ GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a'.hom)
      (placePrime p v)) :
    ∃ t ∈ GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a'.hom)
        (placePrime p v), X.primePath v c y - y' = k • t := by
  have h1 : X.primePath v c y ∈ GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp
      (Over.mk a'.hom) (placePrime p v) :=
    (Tate.PrimeAdic.rationalTransport_mem_integralImage_iff torsionFiniteEtale X.abelian
      (placePrime p v) (placePrime_pow_isUnit s v) c y).mpr hy
  obtain ⟨t, ht, he⟩ := GroupScheme.Tate.PrimeAdic.exists_mem_integralImage_nsmul_mul_eq
    X.abelian.toGrp (Over.mk a'.hom) (placePrime p v) 1 k hk (Submodule.sub_mem _ h1 hy')
    (one_smul ℕ _).symm
  exact ⟨t, ht, by rw [he, one_mul]⟩

/-- If the transport of an integral `ℓ`-adic element and an integral `ℓ`-adic element at the
target have the same level-`ℓ ^ N` coordinate, their rational images differ by `ℓ ^ N * m` times
an element of the integral image, for every `m` prime to `ℓ`. -/
theorem exists_primePath_sub_eq_nsmul_of_evaluation (N m : ℕ) (v : PrimeToFinitePlace p)
    (hm : (placePrime p v : ℕ).Coprime m) {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v))
    (z' : Tate.PrimeAdic.Integral X.abelian (Over.mk a'.hom) (placePrime p v))
    (he : Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v) N
        (Tate.PrimeAdic.transport torsionFiniteEtale X.abelian (placePrime p v)
          (placePrime_pow_isUnit s v) c z) =
      Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v) N z') :
    ∃ t ∈ GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a'.hom)
        (placePrime p v),
      X.primePath v c (Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v) z) -
        Tate.PrimeAdic.toRational X.abelian (Over.mk a'.hom) (placePrime p v) z' =
          ((placePrime p v : ℕ) ^ N * m) • t := by
  obtain ⟨t, ht, hdiff⟩ := Tate.PrimeAdic.exists_rationalTransport_sub_eq_nsmul
    torsionFiniteEtale X.abelian (placePrime p v) (placePrime_pow_isUnit s v) c N z z' he
  exact GroupScheme.Tate.PrimeAdic.exists_mem_integralImage_nsmul_mul_eq X.abelian.toGrp
    (Over.mk a'.hom) (placePrime p v) _ m hm ht hdiff

variable [QuasiSeparatedSpace S] [FiniteDimensional ℚ A] [Nontrivial A]
    (pol : X.abelian ⟶ X.dualWitness.dual P) (hX : X.polarization = homToHomP p pol)
    (frame : ∀ (a : HarrisGeometricPoint S) (v : PrimeToFinitePlace p),
      PrimeWeilHom0Frame (placePrime p v : ℕ)
      P.preservation P.composition P.unitCoherence P.associativity P.comparison P.symmetry
      P.stability X.dualWitness.hasDual X.dualWitness.geometry X.dualWitness.inverseBundle
      X.dualWitness.evaluation compatibility (Over.mk a.hom) (Rationalization.ofHom pol) A
      X.rationalAction A (D.harrisHodgePELForm C))
    (Lat : Submodule ℤ A) [Submodule.IsLattice ℚ Lat]
    (integral : ∀ a v x, (frame a v).1 x ∈
        GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a.hom) (placePrime p v) ↔
      x ∈ Algebra.PadicLattice.padicSpan (placePrime p v : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Lat)
    (hint : ∀ x ∈ Lat, ∀ y ∈ Lat, D.harrisHodgePELForm C x y ∈ (algebraMap ℤ ℚ).range)
    (hpol : X.dualWitness.IsPolarization P pol)
    (hiso : ∀ᶠ v in cofinite,
      IsPrimeToPQuasiIsogeny (placePrime p v : ℕ) (homToHomP (placePrime p v : ℕ) pol))

/-- Congruence modulo `k` of the assembled away frames after transport, read off place by place:
if at every retained place the `ℓ`-adic frames at `a` and `a'` are congruent modulo `k` on the
`ℤ_ℓ`-span of `Lat` after transport, then the assembled away frames are congruent modulo `k` on
the integral away source of `Lat` after transport. -/
theorem awayFrameOfGeometric_congr_of_primePath (k : ℕ) {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (hloc : ∀ v : PrimeToFinitePlace p, ∀ y ∈ Algebra.PadicLattice.padicSpan
        (placePrime p v : ℕ) (TensorProduct.mk ℚ ℚ_[(placePrime p v : ℕ)] A 1) Lat,
      ∃ t ∈ GroupScheme.Tate.PrimeAdic.integralImage X.abelian.toGrp (Over.mk a'.hom)
        (placePrime p v), X.primePath v c ((frame a v).1 y) - (frame a' v).1 y = k • t) :
    ∀ x ∈ awayIntegralSource p Lat, ∃ t ∈ awayIntegralImage X.abelian.toGrp (Over.mk a'.hom) p,
      X.awayPath c ((X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat
          (integral a) hint hpol hiso).1 x) -
        (X.awayFrameOfGeometric hAway compatibility a' pol hX (frame a') Lat (integral a') hint
          hpol hiso).1 x = k • t := by
  intro x hx
  apply GroupScheme.Tate.AwayPlace.exists_mem_awayIntegralImage_nsmul_eq
  intro v
  rw [map_sub, X.tateEval_awayPath, X.tateEval_awayFrameOfGeometric,
    X.tateEval_awayFrameOfGeometric]
  exact hloc v _ ((mem_awayIntegralSource p Lat x).mp hx v)

/-- Congruence modulo `ℓ₀ ^ N` of the assembled away frames after transport, where `ℓ₀` is the
prime below a retained place `v₀`: it suffices that for every vector of the `ℤ_ℓ₀`-span of
`Lat` the `ℓ₀`-adic frame values at `a` and `a'` have integral lifts whose level-`ℓ₀ ^ N`
coordinates agree after transport. At the other retained places the congruence holds because
`ℓ₀ ^ N` is a unit there. -/
theorem awayFrameOfGeometric_congr_of_evaluation (v₀ : PrimeToFinitePlace p) (N : ℕ)
    {a a' : HarrisGeometricPoint S}
    (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers)
    (hev : ∀ y ∈ Algebra.PadicLattice.padicSpan (placePrime p v₀ : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat,
      ∃ (z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀))
        (z' : Tate.PrimeAdic.Integral X.abelian (Over.mk a'.hom) (placePrime p v₀)),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 y ∧
          Tate.PrimeAdic.toRational X.abelian (Over.mk a'.hom) (placePrime p v₀) z' =
            (frame a' v₀).1 y ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v₀) N
              (Tate.PrimeAdic.transport torsionFiniteEtale X.abelian (placePrime p v₀)
                (placePrime_pow_isUnit s v₀) c z) =
            Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v₀) N z') :
    ∀ x ∈ awayIntegralSource p Lat, ∃ t ∈ awayIntegralImage X.abelian.toGrp (Over.mk a'.hom) p,
      X.awayPath c ((X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat
          (integral a) hint hpol hiso).1 x) -
        (X.awayFrameOfGeometric hAway compatibility a' pol hX (frame a') Lat (integral a') hint
          hpol hiso).1 x = ((placePrime p v₀ : ℕ) ^ N) • t := by
  apply X.awayFrameOfGeometric_congr_of_primePath hAway compatibility pol hX frame Lat integral
    hint hpol hiso _ c
  intro v y hy
  by_cases hv : v = v₀
  · subst hv
    obtain ⟨z, z', hz, hz', he⟩ := hev y hy
    obtain ⟨t, ht, hdiff⟩ := X.exists_primePath_sub_eq_nsmul_of_evaluation N 1 v
      (Nat.coprime_one_right _) c z z' he
    rw [hz, hz', mul_one] at hdiff
    exact ⟨t, ht, hdiff⟩
  · have hne : (placePrime p v : ℕ) ≠ placePrime p v₀ := fun h =>
      hv (placePrime_injective p (Subtype.ext h))
    exact X.exists_primePath_sub_eq_nsmul_of_coprime _ v
      (((Nat.coprime_primes (placePrime p v).2 (placePrime p v₀).2).mpr hne).pow_right N) c
      ((integral a v y).mpr hy) ((integral a' v y).mpr hy)

variable [IsLocallyNoetherian S]

/-- **The away level of geometric `ℓ`-adic frames congruent modulo a prime power.** Let `ℓ₀` be
the prime below a retained place `v₀` and let `U` be the tame level of the points whose right
multiplication preserves the integral away source of a full lattice `Lat` and is congruent to
the identity on it modulo `ℓ₀ ^ N`. Choose at every geometric point `ℓ`-adic frames at all
retained places, each integral for `Lat`. Assume that for every path between geometric points
and every vector of the `ℤ_ℓ₀`-span of `Lat`, the `ℓ₀`-adic frame values at the two points have
integral lifts whose level-`ℓ₀ ^ N` coordinates agree after transport. Then the `U`-orbits of
the assembled away frames form an away level structure. -/
def awayLevelOfEvaluation (U : TameLevel D p) (v₀ : PrimeToFinitePlace p) (N : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : R ⊗[ℚ] A) ∈ awayIntegralSource p Lat ↔
          x ∈ awayIntegralSource p Lat) ∧
        ∀ x ∈ awayIntegralSource p Lat, ∃ y ∈ awayIntegralSource p Lat,
          x * (g.unop.val.1 : R ⊗[ℚ] A) - x = ((placePrime p v₀ : ℕ) ^ N) • y)
    (hev : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers),
      ∀ y ∈ Algebra.PadicLattice.padicSpan (placePrime p v₀ : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat,
      ∃ (z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀))
        (z' : Tate.PrimeAdic.Integral X.abelian (Over.mk a'.hom) (placePrime p v₀)),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 y ∧
          Tate.PrimeAdic.toRational X.abelian (Over.mk a'.hom) (placePrime p v₀) z' =
            (frame a' v₀).1 y ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v₀) N
              (Tate.PrimeAdic.transport torsionFiniteEtale X.abelian (placePrime p v₀)
                (placePrime_pow_isUnit s v₀) c z) =
            Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v₀) N z') :
    X.AwayLevel hAway compatibility U :=
  X.awayLevelOfGeometric hAway compatibility U Lat ((placePrime p v₀ : ℕ) ^ N) hU pol hX frame
    integral hint hpol hiso fun c =>
      X.awayFrameOfGeometric_congr_of_evaluation hAway compatibility pol hX frame Lat integral
        hint hpol hiso v₀ N c (hev c)

@[simp] theorem awayLevelOfEvaluation_orbit (U : TameLevel D p) (v₀ : PrimeToFinitePlace p)
    (N : ℕ)
    (hU : ∀ g : TameGroup D p, g ∈ U.subgroup ↔
      (∀ x, x * (g.unop.val.1 : R ⊗[ℚ] A) ∈ awayIntegralSource p Lat ↔
          x ∈ awayIntegralSource p Lat) ∧
        ∀ x ∈ awayIntegralSource p Lat, ∃ y ∈ awayIntegralSource p Lat,
          x * (g.unop.val.1 : R ⊗[ℚ] A) - x = ((placePrime p v₀ : ℕ) ^ N) • y)
    (hev : ∀ {a a' : HarrisGeometricPoint S}
      (c : fiberFunctor a.hom a.finiteFibers ≅ fiberFunctor a'.hom a'.finiteFibers),
      ∀ y ∈ Algebra.PadicLattice.padicSpan (placePrime p v₀ : ℕ)
        (TensorProduct.mk ℚ ℚ_[(placePrime p v₀ : ℕ)] A 1) Lat,
      ∃ (z : Tate.PrimeAdic.Integral X.abelian (Over.mk a.hom) (placePrime p v₀))
        (z' : Tate.PrimeAdic.Integral X.abelian (Over.mk a'.hom) (placePrime p v₀)),
        Tate.PrimeAdic.toRational X.abelian (Over.mk a.hom) (placePrime p v₀) z =
            (frame a v₀).1 y ∧
          Tate.PrimeAdic.toRational X.abelian (Over.mk a'.hom) (placePrime p v₀) z' =
            (frame a' v₀).1 y ∧
          Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v₀) N
              (Tate.PrimeAdic.transport torsionFiniteEtale X.abelian (placePrime p v₀)
                (placePrime_pow_isUnit s v₀) c z) =
            Tate.PrimeAdic.evaluation X.abelian (Over.mk a'.hom) (placePrime p v₀) N z')
    (a : HarrisGeometricPoint S) :
    (X.awayLevelOfEvaluation hAway compatibility pol hX frame Lat integral hint hpol hiso U v₀ N
        hU hev).orbit a =
      TameOrbit.mk U (fun x => (X.awayFrameOfGeometric hAway compatibility a pol hX (frame a) Lat
        (integral a) hint hpol hiso).1 x) := rfl

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
