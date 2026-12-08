import Langlands.Shimura.Unitary.UnitaryBaseChangeNorm
import Langlands.Shimura.Unitary.UnitaryBaseChangeUnitaryIwasawa
import Langlands.Shimura.Unitary.KottwitzSatakeCoefficients

/-! # Algebraic normalization of Iwasawa coset sums

See `UnitaryBaseChangeSatakeAlgebra.md`.
-/

noncomputable section

open NumberField IsDedekindDomain.HeightOneSpectrum
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Shimura.UnitaryFundamentalLemma

open CentralSimpleUnitaryData KottwitzUnramified SatakeAlgebra LevelHecke
open Langlands.Global Langlands.GroupScheme
open Langlands.Global.AdelicFunctoriality (FinitePlacesAbove)

section Weighted

variable {Λ X : Type*} [AddCommGroup Λ] [AddCommMonoid X]
  (i : Λ →+ X) (r : Λ →+ ℤ) {z : ℂ} (hz : z ≠ 0)

/-- Push forward a rational group algebra along `i`, weighting a term of degree `m` by `z ^ r m`. -/
def weightedExponentMap : AddMonoidAlgebra ℚ Λ →ₐ[ℚ] AddMonoidAlgebra ℂ X :=
  AddMonoidAlgebra.lift ℚ (AddMonoidAlgebra ℂ X) Λ
    { toFun := fun m => AddMonoidAlgebra.single (i m.toAdd) (z ^ r m.toAdd)
      map_one' := by
        change AddMonoidAlgebra.single (i 0) (z ^ r 0) = 1
        rw [map_zero, map_zero, zpow_zero, AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        change AddMonoidAlgebra.single (i (a.toAdd + b.toAdd)) (z ^ r (a.toAdd + b.toAdd)) =
          AddMonoidAlgebra.single (i a.toAdd) (z ^ r a.toAdd) *
            AddMonoidAlgebra.single (i b.toAdd) (z ^ r b.toAdd)
        rw [map_add, map_add, zpow_add₀ hz, AddMonoidAlgebra.single_mul_single] }

theorem weightedExponentMap_single (m : Λ) (q : ℚ) :
    weightedExponentMap i r hz (AddMonoidAlgebra.single m q) =
      AddMonoidAlgebra.single (i m) ((q : ℂ) * z ^ r m) := by
  rw [weightedExponentMap, AddMonoidAlgebra.lift_single]
  change q • AddMonoidAlgebra.single (i m) (z ^ r m) = _
  rw [AddMonoidAlgebra.smul_single, Algebra.smul_def]
  rfl

variable {G : Type*} [Group G] {J B : Subgroup G} (ν : IwasawaValuation J B Λ)

/-- The normalized Satake transform is an algebra homomorphism obtained by weighting the
Iwasawa valuation's coset sum. -/
def weightedSatake : LevelHeckeAlgebra ℚ J →ₐ[ℚ] AddMonoidAlgebra ℂ X :=
  (weightedExponentMap i r hz).comp (ν.satake ℚ)

theorem weightedSatake_coeff (f : LevelHeckeAlgebra ℚ J) :
    (weightedSatake i r hz ν f).coeff =
      (heckeFun f).sum fun q x =>
        Finsupp.single (i (ν.coset q)) ((x : ℂ) * z ^ r (ν.coset q)) := by
  simp only [weightedSatake, AlgHom.comp_apply, IwasawaValuation.satake_apply,
    IwasawaValuation.transform, Finsupp.linearCombination_apply, map_finsuppSum,
    AddMonoidAlgebra.coeff_finsuppSum]
  refine Finsupp.sum_congr fun q _ => ?_
  rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one, weightedExponentMap_single,
    AddMonoidAlgebra.coeff_single]

end Weighted

variable {K : Type} [Field K] [NumberField K] {n p : ℕ} [Fact p.Prime]

/-- The additive exponent that controls the normalization factor. -/
def negRhoPairing : Exponents K n p →+ ℤ where
  toFun a := -rhoPairing a
  map_zero' := by rw [rhoPairing_zero, neg_zero]
  map_add' a b := by rw [rhoPairing_add, neg_add]

theorem primeSqrt_pos : 0 < Real.sqrt (p : ℝ) :=
  Real.sqrt_pos.2 (by exact_mod_cast (Fact.out : p.Prime).pos)

section Linear

variable [IsTotallyComplex K] (hp : IsUnramifiedAt (rationalPrimePlace p) K)

/-- The prescribed normalized linear Satake transform as a rational algebra homomorphism. -/
def linearSatakeAlgHom :
    LevelHeckeAlgebra ℚ (linearLevel K n p) →ₐ[ℚ] AddMonoidAlgebra ℂ (Exponents K n p) :=
  weightedSatake (AddMonoidHom.id _) negRhoPairing
    (Complex.ofReal_ne_zero.mpr (primeSqrt_pos (p := p)).ne') linearChartValuation

theorem linearSatakeAlgHom_coeff (φ : LevelHeckeAlgebra ℚ (linearLevel K n p)) :
    (linearSatakeAlgHom (K := K) (n := n) (p := p) φ).coeff =
      linearSatake (linearIwasawaExponents hp) φ := by
  rw [linearSatakeAlgHom, weightedSatake_coeff]
  rfl

end Linear

section Unitary

variable {E A : Type} [Field E] [NumberField E] [IsTotallyReal E] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
  (hp : IsUnramifiedAt (rationalPrimePlace p) K)

/-- The prescribed normalized unitary Satake transform as a rational algebra homomorphism. -/
def unitarySatakeAlgHom :
    LevelHeckeAlgebra ℚ (unitaryLevel c) →ₐ[ℚ] AddMonoidAlgebra ℂ (Exponents K n p) :=
  let e := unitaryExponentHom (E := E) (K := K) (n := n) (p := p)
  let r := (negRhoPairing (K := K) (n := n) (p := p)).comp e
  have hz : (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (primeSqrt_pos (p := p))).ne'
  weightedSatake e r hz (unitaryChartValuation c hp)

theorem unitarySatakeAlgHom_coeff (f : LevelHeckeAlgebra ℚ (unitaryLevel c)) :
    (unitarySatakeAlgHom c hp f).coeff =
      unitarySatake c (unitaryIwasawaExponents c hp) f := by
  rw [unitarySatakeAlgHom, weightedSatake_coeff]
  rfl

/-- After applying the norm, the linear transform uses the unitary weight on each norm fibre.
In particular the unweighted coefficients in that fibre are rational. -/
theorem mapDomain_linearSatake (φ : LevelHeckeAlgebra ℚ (linearLevel K n p)) :
    (linearSatake (linearIwasawaExponents hp) φ).mapDomain (normExponents E) =
      (heckeFun φ).sum fun q x =>
        let a := normExponents E (linearChartValuation.coset q)
        Finsupp.single a ((x : ℂ) * (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ (-rhoPairing a)) := by
  classical
  simp only [linearSatake, Finsupp.sum, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single]
  refine Finset.sum_congr rfl fun q _ => ?_
  change Finsupp.single _ ((_: ℂ) * (Real.sqrt (p : ℝ) : ℂ) ^
    (-rhoPairing (linearChartValuation.coset q))) = _
  rw [← unitarySatakeWeight_normExponents (E := E) (linearChartValuation.coset q)]
  rfl

theorem mapDomain_linearSatake_apply (φ : LevelHeckeAlgebra ℚ (linearLevel K n p))
    (a : Exponents K n p) :
    ((linearSatake (linearIwasawaExponents hp) φ).mapDomain (normExponents E)) a =
      ((heckeFun φ).mapDomain (normExponents E ∘ linearChartValuation.coset) a : ℚ) *
        (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ (-rhoPairing a) := by
  rw [mapDomain_linearSatake hp]
  exact KottwitzLocal.grouped_coefficients_apply (heckeFun φ)
    (normExponents E ∘ linearChartValuation.coset)
    (fun x => (Real.sqrt (Real.sqrt (p : ℝ)) : ℂ) ^ (-rhoPairing x)) a

end Unitary

end Langlands.Shimura.UnitaryFundamentalLemma
