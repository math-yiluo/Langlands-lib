import Langlands.Algebra.HarishChandra.ReductiveCartanRootIndex
import Langlands.Analysis.WeylDenominatorExponential
import Langlands.LinearAlgebra.FreudenthalWeylCharacter
import Langlands.Representation.Archimedean.HarishChandraCartanExponentialSpectrum

noncomputable section

open LieAlgebra Module
open Langlands.Algebra.HarishChandra Langlands.Geometry.Manifold Langlands.LinearAlgebra
open Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter
open scoped ContDiff Manifold

namespace Langlands.Archimedean

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

variable {C : LieSubalgebra ℝ (GroupLieAlgebra I G)}
  [C.complexification.IsCartanSubalgebra] [(derivedCartan C.complexification).IsCartanSubalgebra]
  [IsKilling ℂ (ComplexGroupLieAlgebra I G ⧸ center ℂ (ComplexGroupLieAlgebra I G))]
  [IsKilling ℂ (derivedSeries ℂ (ComplexGroupLieAlgebra I G) 1)]

local notation "𝔤" => GroupLieAlgebra I G
local notation "D" => derivedSeries ℂ (ComplexGroupLieAlgebra I G) 1
local notation "J" => derivedCartan C.complexification
local notation "P" => IsKilling.rootSystem (J)
local notation "Q" => crystallographicWeightDatum (P)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Evaluate a realized integral weight on the derived projection of the
    complexified real Cartan. -/
def cartanDerivedWeightCovector (e : V →ₗ[ℝ] C) (b : (P).Base) :
    Dual ℤ ((P).corootSpan ℤ) →+ (V →L[ℝ] ℂ) where
  toFun w :=
    ((((crystallographicWeightRealization (P) b w).comp
        (derivedCartanProjection C.complexification).toLinearMap).restrictScalars ℝ).comp
      (C.complexificationOfReal.comp e)).toContinuousLinearMap
  map_zero' := by ext x; simp
  map_add' u v := by ext x; simp

@[simp]
theorem cartanDerivedWeightCovector_root_apply (e : V →ₗ[ℝ] C)
    (b : (P).Base) (i : (J).root) (x : V) :
    cartanDerivedWeightCovector I e b ((Q).root i) x =
      liftedDerivedRoot i (C.complexificationOfReal (e x)) := by
  change crystallographicWeightRealization (P) b ((Q).root i)
    (derivedCartanProjection C.complexification (C.complexificationOfReal (e x))) = _
  rw [crystallographicWeightRealization_root, liftedDerivedRoot_apply]

variable {κ : Type*}

/-- The Weyl denominator on a real Cartan with the character twist of the
    translating adjoint automorphism. -/
def cartanExponentialWeylDenominator (a : G) (e : V →ₗ[ℝ] C)
    (d : CartanWeightBasis (J) κ) (b : (P).Base) : V → ℂ := by
  let ℓ : Dual ℤ ((P).corootSpan ℤ) →+ (V →L[ℝ] ℂ) := cartanDerivedWeightCovector I (C := C) e b
  exact @exponentialWeylDenominator V _ _ _ _ _ _ _ (Q) (crystallographicWeightDatumBase (P) b) _
    (crystallographicWeylVector (P) b)
    (d.automorphismWeightCharacter (derivedAutomorphism (complexAdjointLieEquiv I a)) b)
    ℓ

omit [FiniteDimensional ℝ V] in
private theorem exponentialWeylDenominator_sq_univ
    {M N α : Type*} [AddCommGroup M] [AddCommGroup N] [Fintype α]
    {R : RootPairing α ℤ M N} (B : R.Base)
    {ρ : M} (hρ : 2 • ρ = ∑ i ∈ posRoots B, R.root i)
    (χ : Multiplicative M →* ℂ) (ℓ : M →+ (V →L[ℝ] ℂ)) (x : V) :
    exponentialWeylDenominator B ρ χ ℓ x ^ 2 = (-1 : ℂ) ^ (posRoots B).card *
      ∏ i, (1 - χ (Multiplicative.ofAdd (R.root i)) * Complex.exp (ℓ (R.root i) x)) := by
  let f (i : α) : ℂ := 1 - χ (Multiplicative.ofAdd (R.root i)) * Complex.exp (ℓ (R.root i) x)
  have hs : ∏ i, f i = ∏ i ∈ posRoots B, (f i * f (negIdx R i)) := by
    have h := sum_eq_sum_posRoots_add_negIdx B (fun i => Additive.ofMul (f i))
    simpa only [toMul_sum, toMul_add, toMul_ofMul] using
      congrArg Additive.toMul h
  change _ = _ * ∏ i, f i
  rw [exponentialWeylDenominator_sq B hρ, hs]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only [f]
  rw [root_negIdx]

set_option maxHeartbeats 600000 in
open Classical in
/-- The square of the Cartan exponential denominator is the shifted
    characteristic coefficient, with the sign from the positive roots. -/
theorem cartanExponentialWeylDenominator_sq [I.Boundaryless] [T2Space G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : G) (hC : C ≤ realAdjointFixedSubalgebra I a) (e : V →ₗ[ℝ] C)
    (hR : CartanRootDecomposition C.complexification) (c : CartanWeightBasis C.complexification ι)
    (hD : CartanRootDecomposition (J)) (d : CartanWeightBasis (J) κ) (b : (P).Base) (x : V) :
    cartanExponentialWeylDenominator I a e d b x ^ 2 =
      (-1 : ℂ) ^ (posRoots (crystallographicWeightDatumBase (P) b)).card *
        ((shiftedAdjointCharpoly I (a * boundarylessExponential (G := G) I (e x : 𝔤))).coeff
          (finrank ℂ C.complexification) : ℂ) := by
  let F := c.liftedDerivedRootEquiv
  let B := crystallographicWeightDatumBase (P) b
  let ℓ := cartanDerivedWeightCovector I e b
  let A := complexAdjointLieEquiv I a
  let χ := d.automorphismWeightCharacter (derivedAutomorphism A) b
  let f (i : (J).root) : ℂ := 1 - χ (Multiplicative.ofAdd ((Q).root i)) *
    Complex.exp (ℓ ((Q).root i) x)
  have hA := complexAdjointLieEquiv_eq_self_of_mem_complexification I a hC
  have hfix (z : J) : derivedAutomorphism A (z : D) = (z : D) := by
    apply Subtype.ext
    exact hA (derivedCartanInclusion C.complexification z)
  have hf (i : (J).root) :
      f i = 1 - cartanExponentialAdjointEigenvalue I a c (e x) (F i).1 := by
    change 1 - χ (Multiplicative.ofAdd ((Q).root i)) * Complex.exp (ℓ ((Q).root i) x) =
      1 - c.fixedAutomorphismEigenvalue A (c.liftedDerivedRootIndex i) *
        Complex.exp (c.weight (c.liftedDerivedRootIndex i) (C.complexificationOfReal (e x)))
    have hχ : χ (Multiplicative.ofAdd ((Q).root i)) =
        d.automorphismRootScalar (derivedAutomorphism A) i :=
      d.automorphismWeightCharacter_root (derivedAutomorphism A) hD hfix b i
    have hℓ : ℓ ((Q).root i) x = liftedDerivedRoot i (C.complexificationOfReal (e x)) :=
      cartanDerivedWeightCovector_root_apply I (C := C) e b i x
    have hscale := c.fixedAutomorphismEigenvalue_liftedDerivedRootIndex A hR hA d hD i
    have hweight := LinearMap.congr_fun (c.weight_liftedDerivedRootIndex i)
      (C.complexificationOfReal (e x))
    exact congrArg₂ (fun s t : ℂ => 1 - s * Complex.exp t)
      (hχ.trans hscale.symm) (hℓ.trans hweight.symm)
  have hprod :
      ((shiftedAdjointCharpoly I (a * boundarylessExponential (G := G) I (e x : 𝔤))).coeff
        (finrank ℂ C.complexification) : ℂ) = ∏ i, f i := by
    let g (j : ι) := 1 - cartanExponentialAdjointEigenvalue I a c (e x) j
    let coeff (k : ℕ) : ℂ :=
      ((shiftedAdjointCharpoly I (a * boundarylessExponential (G := G) I (e x : 𝔤))).coeff k : ℂ)
    have hc := congrArg coeff (card_zeroWeights_eq_finrank_cartan I hR c)
    calc
      coeff (finrank ℂ C.complexification) = ∏ j ∈ Finset.univ.filter (fun j => c.weight j ≠ 0), g j :=
        hc.symm.trans (shiftedAdjointCharpoly_coeff_cartan_exponential I a hC hR c (e x))
      _ = ∏ j : {j // c.weight j ≠ 0}, g j.1 := Finset.prod_subtype _ (by simp) g
      _ = ∏ i, f i := (Fintype.prod_equiv F f (fun j => g j.1) hf).symm
  have hρ : 2 • crystallographicWeylVector (P) b = ∑ i ∈ posRoots B, (Q).root i :=
    (twice_crystallographicWeylVector (P) b).trans (finsum_posRoots B _)
  exact (exponentialWeylDenominator_sq_univ B hρ χ ℓ x).trans
    (congrArg (fun z : ℂ => (-1 : ℂ) ^ (posRoots B).card * z) hprod.symm)

/-- The norm square of the Cartan denominator is the absolute shifted
    characteristic coefficient. -/
theorem norm_cartanExponentialWeylDenominator_sq [I.Boundaryless] [T2Space G]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : G) (hC : C ≤ realAdjointFixedSubalgebra I a) (e : V →ₗ[ℝ] C)
    (hR : CartanRootDecomposition C.complexification) (c : CartanWeightBasis C.complexification ι)
    (hD : CartanRootDecomposition (J)) (d : CartanWeightBasis (J) κ) (b : (P).Base) (x : V) :
    ‖cartanExponentialWeylDenominator I a e d b x‖ ^ 2 =
      |(shiftedAdjointCharpoly I (a * boundarylessExponential (G := G) I (e x : 𝔤))).coeff
        (finrank ℂ C.complexification)| := by
  have h := congrArg norm (cartanExponentialWeylDenominator_sq I a hC e hR c hD d b x)
  simpa only [norm_pow, norm_mul, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real,
    Real.norm_eq_abs] using h

end Langlands.Archimedean
