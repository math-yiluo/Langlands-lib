import Langlands.Algebra.ComplexifiedCartanForm
import Langlands.Algebra.HarishChandra.ReductiveCartanWeightQuadratic
import Langlands.Representation.Archimedean.HarishChandraCartanDenominator
import Langlands.Representation.Archimedean.RealAdjointTransverseWeightPotential
import Batteries.Tactic.OpenPrivate

noncomputable section

open LieAlgebra Module
open Langlands.Algebra.HarishChandra Langlands.Analysis Langlands.Geometry.Manifold
open Langlands.LinearAlgebra Langlands.LinearAlgebra.DominantTriangular Langlands.LinearAlgebra.WeylCharacter
open scoped ContDiff Manifold

namespace Langlands.Archimedean

open private lieInvariant_bilinForm_baseChange from
  Langlands.Representation.Archimedean.RealAdjointTransverseWeightPotential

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
local notation "J" => derivedCartan C.complexification
local notation "P" => IsKilling.rootSystem (J)
local notation "Q" => crystallographicWeightDatum (P)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The quadratic value of the Weyl shift for the Cartan parameter form. -/
def cartanDenominatorEigenvalue {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (c : Basis ι ℝ V)
    (e : V →ₗ[ℝ] C) (b : (P).Base) : ℂ :=
  complexCovectorQuadratic B hB c
    (cartanDerivedWeightCovector I (C := C) e b (crystallographicWeylVector (P) b))

set_option maxHeartbeats 600000 in
private theorem complexCovectorQuadratic_cartanDerivedWeightCovector_weyl
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B₀ : LinearMap.BilinForm ℝ 𝔤) (hI : B₀.lieInvariant 𝔤) (hS : B₀.IsSymm)
    (hC : (B₀.restrict C.toSubmodule).Nondegenerate)
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (c : Basis ι ℝ V)
    (e : V ≃ₗ[ℝ] C) (hBC : ∀ x y, B x y = B₀ (e x : 𝔤) (e y : 𝔤))
    (b : (P).Base) (w : reflectionGroup (Q)) (μ : Dual ℤ ((P).corootSpan ℤ)) :
    complexCovectorQuadratic B hB c (cartanDerivedWeightCovector I (C := C) e.toLinearMap b (w.1 μ)) =
      complexCovectorQuadratic B hB c (cartanDerivedWeightCovector I (C := C) e.toLinearMap b μ) := by
  let BC := B₀.baseChange ℂ
  let BCC := BC.restrict C.complexification.toSubmodule
  let hBCC : BCC.Nondegenerate := C.nondegenerate_baseChange_bilinForm_restrict B₀ hC
  let cC := C.complexificationBasis (c.map e)
  let j := C.complexificationOfReal.comp e.toLinearMap
  have hj (i : ι) : j (c i) = cC i := by
    change C.complexificationOfReal (e (c i)) = C.complexificationBasis (c.map e) i
    rw [C.complexificationBasis_apply, Basis.map_apply]
  have hpair (x y : V) : BCC (j x) (j y) = (B x y : ℂ) := by
    rw [hBC]
    exact C.baseChange_bilinForm_complexificationOfReal B₀ (e x) (e y)
  have hq (ν : Dual ℤ ((P).corootSpan ℤ)) :
      complexCovectorQuadratic B hB c (cartanDerivedWeightCovector I (C := C) e.toLinearMap b ν) =
        bilinFormInverseCovectorQuadratic BCC hBCC (liftedDerivedWeight b ν) :=
    complexCovectorQuadratic_restrictScalars B hB c BCC hBCC cC j hj hpair (liftedDerivedWeight b ν)
  have hCI : BC.lieInvariant (ComplexGroupLieAlgebra I G) := lieInvariant_bilinForm_baseChange hI
  have hCS : BC.IsSymm := LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℂ (LinearMap.BilinForm.isSymm_iff.mp hS))
  exact (hq (w.1 μ)).trans
    ((bilinFormInverseCovectorQuadratic_liftedDerivedWeight_weyl BC hCI hCS hBCC b w μ).trans
      (hq μ).symm)

set_option maxHeartbeats 600000 in
/-- The twisted Cartan denominator is an eigenfunction of the
    constant-coefficient Cartan Laplacian. -/
theorem bilinFormLaplacian_cartanExponentialWeylDenominator
    {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (a : G) (d : CartanWeightBasis (J) κ) (e : V ≃ₗ[ℝ] C) (b : (P).Base)
    (B₀ : LinearMap.BilinForm ℝ 𝔤) (hI : B₀.lieInvariant 𝔤) (hS : B₀.IsSymm)
    (hC : (B₀.restrict C.toSubmodule).Nondegenerate)
    (B : LinearMap.BilinForm ℝ V) (hB : B.Nondegenerate) (c : Basis ι ℝ V)
    (hBC : ∀ x y, B x y = B₀ (e x : 𝔤) (e y : 𝔤)) (x : V) :
    bilinFormLaplacian B hB c (cartanExponentialWeylDenominator I (C := C) a e.toLinearMap d b) x =
      cartanDenominatorEigenvalue I (C := C) B hB c e.toLinearMap b *
        cartanExponentialWeylDenominator I (C := C) a e.toLinearMap d b x := by
  let q := crystallographicWeightDatumBase (P) b
  let ρ := crystallographicWeylVector (P) b
  let χ := d.automorphismWeightCharacter (derivedAutomorphism (complexAdjointLieEquiv I a)) b
  let ℓ := cartanDerivedWeightCovector I (C := C) e.toLinearMap b
  have hw := @complexCovectorQuadratic_cartanDerivedWeightCovector_weyl
    E _ _ _ H _ I G _ _ _ _ C _ _ _ _ V _ _ _ ι _ _ B₀ hI hS hC B hB c e hBC b
  have he := fun w : reflectionGroup (Q) => hw w ρ
  classical
  let cW : Basis b.support ℤ ((P).corootSpan ℤ) := b.flip.toWeightBasisInt
  let : Module.Free ℤ (Dual ℤ ((P).corootSpan ℤ)) := Module.Free.of_basis cW.dualBasis
  let : Module.Finite ℤ (Dual ℤ ((P).corootSpan ℤ)) := Module.Finite.of_basis cW.dualBasis
  have hρ (i : q.support) : (Q).toLinearMap ρ ((Q).coroot i) = 1 :=
    crystallographicWeylVector_pairing_simple (P) b i
  have hr := @bilinFormLaplacian_exponentialWeylDenominator V _ _
    (Dual ℤ ((P).corootSpan ℤ)) ((P).corootSpan ℤ) ((J).root) _ _ (Q) q _
    (crystallographicWeightDatum_isReduced (P)) _ _ ι _ _ B hB c ρ hρ χ ℓ he x
  exact hr

set_option maxHeartbeats 600000 in
/-- The Cartan denominator is smooth on the real parameter space. -/
theorem contDiff_cartanExponentialWeylDenominator {κ : Type*}
    (a : G) (e : V →ₗ[ℝ] C) (d : CartanWeightBasis (J) κ) (b : (P).Base) :
    ContDiff ℝ ∞ (cartanExponentialWeylDenominator I a e d b) := by
  let q := crystallographicWeightDatumBase (P) b
  let ρ := crystallographicWeylVector (P) b
  let χ := d.automorphismWeightCharacter (derivedAutomorphism (complexAdjointLieEquiv I a)) b
  let ℓ := cartanDerivedWeightCovector I (C := C) e b
  have hfun : cartanExponentialWeylDenominator I a e d b =
      fun x => (χ (Multiplicative.ofAdd ρ) * Complex.exp (ℓ ρ x)) *
        ∏ i ∈ posRoots q, (1 - χ (Multiplicative.ofAdd (-(Q).root i)) *
          Complex.exp (-ℓ ((Q).root i) x)) :=
    funext (exponentialWeylDenominator_apply q ρ χ ℓ)
  rw [hfun]
  exact (contDiff_const.mul (ℓ ρ).contDiff.cexp).mul
    (contDiff_prod fun i _ => contDiff_const.sub
      (contDiff_const.mul ((ℓ ((Q).root i)).contDiff.neg.cexp)))

end Langlands.Archimedean
