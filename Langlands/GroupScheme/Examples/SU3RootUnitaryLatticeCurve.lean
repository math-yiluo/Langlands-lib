import Langlands.GroupScheme.Examples.SU3RootUnitaryWeilCurve

/-! # Linear curves through the congruence points of the restricted unitary lattice models

Let `L / K` be a ramified separable quadratic extension, `O` the valuation ring of `K`, and
`A → O` a finite projective extension of local domains with fraction fields `F → K`. For real
depths `r, s`, let `R_{O/A} X_{r,s}` be the canonical restriction of the lattice model `X_{r,s}`
of the unitary parameter group `U_{L/K}` (Kaletha–Prasad (C.4.1)–(C.4.2)), with integral
coordinates `(α, β) ∈ O² × O` given by its lattice chart.

This module computes, for a congruence point of this model, a polynomial curve through it.
If `𝔪_A^n O = b O`, every point of the `n`-th congruence kernel has integral coordinates
`(b α, b β)`. The linear curve `c ↦ (c α, c β)` over `A[X]` passes through the identity at
`c = 0`, through the given point at `c = b`, and its value at any `c ∈ A` is the unitary
parameter `(c u₀, c z₀ + c² λ u₀ σ(u₀))`, where `(u₀, z₀ + λ u₀ σ(u₀))` is the unitary
parameter of the field coordinates of `(α, β)`, `λ` is the trace-one element of the chart and
`σ` is the conjugation of `L / K`.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.SU3Root

section FieldPointScaling

variable {k L : Type*} [Field k] [Field L] [Algebra k L] [Algebra.IsQuadraticExtension k L]
  [Algebra.IsSeparable k L] {J : Type*} [Fintype J]

/-- Multiplying both field coordinates of a chart point by `c` multiplies the first
coordinate `u` of the unitary parameter by `c`. -/
theorem first_fieldPoint_mul (D : CoordinateData k L J) (α : J → k) (β c : k) :
    (fieldPoint D (fun i => c * α i) (c * β)).first =
      algebraMap k L c * (fieldPoint D α β).first := by
  rw [first_fieldPoint, first_fieldPoint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, mul_assoc]

/-- Multiplying both field coordinates `(α, β)` of a chart point by `c` turns the second
coordinate of the unitary parameter into `c z₀ + c² λ u₀ σ(u₀)`, where `u₀` is the first
coordinate of the parameter of `(α, β)`, `z₀ = β f` for the trace-zero generator `f` of the
chart, `λ` is its trace-one element and `σ` is the conjugation of `L / k`. -/
theorem second_fieldPoint_mul (D : CoordinateData k L J) (α : J → k) (β c : k) :
    (fieldPoint D (fun i => c * α i) (c * β)).second =
      algebraMap k L c * (algebraMap k L β * D.center) +
        algebraMap k L c ^ 2 * (D.traceOne * (fieldPoint D α β).first *
          conjugation k L (fieldPoint D α β).first) := by
  rw [second_fieldPoint, first_fieldPoint_mul]
  simp only [map_mul, AlgEquiv.commutes]
  ring

end FieldPointScaling

namespace IsRamifiedQuadraticValuation

open IntegralChart

attribute [local instance] canonicalWeilPoints_unitaryAffine canonicalWeilPoints_unitaryFinite
  canonicalWeilPoints_modelSmooth

variable (A F O K L : Type u)
  [CommRing A] [IsDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
  [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K]
  [Algebra A O] [Algebra A K] [Algebra F K]
  [IsScalarTower A O K] [IsScalarTower A F K]
  [Module.Finite A O] [Module.Projective A O]
  [Field L] [Algebra K L] [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]
  {ω : AddValuation L (WithTop ℝ)}
  (hω : IsRamifiedQuadraticValuation K L ω)
  (hO : IsValuationIntegers O K ω)

/-- The coordinate formula for the integral points of the canonical restricted chart model,
stated for the canonical restricted lattice model. -/
theorem canonicalWeilRationalPointsEquiv_latticeModel_integralPointMap (r s : ℝ)
    (x : ((hω.latticeChart hO r s).canonicalWeilModel A F O K L).integralSections) :
    canonicalWeilRationalPointsEquiv A F O K L
        ((hω.canonicalWeilLatticeModel A F O K L hO r s).integralPointMap x) =
      fieldPoint (hω.latticeChart hO r s).data
        (fun i => algebraMap O K
          (((hω.latticeChart hO r s).canonicalWeilIntegralCoordinatesEquiv A F O K L x).vec i))
        (algebraMap O K
          ((hω.latticeChart hO r s).canonicalWeilIntegralCoordinatesEquiv A F O K L x).scalar) :=
  (hω.latticeChart hO r s).canonicalWeilRationalPointsEquiv_integralPointMap A F O K L x

/-- In the canonical restricted lattice model, the integral point with coordinates
`(b α, b β)` is the unitary parameter whose coordinates are those of `(α, β)` multiplied by
the image of `b`. -/
theorem canonicalWeilLatticeModel_integralPointMap_smul (r s : ℝ)
    (α : ULift.{u} (Fin 2) → O) (β : O) (b : A) :
    (hω.canonicalWeilLatticeModel A F O K L hO r s).integralPointMap
        (((hω.latticeChart hO r s).canonicalWeilIntegralCoordinatesEquiv A F O K L).symm
          ⟨fun i => b • α i, b • β⟩) =
      (canonicalWeilRationalPointsEquiv A F O K L).symm
        (fieldPoint (hω.latticeChart hO r s).data
          (fun i => algebraMap F K (algebraMap A F b) * algebraMap O K (α i))
          (algebraMap F K (algebraMap A F b) * algebraMap O K β)) := by
  have h (z : O) : algebraMap O K (b • z) =
      algebraMap F K (algebraMap A F b) * algebraMap O K z := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply A O K,
      IsScalarTower.algebraMap_apply A F K]
  rw [MulEquiv.eq_symm_apply]
  refine (hω.canonicalWeilRationalPointsEquiv_latticeModel_integralPointMap
    A F O K L hO r s _).trans ?_
  rw [MulEquiv.apply_symm_apply]
  simp only [h]

/-- **Linear curves through congruence points.** Suppose `𝔪_A^n O = b O`. Every point `y` of
the `n`-th congruence kernel of the canonical restricted lattice model `R_{O/A} X_{r,s}` lies on
a curve `w` over `A[X]` with an integral tangent `Y` at the identity, whose value at `b` is
`y`, and whose value at every `c ∈ A` is an integral point with unitary parameter
`(c u₀, c z₀ + c² λ u₀ σ(u₀))`, where `λ` is the trace-one element of the lattice chart. -/
theorem exists_linearCurve_of_mem_congruenceKernelAt [IsLocalRing A] (r s : ℝ) (n : ℕ+)
    (y : (hω.canonicalWeilLatticeModel A F O K L hO r s).congruenceKernelAt n) (b : A)
    (hJ : ((IsLocalRing.maximalIdeal A) ^ (n : ℕ)).map (algebraMap A O) =
      Ideal.span {algebraMap A O b}) :
    ∃ (w : Lie.AffinePoints (hω.canonicalWeilLatticeModel A F O K L hO r s).group A[X])
      (u₀ z₀ : L) (Y : (hω.canonicalWeilLatticeModel A F O K L hO r s).LieModule),
      Y.toMul.val = Lie.affineMap (hω.canonicalWeilLatticeModel A F O K L hO r s).group
        (aeval (TrivSqZeroExt.inr 1 : DualNumber A)) w ∧
      AffineWeil.sectionsCoeffEquiv A (hω.canonicalWeilLatticeModel A F O K L hO r s).group
          y.val =
        Lie.affineMap (hω.canonicalWeilLatticeModel A F O K L hO r s).group (aeval b) w ∧
      ∀ c : A, ∃ y' : (hω.canonicalWeilLatticeModel A F O K L hO r s).integralSections,
        AffineWeil.sectionsCoeffEquiv A (hω.canonicalWeilLatticeModel A F O K L hO r s).group
            y' =
          Lie.affineMap (hω.canonicalWeilLatticeModel A F O K L hO r s).group (aeval c) w ∧
        (canonicalWeilRationalPointsEquiv A F O K L
            ((hω.canonicalWeilLatticeModel A F O K L hO r s).integralPointMap y')).first =
          algebraMap K L (algebraMap F K (algebraMap A F c)) * u₀ ∧
        (canonicalWeilRationalPointsEquiv A F O K L
            ((hω.canonicalWeilLatticeModel A F O K L hO r s).integralPointMap y')).second =
          algebraMap K L (algebraMap F K (algebraMap A F c)) * z₀ +
            algebraMap K L (algebraMap F K (algebraMap A F c)) ^ 2 *
              (hω.traceOneMax * u₀ * conjugation K L u₀) := by
  let C := hω.latticeChart hO r s
  let e := C.canonicalWeilIntegralCoordinatesEquiv A F O K L
  have hy := (C.mem_congruenceKernelAt_canonicalWeilModel_iff A F O K L n y.val).1 y.property
  rw [hJ] at hy
  choose α hα using fun i => Ideal.mem_span_singleton'.mp (hy.1 i)
  obtain ⟨β, hβ⟩ := Ideal.mem_span_singleton'.mp hy.2
  have hy' : y.val = e.symm ⟨fun i => b • α i, b • β⟩ := by
    apply e.injective
    rw [MulEquiv.apply_symm_apply]
    apply BilinearCoordinate.Coordinates.ext
    · funext i
      simpa only [Algebra.smul_def, mul_comm] using (hα i).symm
    · simpa only [Algebra.smul_def, mul_comm] using hβ.symm
  obtain ⟨Y, hY⟩ := C.linearCurve_has_tangent A F α β
  refine ⟨C.linearCurve A F α β,
    (fieldPoint C.data (fun i => algebraMap O K (α i)) (algebraMap O K β)).first,
    algebraMap K L (algebraMap O K β) * C.data.center, Y, hY, ?_, fun c => ?_⟩
  · rw [hy']
    exact (C.linearCurve_eval A F α β b).symm
  · refine ⟨e.symm ⟨fun i => c • α i, c • β⟩, (C.linearCurve_eval A F α β c).symm, ?_⟩
    rw [hω.canonicalWeilLatticeModel_integralPointMap_smul A F O K L hO r s α β c,
      MulEquiv.apply_symm_apply]
    exact ⟨first_fieldPoint_mul C.data _ _ _, second_fieldPoint_mul C.data _ _ _⟩

end IsRamifiedQuadraticValuation

end Langlands.GroupScheme.SU3Root
