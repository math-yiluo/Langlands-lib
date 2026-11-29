import Langlands.Geometry.Analytic.AffineAnalytificationChartBaseChangeProof

/-! # Coherent comparison of scalar extension on bounded charts of affine analytification -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v w w'

namespace Langlands.Analytic.AffineAnalytification

open PresentedAffinoidAlgebra
open PresentedAffinoidAlgebra.GroundFieldExtension (iota iota_coordinate map_iota)

variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (L : Type v) [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
  [NormedAlgebra K L] {A : Type w} [CommRing A] [Algebra K A]
  (P : FinitePolynomialPresentation K A) (r : PositivePolyradius (Fin P.arity))

local notation "extendedChart" P:max r:max =>
  PresentedAffinoidAlgebra.GroundFieldExtension.algebra K L (PolynomialLocus.chart P r)
local notation "baseChangedChart" P:max r:max =>
  PolynomialLocus.chart (baseChangePresentation K L P) r

/-- The bounded comparison between the extended chart and the chart of the
algebraic base change at the same polyradius. -/
def chartBaseChangeEquiv : BoundedAlgEquiv L (extendedChart P r) (baseChangedChart P r) :=
  Classical.choose (affineAnalytificationChartBaseChange K L A P r)

/-- The comparison carries the original algebra leg to the second tensor factor. -/
@[simp]
theorem chartBaseChangeEquiv_algebraMap (a : A) :
    chartBaseChangeEquiv K L P r
        (iota K L (PolynomialLocus.chart P r) (PolynomialLocus.algebraMap P r a)) =
      PolynomialLocus.algebraMap (baseChangePresentation K L P) r ((1 : L) ⊗ₜ[K] a) :=
  Classical.choose_spec (affineAnalytificationChartBaseChange K L A P r) a

omit [CompleteSpace K] [CompleteSpace L] in
private theorem iota_algebraMap_X (i : Fin P.arity) :
    iota K L (PolynomialLocus.chart P r) (PolynomialLocus.algebraMap P r (P.map (MvPolynomial.X i))) =
      coordinate L (extendedChart P r) i := by
  have h := (PolynomialLocus.algebraMap_map P r (MvPolynomial.X i)).trans
    (PolynomialLocus.polynomialMap_X P r i)
  exact (congrArg (fun a : PolynomialLocus.chart P r => iota K L _ a) h).trans
    (iota_coordinate K L (PolynomialLocus.chart P r) i)

/-- The bounded comparison is the identity on the names of the polynomial coordinates. -/
@[simp]
theorem chartBaseChangeEquiv_coordinate (i : Fin P.arity) :
    chartBaseChangeEquiv K L P r (coordinate L (extendedChart P r) i) =
      coordinate L (baseChangedChart P r) i := by
  rw [← iota_algebraMap_X K L P r i, chartBaseChangeEquiv_algebraMap]
  let Q := baseChangePresentation K L P
  exact (congrArg (fun a : L ⊗[K] A => PolynomialLocus.algebraMap Q r a)
    (baseChangePresentation_map_X K L P i).symm).trans
    ((PolynomialLocus.algebraMap_map Q r (MvPolynomial.X i)).trans
      (PolynomialLocus.polynomialMap_X Q r i))

/-- Coordinates determine the bounded comparison, independently of the construction
of an inverse. -/
theorem chartBaseChangeEquiv_toBoundedAlgHom_unique
    (f : BoundedAlgHom L (extendedChart P r) (baseChangedChart P r))
    (h : ∀ a : A, f (iota K L (PolynomialLocus.chart P r) (PolynomialLocus.algebraMap P r a)) =
      PolynomialLocus.algebraMap (baseChangePresentation K L P) r ((1 : L) ⊗ₜ[K] a)) :
    f = (chartBaseChangeEquiv K L P r).toBoundedAlgHom := by
  apply hom_ext_coordinate
  intro i
  rw [← iota_algebraMap_X K L P r i, h, BoundedAlgEquiv.toBoundedAlgHom_apply,
    chartBaseChangeEquiv_algebraMap]

variable {B : Type w'} [CommRing B] [Algebra K B]

/-- A pair of bounded chart maps inducing the same polynomial-algebra map on the
original leg commutes with the chart comparisons after extending scalars. -/
theorem chartBaseChangeEquiv_naturality
    (Q : FinitePolynomialPresentation K B) (s : PositivePolyradius (Fin Q.arity))
    (f : A →ₐ[K] B)
    (b : BoundedAlgHom K (PolynomialLocus.chart P r) (PolynomialLocus.chart Q s))
    (bL : BoundedAlgHom L (baseChangedChart P r) (baseChangedChart Q s))
    (hb : ∀ a, b (PolynomialLocus.algebraMap P r a) = PolynomialLocus.algebraMap Q s (f a))
    (hbL : ∀ a, bL (PolynomialLocus.algebraMap (baseChangePresentation K L P) r
      ((1 : L) ⊗ₜ[K] a)) = PolynomialLocus.algebraMap (baseChangePresentation K L Q) s
      ((1 : L) ⊗ₜ[K] f a)) :
    (chartBaseChangeEquiv K L Q s).toBoundedAlgHom.comp
      (PresentedAffinoidAlgebra.GroundFieldExtension.map K L b) =
      bL.comp (chartBaseChangeEquiv K L P r).toBoundedAlgHom := by
  apply hom_ext_coordinate
  intro i
  rw [← iota_algebraMap_X K L P r i]
  simp only [BoundedAlgHom.comp_apply, map_iota, hb, BoundedAlgEquiv.toBoundedAlgHom_apply,
    chartBaseChangeEquiv_algebraMap, hbL]

/-- The bounded chart comparisons respect the restriction between any two
nested polyradii, retaining the actual closed-kernel quotient maps. -/
theorem chartBaseChangeEquiv_restriction (s : PositivePolyradius (Fin P.arity))
    (h : ∀ i, s i ≤ r i) :
    (chartBaseChangeEquiv K L P s).toBoundedAlgHom.comp
      (PresentedAffinoidAlgebra.GroundFieldExtension.map K L (PolynomialLocus.restriction P r s h)) =
      (PolynomialLocus.restriction (baseChangePresentation K L P) r s h).comp
        (chartBaseChangeEquiv K L P r).toBoundedAlgHom :=
  chartBaseChangeEquiv_naturality K L P r P s (AlgHom.id K A) _ _
    (PolynomialLocus.restriction_algebraMap P r s h)
    (fun a => PolynomialLocus.restriction_algebraMap (baseChangePresentation K L P) r s h
      ((1 : L) ⊗ₜ[K] a))

end Langlands.Analytic.AffineAnalytification
