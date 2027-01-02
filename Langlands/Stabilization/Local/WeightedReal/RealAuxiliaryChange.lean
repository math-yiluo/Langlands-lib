import Langlands.Stabilization.Local.WeightedReal.RealMatchingNormalization
import Langlands.Endoscopy.GeometricTransfer.ArchAuxiliaryDual

/-! # Change of auxiliary extension on real invariant and stable quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean ArchIntegrals
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

set_option maxHeartbeats 3500000 in
/-- The quotient induced by a fibre product multiplier and the reduction
of stable image comparison to invariant image comparison in MW V.2.1 (1). -/
def RealAuxiliaryChangeStatement : Prop :=
  Transfer.Archimedean.CentralAverageStatement.{0} →
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0}) (Y Z : SmoothTarget ℝ)
    (A : Glue Y.S Z.S Y.J.V Z.J.V) (hc : A.Covers) (ha : A.Equivariant),
    let k := stable_converges Y.S Y.J.V h
    let l := stable_converges Z.S Z.J.V h
    let B := upstairs Y.S Y.J.V k
    let C := upstairs Z.S Z.J.V l
    ∃ e : B.Q ≃L[ℂ] C.Q,
      (∀ f, e (B.proj f) = C.proj (A.tests f)) ∧
      (∀ (R : Set (rationalPoints Z.H)) (ρ : C.Q →L[ℂ] ℂ),
        ρ.comp e.toContinuousLinearMap ∈ B.supported (Y.E.project ⁻¹' (A.base ⁻¹' R)) ↔
          ρ ∈ C.supported (Z.E.project ⁻¹' R)) ∧
      ∀ (T : ∀ p : Regular Y.J.α, StableRepresentatives Y.J.α p)
        (U : ∀ p : Regular Z.J.α, StableRepresentatives Z.J.α p),
      let d := A.stableEquiv k l T U hc ha
      (∀ x, d (stabilize Y.S Y.J.V k T x) = stabilize Z.S Z.J.V l U (e x)) ∧
      ∀ (dc : Measure (rationalPoints Y.E.C.toGrp)) [dc.IsHaarMeasure]
        (dc' : Measure (rationalPoints Z.E.C.toGrp)) [dc'.IsHaarMeasure]
        (M : Submodule ℂ ((realArchOrbital Y.J.V (auxiliarySource Y.S) h).Q →L[ℂ] ℂ))
        (N : Submodule ℂ ((realArchOrbital Z.J.V (auxiliarySource Z.S) h).Q →L[ℂ] ℂ)),
      (∀ ρ : C.Q →L[ℂ] ℂ, ρ.comp e.toContinuousLinearMap ∈ realAuxiliaryImage h Y M ↔
        ρ ∈ realAuxiliaryImage h Z N) →
      (∀ ε : SI Z.S Z.J.V l U →L[ℂ] ℂ, ε.comp d.toContinuousLinearMap ∈ realStableImage h Y T M ↔
        ε ∈ realStableImage h Z U N) ∧
      ∀ (J J' : GroupScheme (Spec (CommRingCat.of ℝ))) (j : J ⟶ Y.J.G) (j' : J' ⟶ Z.J.G),
        IsDerivedSubgroup j → IsDerivedSubgroup j' →
        RealFibreConditions h Y.J (auxiliarySource Y.S) j M →
        RealFibreConditions h Z.J (auxiliarySource Z.S) j' N →
        ∀ ρ : C.Q →L[ℂ] ℂ,
          ρ.comp e.toContinuousLinearMap ∈ realAuxiliaryImage h Y
              (M ⊓ regularStableDual Y.J.V (auxiliarySource Y.S) h) ↔
            ρ ∈ realAuxiliaryImage h Z (N ⊓ regularStableDual Z.J.V (auxiliarySource Z.S) h)

end Langlands.Stabilization.Local.WeightedReal
