import Langlands.AbelianScheme.ChevalleyRankSemicontinuity
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Specialization of the affine rank on a trait -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- In a smooth commutative group scheme with geometrically connected fibres over a DVR,
every upper bound on the geometric affine rank at the closed point holds at the generic point. -/
def ChevalleyRankDvrSpecializationStatement : Prop :=
  ∀ (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
    (P : CommGroupScheme (Spec R)), Smooth P.X.hom → GeometricallyConnected P.X.hom →
    ∀ n : ℕ, IsLocalRing.closedPoint R ∈ chevalleyRankLocus P (fun _ t => t ≤ n) →
      (⟨⊥, inferInstance⟩ : PrimeSpectrum R) ∈ chevalleyRankLocus P (fun _ t => t ≤ n)

end Langlands.AbelianScheme
