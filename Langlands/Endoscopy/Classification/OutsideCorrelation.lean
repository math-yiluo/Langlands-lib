import Langlands.Endoscopy.Classification.OutsideInfinity
import Langlands.Stabilization.Global.HeckeCorrelation

/-! # Mixed correlations on the joint infinite factor -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Global
namespace Langlands.Endoscopy.Classification

/-- The mixed correlation uses a left Haar integral and conjugates the second entry. -/
def Late.mixedCorrelation {H : Type} [Group H] [MeasurableSpace H] (ν : Measure H)
    (f g : H → ℂ) (x : H) : ℂ := ∫ a, f a * conj (g (x⁻¹ * a)) ∂ν

/-- Closure at infinity for any Haar normalization. -/
def OutsideCorrelationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    (D : HeckeData F G), IsConnectedReductive G → D.X = ⊥ → D.θ = .refl _ →
    ∀ [MeasurableSpace (InfiniteAdelicGroupPoints F G)] [BorelSpace (InfiniteAdelicGroupPoints F G)]
      (ν : Measure (InfiniteAdelicGroupPoints F G)) [ν.IsHaarMeasure],
      ∀ f ∈ Late.archTests D, ∀ g ∈ Late.archTests D,
        Late.mixedCorrelation ν f g ∈ Late.archTests D

end Langlands.Endoscopy.Classification
