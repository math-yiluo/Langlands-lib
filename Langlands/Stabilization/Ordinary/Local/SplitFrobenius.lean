import Langlands.Galois.FrobeniusDensity
import Langlands.Galois.QuadraticPatchingStatement

/-! # Geometric Frobenius above completely split places -/

open Langlands.Global Langlands.GaloisRepresentation
open Langlands.Global.AdelicFunctoriality.FiniteExtension
open scoped NumberField

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

/-- The chosen geometric Frobenius lifts of `E` outside `S`, above the
places of `F` outside `V` that split completely in `E`. -/
def splitFrobeniusSet (F : Type u) (E : Type v) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E]
    (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E)) :
    Set (Field.absoluteGaloisGroup E) :=
  {g | ∃ w : FinitePlace E, w ∉ S ∧ w.under (𝓞 F) ∉ V ∧
    SplitsCompletelyAt (N := E) (w.under (𝓞 F)) ∧ globalGeometricFrobenius w = g}

/-- The conjugates of the indicated Frobenius elements are dense. In any
discrete quotient their images meet each conjugacy class. -/
def SplitFrobeniusStatement : Prop :=
  ∀ (F : Type u) (E : Type v) [Field F] [NumberField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    (V : Finset (FinitePlace F)) (S : Finset (FinitePlace E)),
    let R := splitFrobeniusSet F E V S
    Dense {g | ∃ r ∈ R, ∃ t : Field.absoluteGaloisGroup E, t * r * t⁻¹ = g} ∧
    ∀ (Γ : Type w) [Group Γ] [TopologicalSpace Γ] [DiscreteTopology Γ]
      (π : Field.absoluteGaloisGroup E →* Γ), Continuous π → Function.Surjective π →
        ∀ g : Γ, ∃ h : Γ, h * g * h⁻¹ ∈ π '' R

end Langlands.Stabilization.Ordinary.Local
