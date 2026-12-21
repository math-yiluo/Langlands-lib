import Langlands.Stabilization.Ordinary.Spectral.NormOneDetection
import Langlands.Stabilization.Ordinary.Spectral.TranslatedSquare

/-! # Translated squares on ordinary norm-one Hecke tests -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary
open Langlands.QuotientIntegration

namespace Langlands.Stabilization.Ordinary.Spectral

universe v w

/-- The restriction of the ordinary adelic Hecke space to the norm-one group
is closed under translated squares computed on that group. -/
def NormOneSquareStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (d : ℕ), SmoothOfRelativeDimension d G.X.hom →
    ∀ (D : TestCompacts F G) (m : Measure (normOneSubgroup F G)) [m.IsHaarMeasure],
      ∀ f ∈ D.normOne, ∀ g, translatedSquare m f g ∈ D.normOne

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {d : ℕ}

local notation "H" => normOneSubgroup F G

/-- Conditional independence on a family of lifts of central-character tests.
It suffices to have traceability on those lifts and coverage of the projections
of the norm-one Hecke tests. -/
theorem normOne_independentOn_of_lifts (hd : SmoothOfRelativeDimension d G.X.hom)
    (hdetect : NormOneDetectionStatement.{v}) (hclosed : NormOneSquareStatement)
    (D : TestCompacts F G) (m : Measure H) [m.IsHaarMeasure]
    (s : Set (UnitaryClass.{0,v} H)) {Z : Subgroup H} (hZ : Z ≤ Subgroup.center H)
    {χ : Z →* Circle} (hχ : ∀ i : s, i.val.HasCharacter χ)
    (mZ : Measure Z) [Measure.IsMulRightInvariant mZ]
    [MeasurableSpace (LeftQuotient Z)] {ν : Measure (LeftQuotient Z)}
    (hν : IsCompatible Z m mZ ν) {T : Type w} (lift : T → C_c(H, ℂ)) (V : Set T)
    (hV : ∀ f ∈ D.normOne, ∃ t ∈ V,
      CentralLift.project mZ χ f = CentralLift.project mZ χ (lift t))
    (htrace : ∀ i : s, ∀ t ∈ V, i.val.Traceable m (lift t)) :
    IndependentOn (fun (i : s) t => i.val.character m (lift t)) V := by
  have ht (i : s) (f : C_c(H, ℂ)) (hf : f ∈ D.normOne) : i.val.Traceable m f := by
    obtain ⟨t, ht, he⟩ := hV f hf
    exact (i.val.character_eq_of_project_eq m f hZ (hχ i) mZ hν he).2.mpr (htrace i t ht)
  have hs : HasTranslatedSquares m s D.normOne :=
    hasTranslatedSquares_of_closed (fun i => hdetect F G d hd D m i.val)
      (hclosed F G d hd D m) ht
  exact hs.independentOn_of_lifts hZ hχ mZ hν lift V hV

end Langlands.Stabilization.Ordinary.Spectral
