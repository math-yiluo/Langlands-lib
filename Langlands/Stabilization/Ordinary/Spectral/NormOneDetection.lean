import Langlands.TraceFormula.Ordinary.NormOneTest
import Langlands.TraceFormula.Ordinary.UnitaryClass

/-! # Detection by ordinary norm-one Hecke tests -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Ordinary.Spectral

universe v

/-- Every irreducible unitary class of the norm-one group acts nontrivially
on some restriction of an ordinary adelic Hecke test. -/
def NormOneDetectionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (d : ℕ), SmoothOfRelativeDimension d G.X.hom →
    ∀ (D : TestCompacts F G) (m : Measure (normOneSubgroup F G)) [m.IsHaarMeasure]
      (π : UnitaryClass.{0,v} (normOneSubgroup F G)),
      ∃ f ∈ D.normOne, π.model.integrated m f ≠ 0

end Langlands.Stabilization.Ordinary.Spectral
