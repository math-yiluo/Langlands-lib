import Langlands.GroupScheme.Rational.NumberFieldInnerTypeE6CubicSplitting
import Langlands.GroupScheme.Rational.NumberFieldInnerTypeE6CyclotomicReductionFromSplitting
import Langlands.GroupScheme.Rational.TypeE6MaximalTorusCocycleOrder

/-! # Inner E6 isotropy over totally complex number fields -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Vanishing for quasi-split forms follows from trialitarian isotropy,
cyclotomic torus splitting and the outer type A Hasse kernel. -/
theorem numberFieldTotallyComplexQuasiSplitTypeE6Vanishing_of_arithmetic
    (hTri : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u})
    (hCyclo : NumberFieldTorusCocycleCyclotomicSplittingStatement.{u})
    (hOuter : NumberFieldOuterTypeAHasseStatement.{u}) :
    NumberFieldTotallyComplexQuasiSplitTypeE6VanishingStatement.{u} :=
  numberFieldQuasiSplitTypeE6OuterReduction
    (numberFieldInnerTypeE6CyclotomicReductionFromSplitting typeE6MaximalTorusCocycleOrder hCyclo
      (numberFieldTotallyComplexInnerTypeE6PrimeCoverVanishing_of_cubicSplitIsotropy
        (numberFieldTotallyComplexTypeE6CubicSplitIsotropy_of_trialitarian hTri))) hOuter

/-- A simply connected absolutely almost-simple E6 group of inner type
over a totally complex number field has positive split rank. -/
def NumberFieldTotallyComplexInnerTypeE6IsotropyStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F], IsTotallyComplex F →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G) (e : d.Vertex ≃ Fin 6),
      IsSimplyConnected G → IsAbsolutelyAlmostSimple G →
      (∀ a b, d.cartan a b = CartanMatrix.E 6 (e a) (e b)) →
      (∀ (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) a, d.star σ a = a) →
      ¬ IsAnisotropic G

theorem numberFieldTotallyComplexInnerTypeE6Isotropy_of_cubicSplitting
    (hSplit : NumberFieldInnerTypeE6CubicSplittingStatement.{u})
    (hIso : NumberFieldTotallyComplexTypeE6CubicSplitIsotropyStatement.{u}) :
    NumberFieldTotallyComplexInnerTypeE6IsotropyStatement.{u} := by
  intro F _ _ hF G _ _ d e hsc habs hE hinner
  obtain ⟨K, hfin, hgal, hdeg, hsplit⟩ := hSplit F hF G d e hsc habs hE hinner
  let : FiniteDimensional F K := hfin
  let : IsGalois F K := hgal
  exact hIso F K hF hdeg G d e hsc hE hsplit

/-- The arithmetic inputs for quasi-split vanishing and cubic splitting
isotropy imply isotropy of the inner forms. -/
def NumberFieldTotallyComplexInnerTypeE6IsotropyReductionStatement : Prop :=
  NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u} →
    NumberFieldTorusCocycleCyclotomicSplittingStatement.{u} →
    NumberFieldOuterTypeAHasseStatement.{u} → NumberFieldTotallyComplexInnerTypeE6IsotropyStatement.{u}

theorem numberFieldTotallyComplexInnerTypeE6IsotropyReduction :
    NumberFieldTotallyComplexInnerTypeE6IsotropyReductionStatement.{u} := by
  intro hTri hCyclo hOuter
  exact numberFieldTotallyComplexInnerTypeE6Isotropy_of_cubicSplitting
    (numberFieldInnerTypeE6CubicSplitting_of_quasiSplitVanishing
      (numberFieldTotallyComplexQuasiSplitTypeE6Vanishing_of_arithmetic hTri hCyclo hOuter))
    (numberFieldTotallyComplexTypeE6CubicSplitIsotropy_of_trialitarian hTri)

end Langlands.GroupScheme
