import Langlands.TraceFormula.TwistedDiscrete.InducedBoundaryMap

/-! # Restriction of induced representations to the norm-one Levi and compact -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- Restriction is defined on the entire discrete induced space for an arbitrary
Levi. It preserves the inner product up to one positive scalar. -/
def BoundaryRestrictionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {D : InductionData F G} (X : InducingParabolic D M),
    let dm := (Measure.haar : Measure (normOneSubgroup F M)).restrict
      (LeftCosetSpace.fundamentalDomain (rationalNormOneSubgroup F M)
        (isDiscrete_rationalNormOneSubgroup F M))
    let dk := compactHaarProbability F G D.K X.hK.isCompact
    (∃! T : X.Space →L[ℂ] Lp ℂ 2 (dm.prod dk), X.IsBoundaryRestriction T) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ T : X.Space →L[ℂ] Lp ℂ 2 (dm.prod dk), X.IsBoundaryRestriction T →
      ∀ x y : X.Space, ⟪x, y⟫_ℂ = (C : ℂ) * ⟪T x, T y⟫_ℂ

end Langlands.Stabilization.Spectral
