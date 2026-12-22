import Langlands.Stabilization.Spectral.ProperRemainder

/-! # Finiteness of the proper Levi indices -/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Langlands.GroupScheme Langlands.TraceFormula.TwistedDiscrete.ProperLevi
  Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

universe u w

/-- Both index types in the proper sum are finite. The second assertion uses the
rational Weyl count and allows an empty twisted normalizer. -/
def ProperFinitenessStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    {D : InductionData F G} {B : Datum D.hG A} {κ : Type w} (R : ProperFamily D B κ),
    Finite κ ∧ (LeviWeylCountStatement → ∀ l, Finite (RegularClass (R.levi l)))

end Langlands.Stabilization.Spectral
