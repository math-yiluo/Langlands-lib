import Langlands.Stabilization.Spectral.AdelicUnitSum

/-! # A uniform outside level for fixed compact types -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete

universe v

/-- Fixed compact types impose a common bound on the ramification of all
representations detected on their tests. -/
def AdelicTypeLevelStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (D : AdelicTwist F G) (K : AdelicLevels F G)
    (T : TestTypes (K.full D)), ∀ᶠ V : Finset (FinitePlace F) in atTop,
      (∀ f : D.Test, T.Contains (K.full D).subtype f.val →
        ∀ k ∈ CanonicalSelectedTrace.outside (G := G) K.L V, ∀ x, f.val (k * x) = f.val x) ∧
      ∀ π : AdelicOmegaRep.{0,v} D, π.TraceOnTypes (K.full D).subtype T →
        π.UnramifiedOff K V

end Langlands.Stabilization.Spectral
