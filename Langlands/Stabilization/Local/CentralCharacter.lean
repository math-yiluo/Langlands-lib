import Langlands.Stabilization.Spectral.AdelicDiscreteModel

/-! # Detection of a central character by the discrete traces -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Local.CentralCharacter

open Spectral

universe v w

/-- A common scalar on the constituents of any single infinitesimal
character is detected by translation on that part of the trace. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} D K ram I)
    (N : AdelicSpectralNorms D) (d : I → ℂ), S.IsSemiFinite N d →
    ∀ z ∈ Subgroup.center (AdelicGroupPoints F G),
      (∀ f : D.Test, ∃ h : D.Test, ∀ a, h.val (a * z) = f.val a) ∧
      (∀ i, ∃ t : ℂ, (S.rep i).rho z = t • 1) ∧
      ∀ (ν : CanonicalInfinitesimalCharacter F G D.smooth) (r : ℂ),
        (∀ f h : D.Test, (∀ a, h.val (a * z) = f.val a) →
          S.traceAt d ν h = r * S.traceAt d ν f) ↔
        ∀ i, S.infinitesimal i = ν → d i ≠ 0 → (S.rep i).rho z = r • 1

end Langlands.Stabilization.Local.CentralCharacter
