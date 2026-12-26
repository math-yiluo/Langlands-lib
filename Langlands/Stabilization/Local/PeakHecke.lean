import Langlands.Stabilization.Spectral.AdelicDiscreteDecomposition
import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.Stabilization.Spectral.AdelicPairTrace

/-! # Outside Hecke insertions after the infinitesimal comparison in X.7.2 -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete Langlands.Shimura.LevelHecke
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Local.PeakHecke

universe v w v' w' u

/-- Left insertion in the group coordinate of the twisted test, with the outside
level of volume one. Only the finitely supported coset coefficients are used. -/
def insertAway {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} (K : AdelicLevels F G)
    (V : Finset (FinitePlace F)) (f : D.Test)
    (b : LevelHeckeAlgebra ℂ (K.away V).subgroup) (x : AdelicGroupPoints F G) : ℂ :=
  b.val.sum fun q r => r * f.val ((Quotient.out q).val⁻¹ * x)

/-- Outside Hecke separation for an ordinary discrete model and transferred
discrete traces, after fixing the infinitesimal character. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G}
    {ram : Finset (FinitePlace F)} {I : Type w}
    {S : AdelicSpectrum.{v,w} D K ram I} (B : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (P : AdelicDiscreteModel D) (N : AdelicSpectralNorms D) (d : I → ℂ),
    P.Realizes K S N d → B.Inputs N → ∀ V, ram ⊆ V → ∀ f : D.Test, IsUnitOff K.L V f.val →
    (∀ b, ∃ h : D.Test, h.val = insertAway K V f b ∧
      ∀ i c, (S.rep i).HasSphericalLabel K V c →
        (S.rep i).integrated h = c b • (S.rep i).integrated f) ∧
    (∃ g : B.Matches V, B.MatchesTest V f g) ∧
    ∀ (g : B.Matches V), B.MatchesTest V f g →
    ∀ ν : CanonicalInfinitesimalCharacter F G D.smooth,
      (Function.support fun c => P.value K V ν c f 0).Finite ∧
      (Function.support fun c => B.pairTrace g ν c).Finite ∧
      ((∀ b (h : D.Test), h.val = insertAway K V f b →
          S.traceAt d ν h = S.traceAt B.coefficients ν h) ↔
        ∀ c, P.value K V ν c f 0 = B.pairTrace g ν c)

end Langlands.Stabilization.Local.PeakHecke
