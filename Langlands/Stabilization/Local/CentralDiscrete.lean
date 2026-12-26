import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Langlands.TraceFormula.TwistedDiscrete.NormalizedSlice
import Mathlib.Analysis.Fourier.Inversion

/-! # Translation of the normalized discrete contribution in X.7.2 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Local.CentralDiscrete

open Spectral

universe v w

/-- Translating by a lifted height before applying the normalized test shifts
the height coefficient. At frequency zero it preserves the realized discrete
traces up to the scalar multiplying the translated test. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D) (K : AdelicLevels F G)
    (X : P.A) (r : ℂ) (f h : D.Test),
    (∀ a, h.val a = r * f.val (a * P.B.lift X)) →
    P.B.θ (P.B.lift X) = P.B.lift X ∧
    (∀ v, P.B.action (P.B.lift X) v = v) ∧
    (∀ (V : Finset (FinitePlace F)) (ν : CanonicalInfinitesimalCharacter F G D.smooth)
        (c : K.Character V),
      (∀ l v, (P.family.terms P.inputs (P.label K V ν c) K.L V).ρP l (P.B.lift X) v = v) ∧
      (∀ p, P.value K V ν c h p =
        r * (𝐞 ⟪X, p⟫ : ℂ) * P.value K V ν c f p) ∧
      ∀ Y, P.atHeight K V ν c h Y = r * P.atHeight K V ν c f (Y + X)) ∧
    ∀ {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} D K ram I)
      (N : AdelicSpectralNorms D) (d : I → ℂ), P.Realizes K S N d →
      (∀ V, ram ⊆ V → ∀ ν c,
        S.trace (S.part d V ν c) h = r * S.trace (S.part d V ν c) f) ∧
      (∀ ν, S.traceAt d ν h = r * S.traceAt d ν f) ∧
      S.trace d h = r * S.trace d f

end Langlands.Stabilization.Local.CentralDiscrete
