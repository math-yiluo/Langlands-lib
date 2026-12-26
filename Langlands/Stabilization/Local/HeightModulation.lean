import Langlands.Stabilization.Spectral.AdelicDiscreteModel
import Mathlib.Analysis.Fourier.Inversion

/-! # Unitary height twists in the adelic test space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.HeightModulation

open Spectral

universe v w

/-- The same compact test and the same outside unit serve at every
frequency after multiplication by the height character. The weighted
trace at any frequency is realized at zero on the modulated test. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D) (K : AdelicLevels F G)
    (f : D.Test), ∃ g : P.A → D.Test, g 0 = f ∧
    (∀ p a, (g p).val a = (𝐞 (-⟪P.B.height a, p⟫) : ℂ) * f.val a) ∧
    (∀ p V, IsUnitOff K.L V f.val → IsUnitOff K.L V (g p).val) ∧
    (∀ p q, P.B.test (g p).val q = P.B.test f.val (p + q)) ∧
    (∀ V ν c p q, P.value K V ν c (g p) q = P.value K V ν c f (p + q)) ∧
    ∀ {ram : Finset (FinitePlace F)} {I : Type w} (S : AdelicSpectrum.{v,w} D K ram I)
      (N : AdelicSpectralNorms D) (d : I → ℂ), P.Realizes K S N d →
      ∀ V, ram ⊆ V → ∀ p,
        (∀ ν c, let j := P.label K V ν c
          let R := P.family.terms P.inputs j K.L V
          (∀ hf : Integrable f.val Measure.haar,
            Operators.Traceable j K.L V P.B R (piDisc j K.L V P.B R hf p)) ∧
          S.trace (S.part d V ν c) (g p) = P.value K V ν c f p) ∧
        (IsUnitOff K.L V f.val →
          (∀ ν, (Function.support (fun c => P.value K V ν c f p)).Finite ∧
            HasSum (fun c => P.value K V ν c f p) (S.traceAt d ν (g p))) ∧
          Summable (fun ν => ‖∑' c, P.value K V ν c f p‖) ∧
          HasSum (fun ν => ∑' c, P.value K V ν c f p) (S.trace d (g p)))

end Langlands.Stabilization.Local.HeightModulation
