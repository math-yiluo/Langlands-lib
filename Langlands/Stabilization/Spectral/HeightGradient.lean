import Langlands.TraceFormula.TwistedDiscrete.SplitHeightGradient
import Langlands.TraceFormula.TwistedDiscrete.NormOneFrame

/-! # Adapted frames for split height gradients -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

/-- One adapted frame and its projected flows realize the height gradient
for every split velocity with zero ambient logarithm. -/
def HeightGradientStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (𝓓 : ProperLevi.InductionData F G),
    ∃ (n : ℕ) (X : Fin n → smoothModel F 𝓓.d) (J : Finset (Fin n))
      (c : Fin n → ℝ → InfiniteAdelicGroupPoints F G),
      AdaptedFrame 𝓓.hsmooth (𝓓.K.comap (ofInfinite F G).toMonoidHom) X J ∧
      (∀ i, DirectionalFlow 𝓓.hsmooth (normOneTangent 𝓓.hsmooth 𝓓.hG (X i)) (c i)) ∧
      ∀ (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
        (hK : IsIwasawaCompact (fam.p Q) 𝓓.K) (v : RealCharacterDual F (fam.P Q)),
        realCharacterDualMap F (fam.P Q) G (fam.p Q) v = 0 →
        ∃ ℓ : RealCharacterDual F (fam.P Q) →ₗ[ℝ] ℝ,
          HasSplitHeightGradient (𝓓 := 𝓓) fam Q hK ℓ v c

end Langlands.Stabilization.Spectral
