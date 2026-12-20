import Langlands.Endoscopy.CoTempered.MixedGamma

/-! # The opposite-type branch of AGIKMS Lemma 7.6.2

If `ψ_GL` is not of the same type as `ψ₀`, the element `s_u` has trivial component
on both sides, so `⟨s_u, π⟩_ψ = ⟨s_u, π'⟩_ψ' = 1`. The mixed cross ratio of gamma
factors then tends to `1`, and (⋆) for the smaller mixed data implies (⋆) for the
original data.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Langlands.Endoscopy.LocalFactor

universe u g r i o w

/-- The opposite-type branch of Lemma 7.6.2 and the final induction step of case (c)
in that branch. The reflection `s_u` has no component on either side, and when
`ρ_GL ≅ ρ₁` the GL length and the bottom length `d` have different parities. Then
both character values are `1`, the mixed cross ratio extends to `1` at zero, and with
equal Arthur length and residual value (⋆) for the smaller data implies (⋆) for the
original data. -/
def MixedOppositeStatement : Prop :=
  MixedGammaStatement.{u,g,r,i,o,w} → InitialZetaStatement → RawZetaStatement →
    JacquetZetaStatement.{w} →
    ∀ {W : Type w} [DecidableEq W] (X : StarCaseData.{u,g,r,i,o,w} W)
      (C : StarChain X.φ₀ X.p₀) (D' : StarData.{u,g,r,i,o}),
    C.CaseC → ∀ H : MixedGamma.Expansion X C D',
      X.D.su = none → D'.su = none → (X.block = C.ρ → X.D.b % 2 ≠ C.d % 2) →
      D'.b = X.D.b → D'.residualValue = X.D.residualValue →
      X.D.ambientValue = 1 ∧ D'.ambientValue = 1 ∧
      ExtendsAtZero (MixedCross.ratio X.D.factors.lift X.D.factors.ψE X.D.factors.μ H.A
          (swapRep X.D.factors.gl)) 1 ∧
      (D'.Equation → X.D.Equation)

end Langlands.Endoscopy.CoTempered
