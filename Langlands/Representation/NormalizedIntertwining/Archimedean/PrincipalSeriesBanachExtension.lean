import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic
import Langlands.Representation.Archimedean.SmoothCasselmanWallachStatement
import Langlands.Representation.Archimedean.SmoothDerivativeTopology

/-!
# Banach extensions of principal-series intertwiners

For `F = ℝ` or `ℂ` (any `RCLike F`), a size `n` and characters `χ_i` of `Fˣ`, this module defines
the property `PrincipalSeriesBanachExtension F n χ`: every map from the `K`-finite functions of
`principalSeries F n χ` into the genuine smooth vectors of a jointly continuous representation of
`GL_n(F)` on a complex Banach space that intertwines right translation by `K` and right
derivatives extends to a `GL_n(F)`-equivariant linear map on all smooth principal-series
functions, bounded by finitely many supremum norms on `K` of right-derivative words. This is
the conclusion of the Casselman–Wallach theorem for the minimal principal series. See the paired
Markdown.
-/

noncomputable section

open scoped Matrix.Norms.Operator

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean

universe uE

variable (F : Type) [RCLike F]

/-- Every `(𝔤, K)`-intertwiner `f` from the `K`-finite functions of `principalSeries F n χ` into
the genuine smooth vectors of a jointly continuous representation `R` of `GL_n(F)` on a complex
Banach space `E` has a linear extension `T` to all smooth functions of `principalSeries F n χ`
with values in `E`, such that `T` intertwines right translation with `R` and
`‖T h‖ ≤ C * B` whenever `B` bounds `|R(X_1) ⋯ R(X_l) h|` on `K` for each word `[X_1, …, X_l]`
of a finite set `S` of words of real matrix directions. -/
def PrincipalSeriesBanachExtension (n : ℕ) (χ : ℕ → Fˣ → ℂ) : Prop :=
  ∀ (E : Type uE) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (R : Langlands.GeneralLinear n F →* (E →L[ℂ] E)), IsContinuousRepresentation R →
    ∀ f : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n) →ₗ[ℂ]
        DerivativeSmoothVectors (matrixModel F n) R,
      IsSmoothGKIntertwiner F n R (principalSeriesRep F n χ) (principalSeriesLie F n χ) f →
      ∃ (T : principalSeries F n χ →ₗ[ℂ] E) (S : Finset (List (Matrix (Fin n) (Fin n) F)))
        (C : ℝ),
        (∀ w : kFiniteFunctions (principalSeries F n χ) (unitaryCompact F n),
          T ⟨w, w.2.1⟩ = DerivativeSmoothVectors.derivativeCLM (matrixModel F n) R [] (f w)) ∧
        (∀ (g : Langlands.GeneralLinear n F) (h h' : principalSeries F n χ),
          (h' : Langlands.GeneralLinear n F → ℂ) =
              Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) g h →
            T h' = R g (T h)) ∧
        ∀ (h : principalSeries F n χ) (B : ℝ),
          (∀ Xs ∈ S, ∀ k ∈ unitaryCompact F n,
            ‖iteratedRightDerivative F Xs (h : Langlands.GeneralLinear n F → ℂ) k‖ ≤ B) →
            ‖T h‖ ≤ C * B

end Langlands.NormalizedIntertwining.Archimedean
