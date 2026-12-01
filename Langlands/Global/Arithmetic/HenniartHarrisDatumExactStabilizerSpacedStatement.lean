import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerStatement
import Langlands.Global.Arithmetic.HarrisProposition48SpacedData

/-!
# Henniart's datum characters with exact Weil stabilizer and weights at distance at least two

Henniart (2000), Section 3.6, Lemme 3, read in the hypotheses of Harris (1998),
Proposition 4.8, with the auxiliary character subject to Harris's condition (4.12): the
published `HarrisDatumCharacterRealizationExactStabilizerStatement` with the further
conclusion `Harris.IsRelativelySpaced E ξ`, which puts the weights of the inducing
character `ξ` above each archimedean place of `E` at distance at least two.

That conclusion is not in the sources. Henniart (2001) uses Proposition 4.8 with the
theorem of Clozel and Kottwitz in the form with multiplicity (§5.5), with a real
quadratic field adjoined to the base (§5.1). There the representations need only a regular
infinitesimal character (Remark in §5.5) and the inducing character only distinct
weights (§5.7(ii)). The gap of at least two is the Library's choice of infinity type: it
gives the induced classes the regular highest weight that the Library's form of the
multiplicity theorem asks for. Everything else is unchanged. The new statement implies
the published one. The statement is not proved here.
-/

noncomputable section

universe uF uE uE' uL

namespace Langlands.Global

open NumberField LocalFactor.CommonClosure GeneralPosition Harris
open AdelicFunctoriality

/-- Henniart 2000, Lemma 3 of Section 3.6, in the hypotheses of Harris 1998,
Proposition 4.8, with the auxiliary character subject to condition (4.12), and with
weights at distance at least two. That last requirement is the Library's choice of
infinity type for regular highest weight, not a condition of these sources (see the
module docstring). On every paired-place configuration, for every normalized
reciprocity family `e` and every continuous character `χ₀` of `F'ˣ`, there are characters
`χ, χs` of `F'ˣ` and a Hecke character `ξ` of `E'` satisfying
`IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ`, with weights at distance at least
two above every archimedean place of `E` (`Harris.IsRelativelySpaced E ξ`), and with `χ`
equal to `χ₀` on the units of the valuation ring of `F'`.

This is `HarrisDatumCharacterRealizationExactStabilizerStatement` with the conjunct
`Harris.IsRelativelySpaced E ξ` added after the datum; nothing else is changed. -/
def HarrisDatumCharacterRealizationExactStabilizerSpacedStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (F' : Extension F)
    (E : Type uE) (E' : Type uE') (L : Type uL)
    [Field E] [Field E'] [Field L] [NumberField E] [NumberField E'] [NumberField L]
    [IsCMField E] [IsCMField E'] [IsCMField L]
    [Algebra E E'] [Algebra E L] [Algebra E' L]
    (K₀ : IntermediateField ℚ E) (P Ps : PlaceDatum F F' E E' L)
    (φ : FiniteCompletion E' P.v' ≃+* F'.field)
    (φs : FiniteCompletion E' Ps.v' ≃+* F'.field)
    (θ : (L ≃ₐ[E] L) ≃*
      ((galoisClosure F F').field ≃ₐ[F.Carrier] (galoisClosure F F').field)),
    IsPairedPlaceConfiguration K₀ P Ps φ φs θ →
    ∀ (e : ReciprocityFamily F), NormalizedReciprocity F e →
    ∀ χ₀ : FieldCharacter F F',
      ∃ (χ χs : FieldCharacter F F') (ξ : HeckeCharacter E'),
        Harris.IsProposition48ExactStabilizerDatum e χ χs K₀ P Ps ξ ∧
        Harris.IsRelativelySpaced E ξ ∧
        ∀ u : F'.fieldˣ, (fieldData F F').discreteValuation (u : F'.field) = 1 →
          χ u = χ₀ u

/-- The realization with weights at distance at least two implies the published
exact-stabilizer realization, by forgetting the conjunct `Harris.IsRelativelySpaced E ξ`. -/
theorem harrisDatumCharacterRealizationExactStabilizerStatement_of_spaced
    (h : HarrisDatumCharacterRealizationExactStabilizerSpacedStatement.{uF, uE, uE', uL}) :
    HarrisDatumCharacterRealizationExactStabilizerStatement.{uF, uE, uE', uL} := by
  intro p _ F F' E E' L _ _ _ _ _ _ _ _ _ _ _ _ K₀ P Ps φ φs θ hconf e he χ₀
  obtain ⟨χ, χs, ξ, hD, -, hχ⟩ := h F F' E E' L K₀ P Ps φ φs θ hconf e he χ₀
  exact ⟨χ, χs, ξ, hD, hχ⟩

end Langlands.Global
