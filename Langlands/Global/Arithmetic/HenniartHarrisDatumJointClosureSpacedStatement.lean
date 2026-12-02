import Langlands.Global.Arithmetic.JointClosureExactStabilizer
import Langlands.Global.Arithmetic.HenniartHarrisDatumExactStabilizerSpacedStatement

/-! # Spaced Harris datum with exact Weil stabilizer over a joint closure -/

noncomputable section

universe uF uE uE' uL

namespace Langlands.Global

open NumberField LocalFactor.CommonClosure GeneralPosition Harris
open AdelicFunctoriality

/-- The spaced datum character realization with a finite extension `T` of `F` and
an additional exact-stabilizer condition on the auxiliary component `χs`.
This strengthens Harris (1998), (4.12), by using the Galois closure of `F'·T`.
The ordinary spaced datum and the prescribed unit character at `P.v'` are
part of the conclusion. -/
def HarrisDatumCharacterRealizationJointClosureSpacedStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p) (F' T : Extension F)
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
        HasExactWeilStabilizerOver F F' T (weilCharacter F e F' χs) ∧
        ∀ u : F'.fieldˣ, (fieldData F F').discreteValuation (u : F'.field) = 1 →
          χ u = χ₀ u

end Langlands.Global
