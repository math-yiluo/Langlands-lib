import Langlands.Stabilization.Descent.NonstandardRescaling
import Langlands.Stabilization.Descent.NonstandardHomothety
import Langlands.Stabilization.Descent.NonstandardCentralizerScale

/-! # Transfer of Lie tests under rescaling of the toral map -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Langlands.Stabilization.Geometric Local Endoscopy.Weighted Endoscopy.Nonstandard
open scoped Local GroupScheme.Lie.FieldLie

variable {F : Type} [Field F] [NumberField F] {v : Place F}

/-- The common centralizer and quotient dimensions on regular toral classes. -/
def RegularDimensions (B : LocalPin v) (k d : ℕ) : Prop :=
  ∀ X : ToralPoint B.datum (AlgebraicClosure (AtPlace F v)), ToralRegular X →
    ∀ Y ∈ stableToralClass B.pin X,
      Module.finrank (AtPlace F v) (centralizerLie B Y) = k ∧ orbitDimension B Y = d

/-- Local multiplier for a measured row. The change in Lie centralizer
measure is a pushforward and therefore uses the inverse power. -/
def rowFactor (v : Place F) (a : AtPlace F v) (k d : ℕ) : ℂ :=
  dilationFactor (v := v) a d ((scaleNorm v a ^ k)⁻¹)

/-- Local form of the change of test functions in VI.5.7. -/
def NonstandardScaledMatchingStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (A B : LocalPin v)
    (T T' : Triple A B) (q : ℚ), q ≠ 0 → Scaled T T' q →
    ∀ (dg : AmbientHaar A) (dh : AmbientHaar B) (k d : ℕ), RegularDimensions B k d →
      ∃ e : tests B ≃ₗ[ℂ] tests B,
        (∀ g Y, (e g).val Y = g.val ((q : AtPlace F v)⁻¹ • Y)) ∧
        ∀ f g, Matches T dg dh f g ↔
          Matches T' dg dh (rowFactor v (q : AtPlace F v) k d • f) (e g)

end Langlands.Stabilization.Descent.Nonstandard
