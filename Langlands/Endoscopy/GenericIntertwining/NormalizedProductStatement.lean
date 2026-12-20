import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # Multiplicativity of normalized Weyl operators at a fixed parameter

AGIKMS v3 Proposition 1.7.2 at one parameter, in terms of same-Levi families:
from multiplicativity of the family for `π`, its compatibility with conjugation
by the first lift, and the Lemma A.6.1 relation for the left translations,
`ℓ(w₂w₁) ∘ R = ℓ(w₂) ∘ R' ∘ ℓ(w₁) ∘ R` (§A.6).
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `a : Lift D E`, `b : Lift E F`, `w : Lift D F` with `w̃ = b̃ ã z`, `z`
central in `D.M` (`p : LiftProduct a b w`), `R` a same-Levi family for `π` on
`D.M` and `R'` one for `aπ` on `E.M`, and `κ₁, κ₂, κ` scalars. If `R` is
multiplicative, `R` and `R'` are compatible with conjugation by `ã`, and
`κ L(w̃) = cast ∘ κ₂ L(b̃) ∘ κ₁ L(ã)` on `I_{w̃⁻¹Fw̃}(π)`, then the normalized Weyl
operators satisfy `N(w) = cast ∘ N(b) ∘ N(a)`. -/
def NormalizedProductStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
    (p : LiftProduct a b w) (π : Representation ℂ D.M V)
    (R : SameLeviFamily D.M π) (R' : SameLeviFamily E.M (a.act π)) (κ₁ κ₂ κ : ℂ),
    R.Multiplicative → SameLeviFamily.Conjugates a R R' →
    p.LeftCocycle p.transports_pullback b.transports_pullback w.transports_pullback π κ₁ κ₂ κ →
    w.normalizedOperator π R κ =
      (F.map (p.cast π)).comp
        ((b.normalizedOperator (a.act π) R' κ₂).comp (a.normalizedOperator π R κ₁))

end Langlands.Endoscopy.GenericIntertwining
