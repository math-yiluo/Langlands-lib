import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # The inverse specialization of normalized Weyl operators from the instances used

For Weyl lifts `a : Lift D E` and `b : Lift E D` whose product is a lift of the
identity with representative `1` (`b̃ ã z = 1`, `z` central in `D.M`), the
normalized operators satisfy `R_{P'}(w⁻¹, wπ_λ) ∘ R_P(w, π_λ) = 1`, from the
§A.6 relation and `R_P(1, π_λ) = 1`, assuming only the relations of the same-Levi
families that these two steps apply.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `a : Lift D E`, `b : Lift E D` and `w : Lift D D` with `w̃ = b̃ ã z`, `z`
central in `D.M` (`p : LiftProduct a b w`) and `w.rep = 1`. Let `R` be a same-Levi
family for `π` with `R_{w̃⁻¹Dw̃|ã⁻¹Eã} ∘ R_{ã⁻¹Eã|D} = R_{w̃⁻¹Dw̃|D}` and
`R_{D|D} = 1`, `R'` a family for `aπ` with
`L(ã) ∘ R_{w̃⁻¹Dw̃|ã⁻¹Eã}(π) = R'_{b̃⁻¹Db̃|E}(aπ) ∘ L(ã)`, and `κ₁, κ₂` scalars
with `L(w̃) = cast ∘ κ₂ L(b̃) ∘ κ₁ L(ã)` on `I_{w̃⁻¹Dw̃}(π)`. Then
`(b.normalizedOperator (aπ) R' κ₂ (a.normalizedOperator π R κ₁ f))(g) = f(g)`
for every section `f` of `I_D(π)` and every `g`. -/
def NormalizedInverseOnStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E : Parabolic G} {a : Lift D E} {b : Lift E D} {w : Lift D D}
    (p : LiftProduct a b w) (π : Representation ℂ D.M V)
    (R : SameLeviFamily D.M π) (R' : SameLeviFamily E.M (a.act π)) (κ₁ κ₂ : ℂ),
    w.rep = 1 →
    (R a.pullback w.pullback).comp (R D.toLevi a.pullback) = R D.toLevi w.pullback →
    (∀ f : D.sections π, R D.toLevi D.toLevi f = f) →
    (p.transports_pullback.left π 1).comp (R a.pullback w.pullback) =
      (R' E.toLevi b.pullback).comp (a.transports_pullback.left π 1) →
    p.LeftCocycle p.transports_pullback b.transports_pullback w.transports_pullback π κ₁ κ₂ 1 →
    ∀ (f : D.sections π) (g : G),
      D.eval (b.act (a.act π))
          (b.normalizedOperator (a.act π) R' κ₂ (a.normalizedOperator π R κ₁ f)) g =
        D.eval π f g

end Langlands.Endoscopy.GenericIntertwining
