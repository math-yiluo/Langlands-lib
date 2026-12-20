import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # Multiplicativity of normalized Weyl operators from the instances used

AGIKMS v3 Proposition 1.7.2 at one parameter, in terms of same-Levi families,
assuming only the multiplicativity and conjugation relations that the §A.6
computation applies: for the triple of decompositions `D`, `ã⁻¹Eã`, `w̃⁻¹Fw̃`
with Levi factor `D.M`, and for conjugation of the pair `ã⁻¹Eã`, `w̃⁻¹Fw̃` by `ã`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `a : Lift D E`, `b : Lift E F`, `w : Lift D F` with `w̃ = b̃ ã z`, `z`
central in `D.M` (`p : LiftProduct a b w`), `R` a same-Levi family for `π` on
`D.M` and `R'` one for `aπ` on `E.M`, and `κ₁, κ₂, κ` scalars. Assume
`R_{w̃⁻¹Fw̃|ã⁻¹Eã} ∘ R_{ã⁻¹Eã|D} = R_{w̃⁻¹Fw̃|D}`, assume
`L(ã) ∘ R_{w̃⁻¹Fw̃|ã⁻¹Eã}(π) = R'_{b̃⁻¹Fb̃|E}(aπ) ∘ L(ã)`, and assume
`κ L(w̃) = cast ∘ κ₂ L(b̃) ∘ κ₁ L(ã)` on `I_{w̃⁻¹Fw̃}(π)`. Then the normalized
Weyl operators satisfy `N(w) = cast ∘ N(b) ∘ N(a)`. -/
def NormalizedProductOnStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
    (p : LiftProduct a b w) (π : Representation ℂ D.M V)
    (R : SameLeviFamily D.M π) (R' : SameLeviFamily E.M (a.act π)) (κ₁ κ₂ κ : ℂ),
    (R a.pullback w.pullback).comp (R D.toLevi a.pullback) = R D.toLevi w.pullback →
    (p.transports_pullback.left π 1).comp (R a.pullback w.pullback) =
      (R' E.toLevi b.pullback).comp (a.transports_pullback.left π 1) →
    p.LeftCocycle p.transports_pullback b.transports_pullback w.transports_pullback π κ₁ κ₂ κ →
    w.normalizedOperator π R κ =
      (F.map (p.cast π)).comp
        ((b.normalizedOperator (a.act π) R' κ₂).comp (a.normalizedOperator π R κ₁))

end Langlands.Endoscopy.GenericIntertwining
