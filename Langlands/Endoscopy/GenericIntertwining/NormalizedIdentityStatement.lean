import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # The identity specialization of normalized Weyl operators

For a Weyl lift with representative `1`, a same-Levi family with `R_{Q|Q} = 1`
and scalar `1`, the normalized operator `ℓ(1) ∘ R_{D|D}` does not change values:
AGIKMS v3 `R_P(1, π_λ) = 1`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `x : Lift D D` have representative `x.rep = 1`, and let `R` be a same-Levi
family for `π` with `R_{Q|Q} f = f` for every `Q` and every section `f`. Then
`(x.normalizedOperator π R 1 f)(g) = f(g)` for every section `f` of `I_D(π)` and
every `g`. -/
def NormalizedIdentityStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} (x : Lift D D) (π : Representation ℂ D.M V) (R : SameLeviFamily D.M π),
    x.rep = 1 →
    (∀ (Q : LeviParabolic D.M) (f : Q.toParabolic.sections π), R Q Q f = f) →
    ∀ (f : D.sections π) (g : G),
      D.eval (x.act π) (x.normalizedOperator π R 1 f) g = D.eval π f g

end Langlands.Endoscopy.GenericIntertwining
