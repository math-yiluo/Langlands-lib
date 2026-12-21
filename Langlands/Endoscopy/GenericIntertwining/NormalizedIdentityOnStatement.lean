import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # The identity specialization of normalized Weyl operators, from `R_{D|D} = 1`

For a Weyl lift with representative `1`, a same-Levi family whose operator
`R_{D|D}` is the identity and scalar `1`, the normalized operator `ℓ(1) ∘ R_{D|D}`
does not change values: AGIKMS v3 `R_P(1, π_λ) = 1`. Only the decomposition `D`
itself enters.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `x : Lift D D` have representative `x.rep = 1`, and let `R` be a same-Levi
family for `π` with `R_{D|D} f = f` for every section `f` of `I_D(π)`. Then
`(x.normalizedOperator π R 1 f)(g) = f(g)` for every section `f` of `I_D(π)` and
every `g`. -/
def NormalizedIdentityOnStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} (x : Lift D D) (π : Representation ℂ D.M V) (R : SameLeviFamily D.M π),
    x.rep = 1 →
    (∀ f : D.sections π, R D.toLevi D.toLevi f = f) →
    ∀ (f : D.sections π) (g : G),
      D.eval (x.act π) (x.normalizedOperator π R 1 f) g = D.eval π f g

end Langlands.Endoscopy.GenericIntertwining
