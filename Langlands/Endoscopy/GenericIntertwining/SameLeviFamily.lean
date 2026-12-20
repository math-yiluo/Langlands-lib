import Langlands.Endoscopy.GenericIntertwining.SameLevi

/-! # Families of same-Levi operators and the normalized Weyl operators they define

A family `R_{Q'|Q}(π)` of intertwining maps between the inductions of `π` to all
parabolic decompositions with a fixed Levi factor, the two properties of such
families used in the proof of AGIKMS v3 Proposition 1.7.2 (multiplicativity, as
in Arthur's Proposition 2.3.1, and compatibility with conjugation by a Weyl
lift), and the operator `ℓ(x) ∘ R_{x⁻¹E|D}(π)` of a Weyl lift `x : Lift D E`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- A family of intertwining maps `R_{Q'|Q}(π) : I_Q(π) → I_{Q'}(π)`, one for each
ordered pair of parabolic decompositions `Q, Q'` with Levi factor `M`. -/
abbrev SameLeviFamily (M : Subgroup G) (π : Representation ℂ M V) :=
  ∀ Q Q' : LeviParabolic M, (Q.toParabolic.ind π).IntertwiningMap (Q'.toParabolic.ind π)

/-- Multiplicativity `R_{Q''|Q'} ∘ R_{Q'|Q} = R_{Q''|Q}` for all `Q, Q', Q''`
(Arthur, (2.3.9)). -/
def SameLeviFamily.Multiplicative {M : Subgroup G} {π : Representation ℂ M V}
    (R : SameLeviFamily M π) : Prop :=
  ∀ Q Q' Q'' : LeviParabolic M, (R Q' Q'').comp (R Q Q') = R Q Q''

/-- Compatibility with conjugation by a Weyl lift `x : Lift D E`: whenever `x̃`
conjugates `Q` onto `Q₁` and `Q'` onto `Q₁'`,
`L(x̃) ∘ R_{Q'|Q}(π) = R'_{Q₁'|Q₁}(xπ) ∘ L(x̃)`. -/
def SameLeviFamily.Conjugates {D E : Parabolic G} (x : Lift D E) {π : Representation ℂ D.M V}
    (R : SameLeviFamily D.M π) (R' : SameLeviFamily E.M (x.act π)) : Prop :=
  ∀ (Q Q' : LeviParabolic D.M) (Q₁ Q₁' : LeviParabolic E.M)
    (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁'),
    (h'.left π 1).comp (R Q Q') = (R' Q₁ Q₁').comp (h.left π 1)

/-- The operator `κ L(x̃) ∘ R_{x̃⁻¹Ex̃|D}(π) : I_D(π) → I_E(xπ)` of a Weyl lift
`x : Lift D E`, for a same-Levi family `R` and a scalar `κ`. -/
def Lift.normalizedOperator {D E : Parabolic G} (x : Lift D E) (π : Representation ℂ D.M V)
    (R : SameLeviFamily D.M π) (κ : ℂ) : (D.ind π).IntertwiningMap (E.ind (x.act π)) :=
  x.transports_pullback.normalized π κ (R D.toLevi x.pullback)

end Langlands.Endoscopy.GenericIntertwining
