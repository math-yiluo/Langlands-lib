import Langlands.Endoscopy.GenericIntertwining.LeftNormalized

/-! # Reduction of the multiplicativity of normalized operators

AGIKMS, Proposition 1.7.2, as proved in §A.6: with `R_P(w, π) = ℓ(w, π) ∘ R_{w⁻¹P'|P}(π)`,
multiplicativity of the same-Levi operators, their conjugation by `L(w̃₁)` and the
cocycle relation of the `ℓ` operators give `R_P(w₂w₁, π) = R_{P'}(w₂, w₁π) ∘ R_P(w₁, π)`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- Let `a : P₁ → P₂`, `b : P₂ → P₃`, `w : P₁ → P₃` be lifts with `w̃ = b̃ ã z`, `z`
central in `M₁`. Let `Q₂ = w₁⁻¹P₂`, `Q₃ = (w₂w₁)⁻¹P₃` (Levi `M₁`) and `Q₃' = w₂⁻¹P₃`
(Levi `M₂`) be transported as recorded by `h₁, h₁', h₂, h`. For operators
`A₁ = R_{Q₂|P₁}(π)`, `B = R_{Q₃|Q₂}(π)`, `A = R_{Q₃|P₁}(π)` and `A₂ = R_{Q₃'|P₂}(w₁π)` with
`B ∘ A₁ = A`, `L(ã) ∘ B = A₂ ∘ L(ã)` and the `ℓ`-cocycle relation for the scalars
`κ₁, κ₂, κ`, the normalized operators satisfy
`ℓ(w) ∘ A = ℓ(b) ∘ A₂ ∘ ℓ(a) ∘ A₁`, the targets identified by `p.cast`. -/
def MultiplicativeReductionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
    (p : LiftProduct a b w) {Q₂ Q₃ : LeviParabolic D.M} {Q₃' : LeviParabolic E.M}
    (h₁ : a.Transports Q₂ E.toLevi) (h₁' : a.Transports Q₃ Q₃')
    (h₂ : b.Transports Q₃' F.toLevi) (h : w.Transports Q₃ F.toLevi)
    (π : Representation ℂ D.M V) (κ₁ κ₂ κ : ℂ)
    (A₁ : (D.ind π).IntertwiningMap (Q₂.toParabolic.ind π))
    (B : (Q₂.toParabolic.ind π).IntertwiningMap (Q₃.toParabolic.ind π))
    (A : (D.ind π).IntertwiningMap (Q₃.toParabolic.ind π))
    (A₂ : (E.ind (a.act π)).IntertwiningMap (Q₃'.toParabolic.ind (a.act π))),
    B.comp A₁ = A →
    (h₁'.left π 1).comp B = A₂.comp (h₁.left π 1) →
    p.LeftCocycle h₁' h₂ h π κ₁ κ₂ κ →
    h.normalized π κ A =
      (F.map (p.cast π)).comp ((h₂.normalized (a.act π) κ₂ A₂).comp (h₁.normalized π κ₁ A₁))

end Langlands.Endoscopy.GenericIntertwining
