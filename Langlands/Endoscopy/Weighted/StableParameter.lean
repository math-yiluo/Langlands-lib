import Langlands.Endoscopy.Weighted.TameRepresentative
import Langlands.Endoscopy.Weighted.StableOrbit
import Langlands.Endoscopy.Weighted.TameQuotient

/-! # Stable tame orbits and rational regular parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard LocalGalois.Separable

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {k : Type v} [Field k] [Finite k] {C : FieldFrame k F}
  {D : BasedDatum} {Γ : Type w} [Group Γ] [Finite Γ]

/-- Regular tame orbits fixed by all realized operators. -/
abbrev TameRegularParameter (E : TameFrame C) (r : Gal(AlgebraicClosure k/k) →* D.datum.Aut)
    (S : Set D.I) :=
  {o : ToralOrbit D S E.tameField // o.Regular ∧ o.Stable r E}

/-- The underlying map of Levi orbits is induced by the field inclusion. -/
def IdentifiesParameters (E : TameFrame C) (π : UnramifiedQuotient F Γ)
    (π₀ : Gal(AlgebraicClosure k/k) →* Γ) (ρ : Γ →* D.datum.Aut) (S : Set D.I)
    (e : TameRegularParameter E (ρ.comp π₀) S ≃ RegularParameter π ρ S) : Prop :=
  ∀ a, (e a).val = E.geometricOrbit a.val

/-- Fixedness agrees on the tame locus. Under the field criterion and the Weyl
order conditions this gives a bijection onto all rational regular parameters. -/
def StableParameterStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {k : Type v} [Field k] [Finite k] {C : FieldFrame k F}
    (E : TameFrame C) {Γ : Type w} [Group Γ] [Finite Γ] (π : UnramifiedQuotient F Γ)
    (π₀ : Gal(AlgebraicClosure k/k) →* Γ) {D : BasedDatum}
    (ρ : Γ →* D.datum.Aut) (S : Set D.I) : Prop :=
  E.MatchesQuotient π.proj π₀ → Normal F E.tameField →
  (∀ σ : Gal(E.tameField/F), ∃ τ : TameOperator k, τ.Realizes E σ) →
  (∀ o : ToralOrbit D S E.tameField, o.Stable (ρ.comp π₀) E ↔
    ∀ g : Gal(SeparableClosure F/F),
      (E.geometricOrbit o).IsFixedBy (ρ (π.proj g)).weightEquiv (galoisValues g)) ∧
  (IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F) →
    ¬ringChar k ∣ Nat.card D.datum.weylGroup →
    (∀ z : SeparableClosure F, ¬ringChar k ∣ Nat.card (MulAction.orbit (separableInertia F) z) →
      z ∈ E.tameField) →
    (∃! e, IdentifiesParameters E π π₀ ρ S e) ∧
    ∀ e, IdentifiesParameters E π π₀ ρ S e → ∀ (P : TameGrading E) a,
      (e a).Integral ↔ a.val.InPiece P.graded 0)

end Langlands.Endoscopy.Weighted
