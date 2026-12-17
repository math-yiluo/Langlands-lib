import Langlands.Endoscopy.Weighted.StableParameter

/-! # The nonstandard map on rational regular Levi parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

universe u v w

/-- On every representative over the separable closure the map is induced by
the dual of the nonstandard pullback on characters. -/
def MapsRegularParameters {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) (h : ToralUnits ψ (SeparableClosure F))
    (j : RegularParameter π ρ.first M.first ≃ RegularParameter π ρ.second M.second) : Prop :=
  ∀ b X, toralOrbit M.first X = b.val →
    toralOrbit M.second (toralTransport ψ _ h X) = (j b).val

/-- The unique comparison commutes with passage to tame orbits and carries
integral parameters and their graded labels in both directions. -/
def PairedParameterStatement {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type w} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ) (M : LeviPair ρ)
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (π : UnramifiedQuotient F Γ) (h : ToralUnits ψ (SeparableClosure F))
    {k : Type v} [Field k] [Finite k] {C : FieldFrame k F} {E : TameFrame C}
    (P : TameGrading E) (π₀ : Gal(AlgebraicClosure k/k) →* Γ)
    (hT : ToralUnits ψ E.tameField) (hk : ToralUnits ψ (AlgebraicClosure k)) : Prop :=
  (∃! j, MapsRegularParameters M π h j) ∧
  ∀ j t f, MapsRegularParameters M π h j → MapsToralOrbits M hT t → MapsLabelOrbits M hk f →
    (∀ o, o.Stable (ρ.first.comp π₀) E ↔ (t o).Stable (ρ.second.comp π₀) E) ∧
    (∀ z, z.Stable (ρ.first.comp π₀) ↔ (f z).Stable (ρ.second.comp π₀)) ∧
    ∀ e₁ e₂, IdentifiesParameters E π π₀ ρ.first M.first e₁ →
      IdentifiesParameters E π π₀ ρ.second M.second e₂ →
      ∀ b, (e₂.symm (j b)).val = t (e₁.symm b).val ∧
        (b.Integral ↔ (j b).Integral) ∧
        ∀ z, HasOrbitLabel P.graded (e₁.symm b).val z ↔
          HasOrbitLabel P.graded (e₂.symm (j b)).val (f z)

end Langlands.Endoscopy.Weighted
