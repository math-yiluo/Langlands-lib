import Langlands.Endoscopy.Cover.Torus

/-! # Products of parameters on a common torus cover -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Cover

universe u v w

section
variable {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
  {W : Type v} [Group W] [TopologicalSpace W]
  {ρ : Representation ℤ Γ M} {q : W →ₜ* Γ}
  {S : Type w} [CommGroup S] [TopologicalSpace S]
  {L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)} {hL : IsOrdinaryTorusLLC ρ q L}

/-- Graph of evaluation on the pseudo-universal cover. The first coordinate
of the parameter is kept even when restriction of two-cocycles along `q`
is not known to be injective. -/
def HasWeilValue (p : UniversalTorusCover ρ q L hL) (t : TwoCocycle ρ)
    (c : W → DualPoints M) (v : ℂˣ) : Prop :=
  ∃ (b : BoundedPairs ρ q) (z : ordinaryCocycles ρ q),
    negativeDifferential ρ q b = t ∧
    (∀ w, c w = AnalyticDual.character ρ ((BoundedPairs.rep ρ q b).val.2 w * z.val w)) ∧
    v = Circle.toUnits (p.val.2 b) * L z p.val.1

end

/-- Evaluation of the cochains in (4.5.1), using the model of (2.2.1).
There is a unique value for each parameter, with products, quotients,
ordinary twists and restriction to the kernel computed on representatives. -/
def WeilEvaluationStatement : Prop :=
  ∀ {Γ M : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M]
    {W : Type v} [Group W] [TopologicalSpace W]
    (ρ : Representation ℤ Γ M) (q : W →ₜ* Γ)
    {S : Type w} [CommGroup S] [TopologicalSpace S]
    (L : ordinaryCocycles ρ q →* (S →ₜ* ℂˣ)) (hL : IsOrdinaryTorusLLC ρ q L)
    (hd : BoundedCochainLifting ρ q),
    let U := universalTorusExtension ρ q L hL hd
    (∀ (t : TwoCocycle ρ) (c : ParameterCochain t q),
      let a := fun w => AnalyticDual.character ρ (c.val w)
      ∃ f : UniversalTorusCover ρ q L hL →ₜ* ℂˣ,
        (∀ p v, HasWeilValue p t a v ↔ v = f p) ∧
        ∀ κ, f (U.inl κ) = Circle.toUnits (κ t)) ∧
    ∀ p : UniversalTorusCover ρ q L hL,
    (∀ z : ordinaryCocycles ρ q, HasWeilValue p 1
      (fun w => AnalyticDual.character ρ (z.val w)) (L z (U.rightHom p))) ∧
    (∀ t a v v', HasWeilValue p t a v → HasWeilValue p t a v' → v = v') ∧
    ∀ t t' a a' v v', HasWeilValue p t a v → HasWeilValue p t' a' v' →
      HasWeilValue p (t * t') (a * a') (v * v') ∧ HasWeilValue p (t / t') (a / a') (v / v')

end Langlands.Endoscopy.Cover
