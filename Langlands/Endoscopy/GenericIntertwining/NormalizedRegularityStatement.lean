import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # Regularity of normalized Weyl operators in the parameter

AGIKMS v3 §1.7, paragraph before Proposition 1.7.2: the normalized operator
`R_P(w, π_λ)` is regular wherever the same-Levi operator `R_{w⁻¹P'|P}(π_λ)` is
(Arthur, Proposition 2.3.1) and the scalar is analytic. Regularity of a family of
operators is tested on flat families of sections: every linear coefficient of
every value of the image is analytic in the parameter.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- Let `x : Lift D E`, let `π_s` (`s` in a complex normed space `Λ`) be
representations of `D.M` on one space `V`, `R_s` same-Levi families for `π_s` and
`κ` a scalar function analytic at `s₀`. Call a family of sections `f_s` of
`I_D(π_s)` flat if its restriction to the subgroup `K` does not depend on `s`.
Suppose that for every flat family, every `g` and every linear form `ℓ` on `V`,
`s ↦ ℓ((R_{x̃⁻¹Ex̃|D}(π_s) f_s)(g))` is analytic at `s₀`. Then for every flat family,
every `g` and every `ℓ`, `s ↦ ℓ((N_s f_s)(g))` is analytic at `s₀`, where
`N_s = x.normalizedOperator π_s R_s (κ s) = κ(s) L(x̃) ∘ R_{x̃⁻¹Ex̃|D}(π_s)`. -/
def NormalizedRegularityStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    (K : Subgroup G) {D E : Parabolic G} (x : Lift D E)
    (π : Λ → Representation ℂ D.M V) (R : ∀ s, SameLeviFamily D.M (π s)) (κ : Λ → ℂ)
    (s₀ : Λ),
    AnalyticAt ℂ κ s₀ →
    (∀ f : ∀ s, D.sections (π s),
      (∀ s s' k, k ∈ K → D.eval (π s) (f s) k = D.eval (π s') (f s') k) →
      ∀ (g : G) (ℓ : V →ₗ[ℂ] ℂ),
        AnalyticAt ℂ
          (fun s => ℓ (x.pullback.toParabolic.eval (π s) (R s D.toLevi x.pullback (f s)) g))
          s₀) →
    ∀ f : ∀ s, D.sections (π s),
      (∀ s s' k, k ∈ K → D.eval (π s) (f s) k = D.eval (π s') (f s') k) →
      ∀ (g : G) (ℓ : V →ₗ[ℂ] ℂ),
        AnalyticAt ℂ
          (fun s => ℓ (E.eval (x.act (π s)) (x.normalizedOperator (π s) (R s) (κ s) (f s)) g))
          s₀

end Langlands.Endoscopy.GenericIntertwining
