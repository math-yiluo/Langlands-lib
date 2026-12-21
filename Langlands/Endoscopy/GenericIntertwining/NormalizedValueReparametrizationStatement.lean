import Langlands.Endoscopy.GenericIntertwining.SameLeviContinuation

/-! # Affine changes of parameters for normalized values

Let `φ t = s₁ + A t` be an affine bijection between complex normed spaces of
parameters, with `A` a continuous linear equivalence. A same-Levi family `R` is the
value at `φ t₀` of the normalized family `r_s⁻¹ J_s` for `π_s` exactly when it is
the value at `t₀` of the normalized family `r_{φ t}⁻¹ J_{φ t}` for `π_{φ t}`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w w'

/-- Let `φ t = s₁ + A t` with `A : Λ' ≃L[ℂ] Λ`. For every subgroup `K`, set `S` of
parabolic decompositions with Levi `M`, family `π_s`, same-Levi families `J_s`,
scalars `r_s` and point `t₀`, a same-Levi family `R` for `π_{φ t₀}` satisfies
`SameLeviFamily.IsNormalizedValue K S π J r (φ t₀) R` if and only if it satisfies
`SameLeviFamily.IsNormalizedValue K S (π ∘ φ) (J ∘ φ) (r ∘ φ) t₀ R`. -/
def NormalizedValueReparametrizationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {Λ' : Type w'} [NormedAddCommGroup Λ'] [NormedSpace ℂ Λ']
    {M : Subgroup G} (K : Subgroup G) (S : Set (LeviParabolic M))
    (π : Λ → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s))
    (r : Λ → LeviParabolic M → LeviParabolic M → ℂ)
    (A : Λ' ≃L[ℂ] Λ) (s₁ : Λ) (t₀ : Λ') (R : SameLeviFamily M (π (s₁ + A t₀))),
    SameLeviFamily.IsNormalizedValue K S π J r (s₁ + A t₀) R ↔
      SameLeviFamily.IsNormalizedValue K S (fun t => π (s₁ + A t))
        (fun t => J (s₁ + A t)) (fun t => r (s₁ + A t)) t₀ R

end Langlands.Endoscopy.GenericIntertwining
