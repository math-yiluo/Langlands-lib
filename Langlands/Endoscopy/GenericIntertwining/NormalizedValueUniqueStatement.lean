import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue

/-! # Uniqueness of the value of a normalized same-Levi family

When every section lies in a family flat for `K` and `G = Q.P K` for the parabolic
decompositions `Q` in `S`, a value at `s₀` of the normalized family `r_s⁻¹ J_s` is
unique on `S × S`, so it agrees there with `SameLeviFamily.normalizedValue`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- Let `K` be a subgroup with `G = Q.P K` for every `Q` in `S`, and let `π_s` be
representations of `M` on `V`, indexed by a complex normed space `Λ`, such that for `Q`
in `S` every section of `I_Q(π_s)` lies in a family of sections flat for `K`. If `R` is
a value at `s₀` of the normalized family `r_s⁻¹ J_s` on `S`
(`SameLeviFamily.IsNormalizedValue`), then
`SameLeviFamily.normalizedValue K S π J r s₀` agrees with `R` on `S × S`. -/
def NormalizedValueUniqueStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {M : Subgroup G} (K : Subgroup G) (S : Set (LeviParabolic M))
    (π : Λ → Representation ℂ M V) (J : ∀ s, SameLeviFamily M (π s))
    (r : Λ → LeviParabolic M → LeviParabolic M → ℂ) (s₀ : Λ) (R : SameLeviFamily M (π s₀)),
    (∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) →
    (∀ Q ∈ S, Q.HasFlatExtensions K π) →
    SameLeviFamily.IsNormalizedValue K S π J r s₀ R →
    ∀ Q ∈ S, ∀ Q' ∈ S, SameLeviFamily.normalizedValue K S π J r s₀ Q Q' = R Q Q'

end Langlands.Endoscopy.GenericIntertwining
