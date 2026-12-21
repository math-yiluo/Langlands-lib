import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue

/-! # Conjugation of the values of normalized same-Levi families

Let `x : Lift D E` be a Weyl lift whose representative lies in `K`. If the meromorphic
families `J_s` for `π_s` and `J'_s` for `x π_s` correspond under left translation by `x̃`,
and so do the scalars `r_s` and `r'_s`, then the values at `s₀` of the normalized families
`r_s⁻¹ J_s` and `r'_s⁻¹ J'_s`, as defined by `SameLeviFamily.normalizedValue`, are
compatible with conjugation by `x`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- Let `x : Lift D E` be a Weyl lift with `x̃ ∈ K`, let `S` and `S'` be sets of parabolic
decompositions with Levi `D.M` and `E.M` that `x` carries onto each other (membership is
preserved by `x.Transports`, and every element of `S` and of `S'` has a transported
partner), with `G = Q.P K` and `Q.HasFlatExtensions K π` for `Q` in `S`. Let `J_s` be
same-Levi families for `π_s` and `J'_s` for `x π_s`, with
`L(x̃) ∘ (J_s)_{Q'|Q} = (J'_s)_{Q₁'|Q₁} ∘ L(x̃)` and `r_s(Q, Q') = r'_s(Q₁, Q₁')` for all
`s` and all `Q, Q'` in `S` transported to `Q₁, Q₁'`. Then the normalized values
`SameLeviFamily.normalizedValue K S π J r s₀` and
`SameLeviFamily.normalizedValue K S' (x π) J' r' s₀` satisfy
`SameLeviFamily.Conjugates x`. -/
def NormalizedValueConjugationStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {Λ : Type w} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {D E : Parabolic G} (x : Lift D E) (K : Subgroup G)
    (S : Set (LeviParabolic D.M)) (S' : Set (LeviParabolic E.M))
    (π : Λ → Representation ℂ D.M V)
    (J : ∀ s, SameLeviFamily D.M (π s)) (J' : ∀ s, SameLeviFamily E.M (x.act (π s)))
    (r : Λ → LeviParabolic D.M → LeviParabolic D.M → ℂ)
    (r' : Λ → LeviParabolic E.M → LeviParabolic E.M → ℂ) (s₀ : Λ),
    x.rep ∈ K →
    (∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) →
    (∀ Q ∈ S, Q.HasFlatExtensions K π) →
    (∀ (Q : LeviParabolic D.M) (Q₁ : LeviParabolic E.M), x.Transports Q Q₁ →
      (Q ∈ S ↔ Q₁ ∈ S')) →
    (∀ Q ∈ S, ∃ Q₁ : LeviParabolic E.M, x.Transports Q Q₁) →
    (∀ Q₁ ∈ S', ∃ Q : LeviParabolic D.M, x.Transports Q Q₁) →
    (∀ (s : Λ), ∀ Q ∈ S, ∀ Q' ∈ S, ∀ (Q₁ Q₁' : LeviParabolic E.M)
      (h : x.Transports Q Q₁) (h' : x.Transports Q' Q₁'),
      (h'.left (π s) 1).comp (J s Q Q') = (J' s Q₁ Q₁').comp (h.left (π s) 1)) →
    (∀ (s : Λ), ∀ Q ∈ S, ∀ Q' ∈ S, ∀ (Q₁ Q₁' : LeviParabolic E.M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' → r s Q Q' = r' s Q₁ Q₁') →
    SameLeviFamily.Conjugates x (SameLeviFamily.normalizedValue K S π J r s₀)
      (SameLeviFamily.normalizedValue K S' (fun s => x.act (π s)) J' r' s₀)

end Langlands.Endoscopy.GenericIntertwining
