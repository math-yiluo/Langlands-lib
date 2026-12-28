import Langlands.Endoscopy.GenericIntertwining.SameLeviNormalizedValue
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist

/-! # Regular values of normalized Weyl operators on unramified twists

This is the passage from the compact picture of a normalized same-Levi value
(Arthur, Proposition 2.3.1) to the evaluations of a normalized Weyl operator
in AGIKMS v3, §1.7, immediately before Proposition 1.7.2.
-/

noncomputable section

open Filter Topology

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- At a parameter admitting a normalized same-Levi value, each evaluation on a flat
section, tested by a linear form, has an analytic germ. It agrees with the quotient
on a dense open subset of a neighbourhood and with the chosen normalized values at
all nearby parameters where these exist. -/
def NormalizedWeylGermStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ι : Type w} [Fintype ι]
    {D E : Parabolic G} (x : Lift D E) (K : Subgroup G) (S : Set (LeviParabolic D.M))
    (π : Representation ℂ D.M V) (H : D.M →* Multiplicative (ι → ℤ)) (q : ℝ)
    (J : ∀ s, SameLeviFamily D.M (unramifiedTwist π H q s))
    (r : (ι → ℂ) → LeviParabolic D.M → LeviParabolic D.M → ℂ)
    (κ : (ι → ℂ) → ℂ) (s₀ : ι → ℂ),
    D.toLevi ∈ S → x.pullback ∈ S →
    (∀ g : G, ∃ p ∈ x.pullback.P, ∃ k ∈ K, g = p * k) →
    AnalyticAt ℂ κ s₀ →
    let σ := unramifiedTwist π H q
    let regular := fun s => ∃ R, SameLeviFamily.IsNormalizedValue K S σ J r s R
    regular s₀ →
    ∀ (f : ∀ s, D.sections (σ s)), D.toLevi.Flat K σ f →
    ∀ (g : G) (ℓ : V →ₗ[ℂ] ℂ),
    let test := fun (s : ι → ℂ) (R : SameLeviFamily D.M (σ s)) =>
      ℓ (E.eval (x.act (σ s)) (x.normalizedOperator (σ s) R (κ s) (f s)) g)
    ∃ F : (ι → ℂ) → ℂ, AnalyticAt ℂ F s₀ ∧
      (∃ O : Set (ι → ℂ), IsOpen O ∧ closure O ∈ 𝓝 s₀ ∧
        ∀ s ∈ O, F s = test s (fun Q Q' => (r s Q Q')⁻¹ • J s Q Q')) ∧
      ∀ᶠ s in 𝓝 s₀, regular s → F s = test s (SameLeviFamily.normalizedValue K S σ J r s)

end Langlands.Endoscopy.GenericIntertwining
