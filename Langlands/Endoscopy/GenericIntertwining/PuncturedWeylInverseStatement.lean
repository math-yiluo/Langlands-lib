import Langlands.Endoscopy.GenericIntertwining.MeromorphicWeylInverseStatement

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General Filter _root_.Topology

universe u v w

/-- The two quotient operators of a returning pair have analytic flat expansions
with common denominators. They are mutually inverse off the zeros of those
denominators, hence in every punctured germ on any entire curve that meets
this locus. -/
def PuncturedWeylInverseStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {ι : Type w} [Fintype ι]
    {D E : Parabolic G} {r : Lift D E} {s : Lift E D} {t : Lift D D}
    (q : LiftProduct r s t) (K : Subgroup G)
    (S : Set (LeviParabolic D.M)) (T : Set (LeviParabolic E.M))
    (σ : (ι → ℂ) → Representation ℂ D.M V)
    (I : ∀ z, SameLeviFamily D.M (σ z)) (I' : ∀ z, SameLeviFamily E.M (r.act (σ z)))
    (R : (ι → ℂ) → LeviParabolic D.M → LeviParabolic D.M → ℂ)
    (R' : (ι → ℂ) → LeviParabolic E.M → LeviParabolic E.M → ℂ)
    (c₁ c₂ c : (ι → ℂ) → ℂ),
    t.rep = 1 → (∀ z, c z = 1) → D.toLevi ∈ S → r.pullback ∈ S →
    E.toLevi ∈ T → s.pullback ∈ T → r.rep ∈ K → s.rep ∈ K →
    IsCompact (K : Set G) → IsOpen (K : Set G) → Continuous D.split.projection →
    IsAdmissible (σ 0) →
    (∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) →
    (∀ Q ∈ S, Q.HasFlatExtensions K σ) →
    SameLeviFamily.SourceAxisLaws K S σ I R →
    q.IsMeromorphicProduct K S T σ I I' R R' c₁ c₂ c →
    let τ := fun z => r.act (σ z)
    SameLeviFamily.MeromorphicOn K S σ I → SameLeviFamily.MeromorphicOn K T τ I' →
    AnalyticOnNhd ℂ c₁ Set.univ → AnalyticOnNhd ℂ c₂ Set.univ →
    (∃ d b : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ z, d z ≠ 0) ∧
      AnalyticOnNhd ℂ b Set.univ ∧ ∀ z, d z ≠ 0 → d z * (R z D.toLevi r.pullback)⁻¹ = b z) →
    (∃ d b : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ z, d z ≠ 0) ∧
      AnalyticOnNhd ℂ b Set.univ ∧ ∀ z, d z ≠ 0 → d z * (R' z E.toLevi s.pullback)⁻¹ = b z) →
    ∃ e : ∀ z, (t.act (σ z)).Equiv (σ z), (∀ z v, e z v = v) ∧
      let A := fun z => r.normalizedOperator (σ z) (fun Q Q' => (R z Q Q')⁻¹ • I z Q Q') (c₁ z)
      let L := fun z => (D.map (e z)).comp ((D.map (q.cast (σ z))).comp
        (s.normalizedOperator (τ z) (fun Q Q' => (R' z Q Q')⁻¹ • I' z Q Q') (c₂ z)))
      let inverse := fun z => (∀ f, L z (A z f) = f) ∧ ∀ g, A z (L z g) = g
      ∃ d d' : (ι → ℂ) → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ AnalyticOnNhd ℂ d' Set.univ ∧
        (∃ z, d z * d' z ≠ 0) ∧
        (∀ f : ∀ z, D.sections (σ z), D.toLevi.Flat K σ f →
          ∃ (n : ℕ) (a : Fin n → (ι → ℂ) → ℂ) (h : Fin n → ∀ z, E.sections (τ z)),
            (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧ (∀ i, E.toLevi.Flat K τ (h i)) ∧
            ∀ z, d z ≠ 0 → d z • A z (f z) = ∑ i, a i z • h i z) ∧
        (∀ g : ∀ z, E.sections (τ z), E.toLevi.Flat K τ g →
          ∃ (n : ℕ) (a : Fin n → (ι → ℂ) → ℂ) (h : Fin n → ∀ z, D.sections (σ z)),
            (∀ i, AnalyticOnNhd ℂ (a i) Set.univ) ∧ (∀ i, D.toLevi.Flat K σ (h i)) ∧
            ∀ z, d' z ≠ 0 → d' z • L z (g z) = ∑ i, a i z • h i z) ∧
        (∀ z, d z * d' z ≠ 0 → inverse z) ∧
        ∀ γ : ℂ → (ι → ℂ), AnalyticOnNhd ℂ γ Set.univ → (∃ x, d (γ x) * d' (γ x) ≠ 0) →
          ∀ x₀ : ℂ, ∀ᶠ x in 𝓝[≠] x₀, d (γ x) * d' (γ x) ≠ 0 ∧ inverse (γ x)

end Langlands.Endoscopy.GenericIntertwining
