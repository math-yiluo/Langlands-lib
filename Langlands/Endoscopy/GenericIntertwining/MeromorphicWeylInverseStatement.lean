import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u v w

/-- Returning lifts with identity direct multiplier give mutually inverse operators,
for the continued values and on a common dense open set for the quotients. -/
def MeromorphicWeylInverseStatement : Prop :=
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
    IsCompact (K : Set G) → IsOpen (K : Set G) → Continuous D.split.projection →
    IsAdmissible (σ 0) →
    (∀ Q ∈ S, ∀ g : G, ∃ p ∈ Q.P, ∃ k ∈ K, g = p * k) →
    (∀ Q ∈ S, Q.HasFlatExtensions K σ) →
    SameLeviFamily.SourceAxisLaws K S σ I R →
    q.IsMeromorphicProduct K S T σ I I' R R' c₁ c₂ c →
    ∃ e : ∀ z, (t.act (σ z)).Equiv (σ z), (∀ z v, e z v = v) ∧
      let inverse := fun z (B : SameLeviFamily D.M (σ z))
          (B' : SameLeviFamily E.M (r.act (σ z))) =>
        let A := r.normalizedOperator (σ z) B (c₁ z)
        let L := (D.map (e z)).comp ((D.map (q.cast (σ z))).comp
          (s.normalizedOperator (r.act (σ z)) B' (c₂ z)))
        (∀ f, D.map (e z) (t.normalizedOperator (σ z) B (c z) f) = f) ∧
          Function.LeftInverse L A ∧ Function.RightInverse L A
      (∀ z : ι → ℂ, (∀ i, (z i).re = 0) →
        inverse z (SameLeviFamily.normalizedValue K S σ I R z)
          (SameLeviFamily.normalizedValue K T (fun x => r.act (σ x)) I' R' z)) ∧
      ∃ O : Set (ι → ℂ), IsOpen O ∧ Dense O ∧ ∀ z ∈ O,
        inverse z (fun Q Q' => (R z Q Q')⁻¹ • I z Q Q')
          (fun Q Q' => (R' z Q Q')⁻¹ • I' z Q Q')

end Langlands.Endoscopy.GenericIntertwining
