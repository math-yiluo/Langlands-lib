import Langlands.Endoscopy.GenericIntertwining.Jacquet

/-! # Flat sections of a line of normalized induced representations -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- The compact picture for an exponential twist and its Weyl translate.
Admissibility is required only of the original inducing representation at zero. -/
def FlatInductionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G) (w : Lift D D)
    (π : ℂ → Representation ℂ D.M V) (a : D.M → ℝ),
    IsClosed (D.P : Set G) → Continuous D.split.projection →
    IsCompact (K : Set G) → IsOpen (K : Set G) →
    (∀ g : G, ∃ (p : D.P) (k : K), g = p.val * k.val) →
    (∀ (s : ℂ) (m : D.M), π s m = Complex.exp (s * a m) • π 0 m) →
    Continuous a → (∀ m m' : D.M, a (m * m') = a m + a m') →
    IsAdmissible (π 0) →
    IsAdmissible (D.ind (π 0)) ∧ IsAdmissible (D.ind (w.act (π 0))) ∧
    (∀ (z : ℂ) (f₁ : D.sections (π z)), ∃ f, Flat D K π f ∧ f z = f₁) ∧
    ∀ (z : ℂ) (g₁ : D.sections (w.act (π z))),
      ∃ g, Flat D K (fun s => w.act (π s)) g ∧ g z = g₁

end Langlands.Endoscopy.GenericIntertwining
