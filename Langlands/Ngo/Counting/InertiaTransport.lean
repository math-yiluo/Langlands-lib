import Langlands.Ngo.Counting.UnramifiedComparison

/-! # Transport of rational centralizers via inertia-fixed points -/

namespace Langlands.Ngo.Counting

open MulAction Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w r l m

/-- Detect the rational endpoints of the geometric orbit on the inertia-fixed
subgroup. Conjugation on the rational centralizer then agrees for every
pair of transporters to corresponding endpoints. -/
def InertiaTransportStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ)
    (B : Type v) [Group B] [MulDistribMulAction Γ B]
    (X : Type w) [MulAction Γ X] [MulAction B X] [SMulDistribClass Γ B X]
    (x : fixedPoints Γ X), (∀ b : B, IsLocallyConstant (fun γ : Γ => γ • b)) →
    ∀ (A : Type r) [CommGroup A] [MulDistribMulAction Γ A]
      (ι : isotropy B x ≃* A), (∀ (γ : Γ) a, ι (γ • a) = γ • ι a) →
      TrivialOnInertia I A →
      ∀ (G : Type l) [Group G] (Q : Subgroup G) (J : fixedGroup I B →* G)
        (E : fixedGroup Γ B ≃* Q),
        (∀ (d : fixedGroup Γ B) (u : fixedGroup I B), u.val = d.val → J u = (E d).val) →
        ∀ (Y : Type m) [MulAction G Y] (f : fixedPoints Γ X → Y),
          let y := f x
          (∀ (u : fixedGroup I B) (p : fixedPoints Γ X), u.val • x.val = p.val ↔ J u • y = f p) →
          (∀ a d : stabilizer G y, Commute a d) →
          (∀ p : fixedPoints Γ X, p.val ∈ orbit B x.val ↔ ∃ u : fixedGroup I B, J u • y = f p) ∧
          ∃ κ : stabilizer Q y →* isotropy B x,
            (∀ a, (κ a).val = (E.symm a.val).val) ∧
            ∀ (b : Transporter B x) (g : G), g • y = f ⟨b.val • x.val, b.property⟩ →
              ∀ (a : stabilizer Q y) (d : fixedGroup Γ B),
                d.val = b.val * (κ a).val * b.val⁻¹ → (E d).val = g * a.val.val * g⁻¹

end Langlands.Ngo.Counting
