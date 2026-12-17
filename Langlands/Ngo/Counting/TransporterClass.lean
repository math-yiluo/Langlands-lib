import Langlands.Ngo.Counting.UnramifiedComparison
import Langlands.Endoscopy.StableOrbit.Orbital

/-! # The class of an orbital transporter in the loop quotient -/

namespace Langlands.Ngo.Counting

open MulAction GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u v w r l m n t

/-- The rational orbit invariant and the class of the loop twist agree when
the inclusions of inertia invariants intertwine actions and stabilizers. -/
def TransporterClassStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) (F : Γ)
    (B : Type v) [Group B] [MulDistribMulAction Γ B]
    (X : Type w) [MulAction Γ X] [MulAction B X] [SMulDistribClass Γ B X]
    (x : fixedPoints Γ X) (h : ∀ b : B, IsLocallyConstant (fun γ : Γ => γ • b))
    (A : Type r) [CommGroup A] [MulDistribMulAction Γ A]
    (ι : isotropy B x ≃* A) (hι : ∀ (γ : Γ) a, ι (γ • a) = γ • ι a),
    TrivialOnInertia I A →
    ∀ (G : Type l) [Group G] (σ : G ≃* G) (J : fixedGroup I B →* G),
      (∀ u : fixedGroup I B, ∃ v : fixedGroup I B, v.val = F • u.val ∧ J v = σ (J u)) →
      ∀ (Y : Type m) [MulAction G Y] (f : fixedPoints Γ X → Y),
        let y := f x
        (∀ (u : fixedGroup I B) (p : fixedPoints Γ X), u.val • x.val = p.val → J u • y = f p) →
        ∀ (T : Type n) [CommGroup T] (j : fixedGroup I A →* T)
          (P : Type t) [CommGroup P] (s : P ≃* P) (ψ : T →* P) (φ : stabilizer G y →* P),
          (∀ c : stabilizer G y, ∃ d : stabilizer G y, d.val = σ c.val ∧ φ d = s (φ c)) →
          (∀ (a : fixedGroup I A) (u : fixedGroup I B) (d : isotropy B x),
            u.val = d.val → a.val = ι d → ∃ c : stabilizer G y, c.val = J u ∧ φ c = ψ (j a)) →
          ∀ e : LocallyConstantH1 Γ A ≃* CommGroup.torsion (TwistCoinvariants s),
            IsFrobeniusComparison I F j s ψ e →
            ∀ (b : Transporter B x) (g : G), g • y = f ⟨b.val • x.val, b.property⟩ →
              ∀ c : stabilizer G y, g⁻¹ * σ g = c.val →
                (e (mapContinuousH1 ι.toMonoidHom hι (invariant B x h b))).val =
                  twistClass s (φ c)

end Langlands.Ngo.Counting
