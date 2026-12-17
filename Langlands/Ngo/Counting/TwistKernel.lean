import Langlands.Ngo.Counting.UnramifiedComparison
import Langlands.Endoscopy.StableOrbit.Orbital

/-! # From a loop coboundary to the kernel on Galois cohomology -/

namespace Langlands.Ngo.Counting

open Function GroupTheory MulAction Endoscopy.TwistedConjugacy Endoscopy.StableOrbit
  Endoscopy.LocalDuality

universe u v w r l n t

/-- A torsion twist class lifted to a coboundary in the completed ambient group
is represented by a transporter cocycle in the Galois kernel. -/
def TwistKernelStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (I : Subgroup Γ) (F : Γ),
    IsFrobeniusLift I F →
    ∀ (B : Type v) [Group B] [MulDistribMulAction Γ B]
      (X : Type w) [MulAction Γ X] [MulAction B X] [SMulDistribClass Γ B X]
      (x : fixedPoints Γ X) (h : ∀ b : B, IsLocallyConstant (fun γ : Γ => γ • b))
      (A : Type r) [CommGroup A] [MulDistribMulAction Γ A]
      (ι : isotropy B x ≃* A) (hι : ∀ (γ : Γ) a, ι (γ • a) = γ • ι a)
      (G : Type l) [Group G] (σ : G ≃* G) (J : fixedGroup I B →* G),
      (∀ u : fixedGroup I B, ∃ v : fixedGroup I B, v.val = F • u.val ∧ J v = σ (J u)) →
      (∀ g, ∀ n : ℕ, 0 < n → IsPeriodicPt σ n g → ∃ u, J u = g) →
      ∀ (T : Type n) [CommGroup T] (ρ : T ≃* T) (i : T →* G) (j : fixedGroup I A →* T),
        Injective i → (∀ a, i (ρ a) = σ (i a)) →
        (∀ (u : fixedGroup I B) (z : T), J u = i z →
          ∃ (d : isotropy B x) (a : fixedGroup I A), d.val = u.val ∧ a.val = ι d ∧ j a = z) →
        ∀ (P : Type t) [CommGroup P] (s : P ≃* P) (φ : T →* P),
          Surjective φ → (∀ a, φ (ρ a) = s (φ a)) →
          (∀ p, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p) →
          (∀ n : ℕ, 0 < n → ∀ k ∈ φ.ker, ∃ d ∈ φ.ker, k * ρ^[n] d = d) →
          ∀ e : LocallyConstantH1 Γ A ≃* CommGroup.torsion (TwistCoinvariants s),
            IsFrobeniusComparison I F j s φ e →
            ∀ (g : G) (z : T), g⁻¹ * σ g = i z → IsOfFinOrder (twistClass s (φ z)) →
              ∃ (u : fixedGroup I B) (hu : u.val • x.val ∈ fixedPoints Γ X),
                (∃ d ∈ φ.ker, J u = g * i d) ∧
                let c := invariant B x h ⟨u.val, hu⟩
                includeH1 B x c.val = neutral Γ B ∧
                (e (mapContinuousH1 ι.toMonoidHom hι c)).val = twistClass s (φ z)

end Langlands.Ngo.Counting
