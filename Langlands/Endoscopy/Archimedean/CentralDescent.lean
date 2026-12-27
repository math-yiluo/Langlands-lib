import Langlands.Endoscopy.Archimedean.PaleyWienerCentral
import Langlands.Endoscopy.Archimedean.WeylTruncation
import Langlands.Endoscopy.GeometricTransfer.ArchLocalization

/-! # Passage to Weyl invariants and descent through the central extension -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.PW
open GeometricTransfer

namespace Levi

variable {L : Type*} {I J : L → Type*} {P : ∀ a, Data (I a)} {Q : ∀ a, Data (J a)} {c : ℕ}

/-- Values at the embedded indices and the zero extra central parameter. -/
def centralPoint (S : ∀ a, CentralSplit (P a) (Q a) c) : Point P → Point Q
  | ⟨a, i, x⟩ => ⟨a, (S a).index i, ((S a).coord i).symm (x, 0)⟩

/-- Equivariance on scalar evaluations at the embedded parameters. -/
def CentralCompatible (S : ∀ a, CentralSplit (P a) (Q a) c) {W : Type*} [Group W]
    (ρ : W →* (Families P ≃L[ℂ] Families P)) (σ : W →* (Families Q ≃L[ℂ] Families Q)) : Prop :=
  ∀ (f : Families P) (g : Families Q), values P f = values Q g ∘ centralPoint S →
    ∀ w, values P (ρ w f) = values Q (σ w g) ∘ centralPoint S

end Levi

open Levi

universe t o x t' o' x'

/-- The Weyl-invariant section and the quotient argument of MW IV.1.6, pp. 439–440.
The scalar transform on raw tests is not assumed to take values in a Paley–Wiener space. -/
def CentralDescentStatement : Prop :=
  ∀ {L : Type*} {I J : L → Type*} {P : ∀ a, Data (I a)} {Q : ∀ a, Data (J a)} {c : ℕ}
    (S : ∀ a, CentralSplit (P a) (Q a) c) {W : Type*} [Group W] [Finite W]
    (ρ : W →* (Families P ≃L[ℂ] Families P)) (σ : W →* (Families Q ≃L[ℂ] Families Q)),
    CentralCompatible S ρ σ →
    ∃ (D : ↥(fixed Q σ) →L[ℂ] ↥(fixed P ρ)) (U : ↥(fixed P ρ) →L[ℂ] ↥(fixed Q σ)),
      Function.LeftInverse D U ∧
      (∀ g, values P (D g) = values Q g ∘ centralPoint S) ∧
      ∀ (A : ArchOrbital.{t,o,x}) (B : ArchOrbital.{t',o',x'}) (p : B.tests.Test →L[ℂ] A.tests.Test)
        (s : A.tests.Test →L[ℂ] B.tests.Test), Function.RightInverse s p →
        ∀ (e : B.Q ≃L[ℂ] ↥(fixed Q σ)) (t : A.tests.Test → Point P → ℂ),
          (∀ f, t f = 0 ↔ A.proj f = 0) →
          (∀ g, t (p g) = values Q (e (B.proj g)) ∘ centralPoint S) →
          ∃ (d : A.Q ≃L[ℂ] ↥(fixed P ρ)) (q : B.Q →L[ℂ] A.Q),
            (∀ f, values P (d (A.proj f)) = t f) ∧
            (∀ g, q (B.proj g) = A.proj (p g)) ∧
            (∀ x, d (q x) = D (e x)) ∧ (∀ y, d.symm y = q (e.symm (U y)))

end Langlands.Endoscopy.Archimedean.PW
