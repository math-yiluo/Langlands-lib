import Langlands.Endoscopy.ECR.Distribution
import Langlands.Endoscopy.Packet.Branching

/-! # Formal character sums and their test function identities -/

noncomputable section
namespace Langlands.Endoscopy.ECR.Spectrum
open Packet
universe u v w g r
variable {C : Catalog.{u,v,w}} (S : Spectrum.{u,v,w,g,r} C) {G : C.G}

/-- Evaluation of formal complex combinations of irreducibles on full tests. -/
def realize (G : C.G) : (S.Irr G →₀ ℂ) →ₗ[ℂ] (S.Test G → ℂ) :=
  Finsupp.linearCombination ℂ (S.theta G)

@[simp] theorem realize_single (π : S.Irr G) (c : ℂ) (f : S.Test G) :
    S.realize G (Finsupp.single π c) f = c * S.theta G π f := by
  simp [realize]

theorem realize_injective (indep : LinearIndependent ℂ (S.theta G)) :
    Function.Injective (S.realize G) := indep.finsuppLinearCombination_injective

/-- It suffices to check additivity on irreducibles for the chosen decomposition
of a test. No closure of the test predicate under arbitrary addition is needed. -/
theorem realize_add_test {f f₁ f₂ : S.Test G}
    (h : ∀ π, S.theta G π f = S.theta G π f₁ + S.theta G π f₂) (v : S.Irr G →₀ ℂ) :
    S.realize G v f = S.realize G v f₁ + S.realize G v f₂ := by
  simp only [realize, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply,
    Pi.smul_apply, h, smul_add, Finset.sum_add_distrib]

variable {I B A : Type*} [AddCommGroup B] [AddCommGroup A]
    (P : PairedPacket I B) (Q : PairedPacket (S.Irr G) A) (q : B →+ A)
    (D : I → S.Irr G →₀ ℂ)

/-- Unnormalized packet sum after applying an operation to each label. -/
def weightedValue (b : B) (f : S.Test G) : ℂ :=
  ∑ i, P.pairing i b * S.realize G (D (P.label i)) f

theorem weightedValue_add_test (b : B) {f f₁ f₂ : S.Test G}
    (h : ∀ π, S.theta G π f = S.theta G π f₁ + S.theta G π f₂) :
    S.weightedValue P D b f = S.weightedValue P D b f₁ + S.weightedValue P D b f₂ := by
  simp only [weightedValue, S.realize_add_test h, mul_add, Finset.sum_add_distrib]

theorem weightedValue_eq (b : B) (f : S.Test G) :
    S.weightedValue P D b f = S.realize G (∑ i, P.pairing i b • D (P.label i)) f := by
  simp [weightedValue, map_sum, Finset.sum_apply]

theorem weightedValue_single (a : A) (f : S.Test G) :
    S.weightedValue Q (fun π => Finsupp.single π 1) a f =
      ∑ j, Q.pairing j a * S.theta G (Q.label j) f := by
  simp [weightedValue]

/-- The identity used for either induction or derivatives is detected on all
full tests provided the target characters are linearly independent. -/
theorem branching_iff (indep : LinearIndependent ℂ (S.theta G)) :
    P.Branching Q q D ↔ ∀ b f, S.weightedValue P D b f =
        ∑ j, Q.pairing j (q b) * S.theta G (Q.label j) f := by
  simp only [← S.weightedValue_single Q, S.weightedValue_eq]
  constructor
  · intro h b f
    rw [h b]
  · intro h b
    exact S.realize_injective indep (funext (h b))

end Langlands.Endoscopy.ECR.Spectrum
