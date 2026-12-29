import Langlands.Endoscopy.Archimedean.PaleyWienerSpace
import Mathlib.Topology.Baire.Lemmas

/-! # Continuity of Paley–Wiener transforms from imaginary evaluations -/

noncomputable section

namespace Langlands.Endoscopy.Archimedean.PW

/-- On a Baire topological vector space, continuity of the scalar evaluations
on the imaginary axis forces continuous factorization through a single stage. -/
def AutomaticContinuityStatement : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [UniformSpace V] [IsUniformAddGroup V]
    [ContinuousSMul ℂ V] [BaireSpace V] {E : Type*} (P : Data E) (T : V →ₗ[ℂ] P.Space),
    (∀ x ∈ P.axis, Continuous (fun v => P.read (T v) x.1 x.2)) ↔
      Continuous T ∧ ∃ (r : Radius) (S : V →L[ℂ] P.Stage r), ∀ v, P.incl r (S v) = T v

end Langlands.Endoscopy.Archimedean.PW
