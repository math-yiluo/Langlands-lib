import Langlands.Endoscopy.TwistedTransferFactor.ZPairMap
import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Topology.Algebra.MulAction

/-! The reduction in KS §2.2 from the pinning stabilizer to continuous cohomology of tori. -/

namespace Langlands.Endoscopy.TwistedTransferFactor

open Topology groupCohomology
universe u v w a b

variable (W : Type u) {V : Type a} {D : Type b} [Group W] [CommGroup V] [CommGroup D]
    [TopologicalSpace W] [TopologicalSpace V] [TopologicalSpace D]
    [MulDistribMulAction W V] [MulDistribMulAction W D]

/-- Surjectivity on continuous first cohomology, written on representatives. -/
def SurjectiveOnH1 (π : V →* D) : Prop :=
  ∀ f : W → D, Continuous f → IsMulCocycle₁ f →
    ∃ (g : W → V) (d : D), Continuous g ∧ IsMulCocycle₁ g ∧
      ∀ t, f t = π (g t) * (t • d / d)

/-- Use the central torus of the larger dual group to correct the map on the
pinning stabilizer, then extend to the whole source. -/
def ZPairLiftStatement : Prop :=
  ∀ {W : Type u} {E : Type v} {B : Type w} [Group W] [Group E] [Group B]
    [TopologicalSpace W] [TopologicalSpace E] [TopologicalSpace B]
    [IsTopologicalGroup E] [IsTopologicalGroup B]
    (p : E →* W) (q : B →* W), Continuous p → Continuous q →
    ∀ (i : p.ker →* B), IsClosedEmbedding i → (∀ h, q (i h) = 1) →
    ∀ (c : W →* E), Continuous c → (∀ t, p (c t) = t) →
    ∀ (P : Subgroup E), IsQuotientMap (fun z : P ↦ p z) →
    ∀ (s : W →* B), Continuous s → (∀ t, q (s t) = t) →
      (∀ (z : P) (h k : p.ker), z.val * h.val = k.val * z.val →
        s (p z) * i h = i k * s (p z)) →
    ∀ {V : Type a} {D : Type b} [CommGroup V] [CommGroup D]
      [TopologicalSpace V] [TopologicalSpace D] [IsTopologicalGroup V]
      [MulDistribMulAction W V] [MulDistribMulAction W D] [ContinuousSMul W V]
      (π : V →* D), Continuous π → Function.Surjective π →
      (∀ (t : W) v, π (t • v) = t • π v) → SurjectiveOnH1 W π →
    ∀ (j : π.ker →* B), Continuous j → (∀ v, q (j v) = 1) →
      (∀ v h, Commute (j v) (i h)) →
      (∀ (t : W) (v v' : π.ker), t • v.val = v'.val → s t * j v = j v' * s t) →
    ∀ (u : P → V), Continuous u → (∀ z y : P, u (z * y) = p z • u y * u z) →
      (∀ (z : P) (hz : p z = 1), ∃ v : π.ker, v.val = u z ∧ j v = i ⟨z.val, hz⟩) →
      ∃ ξ : E →* B, IsZPairMap p q i ξ ∧ IsClosedEmbedding ξ

end Langlands.Endoscopy.TwistedTransferFactor
