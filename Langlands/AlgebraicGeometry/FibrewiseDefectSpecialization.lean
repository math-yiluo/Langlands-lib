import Langlands.AlgebraicGeometry.FibrewiseNormalizationDefect
import Langlands.AlgebraicGeometry.NormalizationModuli
import Langlands.Topology.FrontierStratification

/-! # Specialization of the equivariant normalization defect -/

set_option autoImplicit false

universe u v w

open CategoryTheory AlgebraicGeometry Langlands.Topology

namespace Langlands.AlgebraicGeometry

/-- For a family of generically étale covers of smooth projective curves with a finite
group acting over the curves, the geometric invariant defect can only increase under
specialization. Consequently on any frontier stratification after base change on which
the defect is constant stratum by stratum, its values are antitone with closed upper
level sets and locally closed level sets. -/
def FibrewiseDefectSpecializationStatement : Prop :=
  ∀ (A X Y : Scheme.{u}) [AlgebraicGeometry.IsNoetherian A] (q : Y ⟶ X) (x : X ⟶ A),
    IsGenericallyEtaleCurveCover q x →
    ∀ (G : Type v) [Group G] [Finite G] (ρ : G →* Aut (Over.mk q))
      (L : Type w) [AddCommGroup L] [Module.Free ℤ L] [Module.Finite ℤ L]
      (κ : G →* (L ≃ₗ[ℤ] L)),
      let σ := ((Over.map x).mapAut (Over.mk q)).comp ρ
      let Δ := fun (K : Type u) [Field K] [IsAlgClosed K] (a : Spec (CommRingCat.of K) ⟶ A) =>
        fibrewiseNormalizationDefect (q ≫ x) σ κ K a
      (∀ (K K' : Type u) [Field K] [Field K'] [IsAlgClosed K] [IsAlgClosed K']
        (a : Spec (CommRingCat.of K) ⟶ A) (b : Spec (CommRingCat.of K') ⟶ A),
        a (IsLocalRing.closedPoint K) ⤳ b (IsLocalRing.closedPoint K') → Δ K a ≤ Δ K' b) ∧
      ∀ (B : Scheme.{u}) (r : B ⟶ A) (S : FrontierStratification B) (d : S.Index → ℕ),
        (∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (CommRingCat.of K) ⟶ B),
          d (S.label (s (IsLocalRing.closedPoint K))) = Δ K (s ≫ r)) →
        Antitone d ∧ ∀ m : ℕ, IsClosed {b | m ≤ d (S.label b)} ∧
          IsLocallyClosed {b | d (S.label b) = m}

end Langlands.AlgebraicGeometry
