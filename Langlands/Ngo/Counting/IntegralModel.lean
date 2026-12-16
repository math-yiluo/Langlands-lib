import Langlands.Ngo.Counting.OrbitalMass
import Langlands.Ngo.Counting.TwistedLocus
import Langlands.Ngo.Counting.UnitTransversal
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # The orbital model associated to an integral locus -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction TwistedCoset QuotientIntegration

universe u v w t

/-- A transporter `g` gives the orbital model for the twist by the projection
of `g⁻¹ * σ g`. The volume is measured on the original rational stabilizer. -/
def IntegralModelStatement : Prop :=
  ∀ (G : Type u) [Group G] (σ : G ≃* G) (K : Subgroup G)
    (hK : ∀ k ∈ K, σ k ∈ K), (∀ k ∈ K, ∃ a ∈ K, k * σ a = a) →
    ∀ (X : Type v) [MulAction G X] (x : X) (U : Set X),
    (∀ k ∈ K, ∀ y ∈ U, k • y ∈ U) →
    ∀ (P : Type w) [CommGroup P] (s : P ≃* P) (φ : stabilizer G x →* P),
    Function.Surjective φ →
    (∀ a, ∃ d, d.val = σ a.val ∧ φ d = s (φ a)) →
    (∀ a ∈ φ.ker, ∃ d ∈ φ.ker, a.val * σ d.val = d.val) →
    ∀ (M : Type t) [MulAction P M] (τ : M ≃ M) (he : ∀ h m, τ (h • m) = s h • τ m)
      [Finite (Skeleton (TwistedGroupoid s τ he))] (D : M ≃ ↥(locus K x U)),
    (∀ m, (D (τ m)).val = twist σ K hK 1 (D m).val) →
    (∀ a m, (D (φ a • m)).val = a.val • (D m).val) →
    ∀ j : stabilizer G x, (∀ a : stabilizer G x, Commute j.val a.val) →
    ∀ g : G, g⁻¹ * σ g = j.val →
    let F := ↥(rational σ)
    let H := stabilizer F x
    let J := stabilizer F (g • x)
    let L := (φ.comp (includeStabilizer σ x)).ker
    ∀ [TopologicalSpace F] [IsTopologicalGroup F] [MeasurableSpace F] [BorelSpace F]
      (dg : Measure F) (dt : Measure H) [dt.IsHaarMeasure] [dt.IsMulRightInvariant],
      IsOpen (L : Set H) → IsCompact (L : Set H) → IsClosed (J : Set F) →
      ∀ [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
        (ν : Measure (LeftQuotient J)) (E : H ≃ₜ* J),
        (∀ a : H, (E a).val.val = g * a.val.val * g⁻¹) →
        letI := isMulRightInvariant_map E dt
        IsCompatible J dg (Measure.map E dt) ν →
        IsOrbitalModel s τ (φ j) (g • x) (integral σ K) U dg (dt.real (L : Set H)) ν

end Langlands.Ngo.Counting
