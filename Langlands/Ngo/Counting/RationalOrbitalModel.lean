import Langlands.Ngo.Counting.RationalTwistTransport
import Langlands.Ngo.Counting.RationalTwistedCosets
import Langlands.Ngo.Counting.OrbitalMass
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # The orbital model of a rational twist -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction QuotientIntegration
open _root_.Topology

universe u v w r l n m

/-- The torus descends onto the full rational stabilizer. Its original integral
subgroup gives the kernel volume in the orbital model of the twist. -/
def RationalOrbitalModelStatement : Prop :=
  ∀ {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A]
    {T : Type v} [CommGroup T] [TopologicalSpace T]
    {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {G : Type r} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : A →* T) (i : H →* G) (t : T →* G),
    IsEmbedding f → IsEmbedding i → IsClosedEmbedding t →
    ∀ (σ : T ≃* T) (ρ : G ≃* G),
    (∀ a, σ a = a → ∃ x, f x = a) → (∀ h, ρ (i h) = i h) →
    (∀ a, ρ (t a) = t (σ a)) →
    ∀ (z : T) (b : G), t z * ρ b = b →
    ∀ (d : A →* H), DescendsConjugation f i t b d →
    ∀ {Y : Type l} [MulAction H Y] (y : Y),
    (∀ h, h ∈ stabilizer H y ↔ b * i h * b⁻¹ ∈ t.range) →
    let J := stabilizer H y
    d.range = J ∧ IsClosed (J : Set H) ∧
    ∃ E : A ≃ₜ* J, (∀ a, (E a).val = d a) ∧
    ∀ {P : Type n} [CommGroup P] {X : Type m} [MulAction P X]
      (s : P ≃* P) (δ : X ≃ X) (he : ∀ h x, δ (h • x) = s h • δ x)
      [Finite (Skeleton (TwistedGroupoid s δ he))] (p : P)
      (M : Subgroup A) (π : A →* P), π.ker = M → π.range = TwistedCoset.rational s →
      IsOpen (M : Set A) → IsCompact (M : Set A) →
      ∀ (K : Subgroup H) (U : Set Y), (∀ k ∈ K, ∀ x ∈ U, k • x ∈ U) →
      ∀ R, translatedLocus i K b R = TwistedCoset.locus K y U →
      ∀ q : FixedTwist p δ ≃ ↥(translatedLocus i K b R),
      (∀ a x x', π a • x.val = x'.val ↔ d a • (q x).val = (q x').val) →
      ∀ [MeasurableSpace A] [BorelSpace A] [MeasurableSpace H] [BorelSpace H]
        (dg : Measure H) (dt : Measure A) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
        [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
        (ν : Measure (LeftQuotient J)),
        letI := isMulRightInvariant_map E dt
        IsCompatible J dg (Measure.map E dt) ν →
        IsOrbitalModel s δ p y K U dg (dt.real (M : Set A)) ν

end Langlands.Ngo.Counting
