import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightData

/-! # Integral directions on a common chamber face -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining
open ClassicalTits ClassicalWeight ArthurNormalization
open scoped Classical

universe g w l

/-- The matrix cones cover the integral split center and are cut out there by
nonnegativity of the weights of the corresponding dual nilradicals. -/
def ArthurNormalization.ChamberCones {G : Type g} [Group G] [TopologicalSpace G]
    {η : Type w} (std : η → Parabolic G) (M : Subgroup G)
    {k : Kind} {n : ℕ} {B : Type l} [Field B] (A : Frame k n B G) (L : Levi k n) : Prop :=
  (∀ x ∈ L.splitCenter, ∃ P ∈ parabolicsWithLevi std M, NonnegativeOn A P.P x) ∧
  (∀ P ∈ parabolicsWithLevi std M, ∀ x ∈ L.splitCenter,
    NonnegativeOn A P.P x ↔ ∀ β ∈ nilradicalWeights A L P.P, 0 ≤ β x)

/-- Each direction in the kernel of one integral form lies along the common
face, and all scalar weights of the two sides vanish on that direction. -/
def ArthurNormalization.AdjacentFaces {G : Type g} [Group G] [TopologicalSpace G]
    {η : Type w} (std : η → Parabolic G) (M : Subgroup G)
    {k : Kind} {n : ℕ} {B : Type l} [Field B] (A : Frame k n B G) (L : Levi k n) : Prop :=
  ∀ P ∈ parabolicsWithLevi std M, ∀ Q ∈ parabolicsWithLevi std M,
    ∀ T : Subgroup G, separatingLevis std M P Q = {T} →
      ∃ r : Lattice n, ∀ x ∈ L.splitCenter, dotProduct r x = 0 →
        (∀ β ∈ leviWeights A L T (P.P ⊓ T) ∪ leviWeights A L T (Q.P ⊓ T), β x = 0) ∧
        ∃ z ∈ L.splitCenter, NonnegativeOn A P.P (z + x) ∧ NonnegativeOn A P.P (z - x) ∧
          NonnegativeOn A Q.P (z + x) ∧ NonnegativeOn A Q.P (z - x)

/-- A weight partition on a gallery of matrix chambers yields integral common faces. -/
def AdjacentFaceStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] {η : Type w} (std : η → Parabolic G)
    (M : Subgroup G) {k : Kind} {n : ℕ} {B : Type l} [Field B]
    (A : Frame k n B G) (L : Levi k n),
    ChamberDistance (parabolicsWithLevi std M) (chamberDistance std M) →
    WeightPartition std M A L → ChamberCones std M A L → AdjacentFaces std M A L

end Langlands.Endoscopy.GenericIntertwining
