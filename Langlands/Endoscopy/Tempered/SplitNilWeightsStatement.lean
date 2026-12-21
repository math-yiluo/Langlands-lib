import Langlands.Endoscopy.Classical.SplitBCIwasawaProof
import Langlands.Endoscopy.Tempered.SplitOrbitScalingStatement

/-! # Integral coordinates for split classical nilpotents -/

noncomputable section
namespace Langlands.Endoscopy.SplitBC
open scoped _root_.Matrix

/-- In coordinates obtained by an integral isometry, a nilpotent raises
weights by at least two. Every skew endomorphism strictly raising these
weights is tangent to the orbit at the nilpotent. -/
def SplitNilWeightsStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] (b : Family) (n : ℕ),
    letI := adjointAction b n F
    ∀ x : lieSpace b n F, IsNilpotent x.val →
      ∃ (k : points b n F) (d : Index b n → ℤ),
        (∀ v, k.val.val *ᵥ v ∈ modelLattice b n F ↔ v ∈ modelLattice b n F) ∧
        (∀ i, d i.rev = -d i) ∧
        (∀ i j, (k • x).val i j ≠ 0 → d j + 2 ≤ d i) ∧
        ∀ z : lieSpace b n F, (∀ i j, (k • z).val i j ≠ 0 → d j < d i) →
          ∃ y : lieSpace b n F, z.val = y.val * x.val - x.val * y.val

end Langlands.Endoscopy.SplitBC
