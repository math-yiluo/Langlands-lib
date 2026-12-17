import Langlands.Ngo.Counting.CompactTranslation

/-! # Frobenius fixed points twisted by a geometric group element -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- The number of solutions of `p • σ x = x` for geometric `p` is the
alternating trace of inverse translation pullback times Frobenius. -/
def GeometricCountStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (a : SchemeAction G.toGrp X) (p : geometricPoints k G),
    letI := geometricAction k G a
    Finite (FixedTwist p (pointFrobenius k X)) ∧
    (Nat.card (FixedTwist p (pointFrobenius k X)) : PadicAlgCl ℓ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
        (compactTranslation ℓ k G a i p⁻¹ * compactFrobenius ℓ X i)

end Langlands.Ngo.Counting
