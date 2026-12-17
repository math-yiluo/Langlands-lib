import Langlands.Ngo.Counting.GeometricCount

/-! # Geometric translation counts for powers of Frobenius -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

/-- Count the solutions of `p • σ^n x = x` with one geometric translation
and the `n`th power of the original model Frobenius pullback. -/
def DegreeGeometricStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (a : SchemeAction G.toGrp X) (p : geometricPoints k G)
    (n : ℕ), 0 < n →
    letI := geometricAction k G a
    let τ : Equiv.Perm _ := pointFrobenius k X
    Finite (FixedTwist p (τ ^ n)) ∧
    (Nat.card (FixedTwist p (τ ^ n)) : PadicAlgCl ℓ) =
      ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
        (compactTranslation ℓ k G a i p⁻¹ * compactFrobenius ℓ X i ^ n)

end Langlands.Ngo.Counting
