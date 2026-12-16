import Langlands.AbelianScheme.PDivisibleGroupFunctor
import Langlands.Geometry.FormalGroup.DieudonneRationalRealization
import Mathlib.Algebra.Module.Lattice

/-! # Realization of a stable Dieudonné lattice by a rational marking -/

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u
namespace Langlands.AbelianScheme

/-- Identify a prescribed full lattice stable under both Dieudonné operators
with the integral module of an abelian scheme in the rational isogeny class. -/
def DieudonneLatticeRealizationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
    (D : DieudonneRealization p k) (A : AbelianScheme (Spec (CommRingCat.of k)))
    (N : Submodule (WittVector p k) (D.obj (A.pDivisibleGroup p)).RationalSpace),
    Submodule.IsLattice (FractionRing (WittVector p k)) N →
    (∀ x ∈ N, (D.obj (A.pDivisibleGroup p)).rationalFrobenius x ∈ N) →
    (∀ x ∈ N, (D.obj (A.pDivisibleGroup p)).rationalVerschiebung x ∈ N) →
    ∃ (B : AbelianScheme (Spec (CommRingCat.of k)))
      (e : Rationalization.of B ≅ Rationalization.of A),
      Set.range (fun w : (D.obj (B.pDivisibleGroup p)).X =>
        D.rationalMap (G := A.pDivisibleGroup p) (H := B.pDivisibleGroup p)
          ((rationalPDivisibleGroupFunctor (CommRingCat.of k) p).map e.inv)
          (1 ⊗ₜ[WittVector p k] w)) = (N : Set _)

end Langlands.AbelianScheme
