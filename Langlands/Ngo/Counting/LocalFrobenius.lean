import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.Galois.FiniteField.Frobenius
import Langlands.Ngo.Counting.CyclicCocycle

/-! # Geometric Frobenius on inertia invariants -/

namespace Langlands.Ngo.Counting

open ValuativeRel LocalGalois.SepClosed Endoscopy.TwistedConjugacy Function

universe u v w

/-- Every lift of geometric Frobenius satisfies the cyclic quotient and density
conditions. On inertia invariants with locally constant Galois orbit maps,
Frobenius acts periodically and detects the rational points. -/
def LocalFrobeniusStatement : Prop :=
  ∀ (F : Type u) (K : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K],
    letI : IsSepClosed K := IsSepClosure.sep_closed F
    let I := absoluteInertia F K
    let f := absoluteResidueHom F K
    let σ := Galois.FiniteField.geometricFrobenius 𝓀[F]
    (∃ Fr, f Fr = σ) ∧ ∀ Fr, f Fr = σ → IsFrobeniusLift I Fr ∧
      ∀ (A : Type w) [Group A] [MulDistribMulAction Gal(K/F) A],
        (∀ a : A, IsLocallyConstant (fun g : Gal(K/F) => g • a)) →
        let U := fixedGroup I A
        ∃! ρ : U ≃* U, (∀ a, (ρ a).val = Fr • a.val) ∧
          (∀ a, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt ρ n a) ∧
          ∀ a, ρ a = a ↔ a.val ∈ fixedGroup Gal(K/F) A

end Langlands.Ngo.Counting
