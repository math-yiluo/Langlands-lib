import Langlands.Endoscopy.LocalDuality.TorusDuality
import Langlands.Ngo.Counting.UnramifiedComparison

/-! # Local torus classes and Frobenius twists -/

namespace Langlands.Ngo.Counting

open _root_.AlgebraicGeometry _root_.CategoryTheory GroupScheme
open scoped _root_.CategoryTheory.MonObj
open Function GroupTheory Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality
open Representation Multiplicative

universe u v w

/-- For a local torus with the indicated periodic loop points and component
map, every Galois class restricts trivially to inertia. Evaluation of an
inertia-trivial representative at Frobenius gives the unique comparison with
torsion twists of the quotient of loop points. -/
def TorusComparisonStatement : Prop :=
  ∀ (F K : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field K] [Algebra F K] [IsSepClosure F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp →
    ∀ (I : Subgroup (K ≃ₐ[F] K)) [I.Normal] (Fr : K ≃ₐ[F] K), IsFrobeniusLift I Fr →
      let A := affinePoints T.toGrp (CommAlgCat.of F K)
      let U := fixedGroup I A
      ∀ (ρ : U ≃* U), (∀ a, (ρ a).val = Fr • a.val) →
        ∀ (R : Type v) [CommGroup R] (σ : R ≃* R) (j : U →* R),
          Injective j → (∀ a, j (ρ a) = σ (j a)) →
          (∀ t, ∀ n : ℕ, 0 < n → IsPeriodicPt σ n t → ∃ a, j a = t) →
          ∀ (P : Type w) [CommGroup P] (s : P ≃* P) (φ : R →* P),
            Surjective φ → (∀ a, φ (σ a) = s (φ a)) →
            (∀ p, ∃ n : ℕ, 0 < n ∧ IsPeriodicPt s n p) →
            (∀ n : ℕ, 0 < n → ∀ k ∈ φ.ker, ∃ d ∈ φ.ker, k * σ^[n] d = d) →
            let L := torusAction F K T
            let C := Multiplicative (Coinvariants (L.comp I.subtype))
            ∀ (sC : C ≃* C), (∀ m, sC (ofAdd (Coinvariants.mk (L.comp I.subtype) m)) =
              ofAdd (Coinvariants.mk (L.comp I.subtype) (L Fr m))) →
              ∀ (q : P →* C), Surjective q → (∀ p, q (s p) = sC (q p)) →
              (∀ k, q k = 1 → ∃ d, q d = 1 ∧ d * (s d)⁻¹ = k) →
              TrivialOnInertia I A ∧
                ∃! e : TorusH1 F K T ≃* CommGroup.torsion (TwistCoinvariants s),
                  IsFrobeniusComparison I Fr j s φ e

end Langlands.Ngo.Counting
