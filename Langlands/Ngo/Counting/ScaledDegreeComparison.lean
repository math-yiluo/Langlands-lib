import Langlands.Ngo.Counting.FiniteQuotientComparison

/-! # Comparing degree masses multiplied by powers of natural numbers -/


open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality

universe u v

/-- Scaled form of Ngô 8.1.14 as used in §8.6.8, for geometric degree masses. -/
def ScaledDegreeComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k]
    (G G' : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
    [LocallyOfFiniteType G'.X.hom] [Group.FG (componentGroup k G')]
    (X X' : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType X'.hom]
    (a : SchemeAction G.toGrp X) (a' : SchemeAction G'.toGrp X'),
    HasQuasiCompactGeometricStabilizers k G a → HasFiniteTypeLatticeQuotients k G a →
    HasQuasiCompactGeometricStabilizers k G' a' → HasFiniteTypeLatticeQuotients k G' a' →
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let σ' := geometricFrobeniusOnPoints k G'.toGrp
    ∃ (hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n))
      (hf' : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G' a' n)),
      ∀ (K : Type v) [Field K] [CharZero K],
        ∀ (χ : geometricPoints k G →* Kˣ) (χ' : geometricPoints k G' →* Kˣ)
          (hχ : ∀ p, χ (σ p) = χ p) (hχ' : ∀ p, χ' (σ' p) = χ' p),
          IsOfFinOrder χ → IsOfFinOrder χ' →
          ∀ b b' N : ℕ, (∀ (n : ℕ) (hn : 0 < n), N ≤ n →
            (b : K) ^ n * degreeMass k G a χ hχ n (hf n hn) =
              (b' : K) ^ n * degreeMass k G' a' χ' hχ' n (hf' n hn)) →
          ∀ (n : ℕ) (hn : 0 < n),
            (b : K) ^ n * degreeMass k G a χ hχ n (hf n hn) =
              (b' : K) ^ n * degreeMass k G' a' χ' hχ' n (hf' n hn)

end Langlands.Ngo.Counting
