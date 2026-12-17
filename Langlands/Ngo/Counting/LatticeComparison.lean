import Langlands.Ngo.Counting.DegreeTwists
import Langlands.Ngo.Counting.LatticeGroup
import Langlands.Ngo.Counting.SchemeTrace

/-! # Comparison of normalized masses over finite extensions -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality

universe u v

/-- Hypothesis 8.1.9(3) for represented fppf quotients of schemes,
with separatedness of the space quotient for compact supports. -/
def HasFiniteLatticeQuotients (k : Type u) [Field k] (G : CommGroupScheme (Spec (.of k)))
    {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) : Prop :=
  ∃ (L : DiscreteSubgroup k G) (Q : CommGroupScheme (Spec (.of k))) (q : G.toGrp ⟶ Q.toGrp)
    (Y : Over (Spec (.of k))) (π : X ⟶ Y),
    LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧ IsGroupQuotient L q ∧
    LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧ IsSeparated Y.hom ∧ IsOrbitQuotient L a π

/-- Ngô 8.1.14 for schemes. Eventual equality of the normalized masses
implies equality in every positive degree, in particular over `k`. -/
def LatticeComparisonStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G G' : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] [Group.FG (componentGroup k G)]
    [LocallyOfFiniteType G'.X.hom] [Group.FG (componentGroup k G')]
    (X X' : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [LocallyOfFiniteType X'.hom]
    (a : SchemeAction G.toGrp X) (a' : SchemeAction G'.toGrp X'),
    HasQuasiCompactGeometricStabilizers k G a → HasFiniteLatticeQuotients k G a →
    HasQuasiCompactGeometricStabilizers k G' a' → HasFiniteLatticeQuotients k G' a' →
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let σ' := geometricFrobeniusOnPoints k G'.toGrp
    ∃ (hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n))
      (hf' : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G' a' n)),
      ∀ (K : Type v) [Field K], (PadicAlgCl ℓ ≃+* K) →
        ∀ (χ : geometricPoints k G →* Kˣ) (χ' : geometricPoints k G' →* Kˣ)
          (hχ : ∀ p, χ (σ p) = χ p) (hχ' : ∀ p, χ' (σ' p) = χ' p),
          IsOfFinOrder χ → IsOfFinOrder χ' →
          ∀ N : ℕ, (∀ (n : ℕ) (hn : 0 < n), N ≤ n →
            degreeMass k G a χ hχ n (hf n hn) = degreeMass k G' a' χ' hχ' n (hf' n hn)) →
          ∀ (n : ℕ) (hn : 0 < n),
            degreeMass k G a χ hχ n (hf n hn) = degreeMass k G' a' χ' hχ' n (hf' n hn)

end Langlands.Ngo.Counting
