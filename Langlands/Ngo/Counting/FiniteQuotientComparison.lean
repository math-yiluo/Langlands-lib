import Langlands.Ngo.Counting.DegreeTwists
import Langlands.Ngo.Counting.LatticeGroup

/-! # Detecting equality of counts for finite type lattice quotients -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory Langlands.GroupoidCardinality

universe u v

/-- Represented fppf quotients of finite type in Ngô 8.1.9(3). -/
def HasFiniteTypeLatticeQuotients (k : Type u) [Field k] (G : CommGroupScheme (Spec (.of k)))
    {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) : Prop :=
  ∃ (L : DiscreteSubgroup k G) (Q : CommGroupScheme (Spec (.of k))) (q : G.toGrp ⟶ Q.toGrp)
    (Y : Over (Spec (.of k))) (π : X ⟶ Y),
    LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧ IsGroupQuotient L q ∧
    LocallyOfFiniteType Y.hom ∧ QuasiCompact Y.hom ∧ IsOrbitQuotient L a π

/-- Ngô 8.1.14 for represented finite type lattice quotients, with coefficients
in any field of characteristic zero and comparison in all positive degrees. -/
def FiniteQuotientComparisonStatement : Prop :=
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
          ∀ N : ℕ, (∀ (n : ℕ) (hn : 0 < n), N ≤ n →
            degreeMass k G a χ hχ n (hf n hn) = degreeMass k G' a' χ' hχ' n (hf' n hn)) →
          ∀ (n : ℕ) (hn : 0 < n),
            degreeMass k G a χ hχ n (hf n hn) = degreeMass k G' a' χ' hχ' n (hf' n hn)

end Langlands.Ngo.Counting
