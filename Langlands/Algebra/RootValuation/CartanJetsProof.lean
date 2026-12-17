import Langlands.Algebra.RootValuation.CartanJets
import Langlands.Algebra.RootValuation.CartanRankProof
import Langlands.Algebra.RootValuation.TwistedBasisProof
import Langlands.AlgebraicGeometry.AffineArcLevelIndependence
import Langlands.AlgebraicGeometry.LinearCutProof

namespace Langlands.RootValuation

open AffineJet Module
open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat

/-- Exact orders are detected on jets and their codimension is the total rank
of the lower-order conditions. -/
theorem cartanJets : CartanJetsStatement := by
  intro k V I _ _ _ _ _ _ w ζ ℓ n E N α m hN hm
  obtain ⟨heval, hr⟩ := cartanRank k V I w ζ ℓ n E N
  obtain ⟨hpoint, _, hclosed, hdim⟩ :=
    linearCutStatement.{0,_,_,_,_} k (Fin n) (Σ i, Fin (m i)) I N
      (E.equations N α m) (fun i => E.jetForm N (α i) (m i))
  have test (x : Fin n → PowerSeries k) : x ∈ E.sourceArcs α m ↔
      point (RingHom.id k) (truncate N x) ∈ E.sourceLocus N α m := by
    rw [TwistedBasis.sourceLocus, hpoint]
    constructor
    · intro hx
      refine ⟨?_, ?_⟩
      · rintro ⟨i, j⟩
        change E.jetForm N (α i) j.val (truncate N x) = 0
        rw [heval x _ _ (j.isLt.trans (hm i))]
        exact (hx.2 i).1 _ j.isLt
      · intro i
        rw [heval x _ _ (hm i)]
        exact (hx.2 i).2
    · rintro ⟨ha, hb⟩
      refine ⟨?_, fun i => ⟨?_, ?_⟩⟩
      · rw [← E.range_expand]
        exact Set.mem_range_self x
      · intro j hj
        rw [← heval x _ _ (hj.trans (hm i))]
        exact ha ⟨i, j, hj⟩
      · rw [← heval x _ _ (hm i)]
        exact hb i
  have hreal : Realizes (E.sourceArcs α m) (E.sourceLocus N α m) := by
    refine ⟨?_, hclosed, test⟩
    apply Set.ext
    intro x
    constructor
    · intro hx
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, hy, heq⟩
      rw [test, ← heq]
      exact (test y).mp hy
  refine ⟨hreal, ?_⟩
  rintro ⟨u, hu⟩
  have hu' : u ∈ Set.range E.expand := by
    rw [E.range_expand]
    exact hu.1
  obtain ⟨x, rfl⟩ := hu'
  obtain ⟨hirr, hcod⟩ := hdim ⟨_, (test x).mp hu⟩
  have hc : schemeCodim (E.sourceLocus N α m) = (linearCost α w ζ m (ℓ * N) : ℕ∞) := by
    rw [TwistedBasis.sourceLocus, hcod, Fintype.card_fin, ← hr α m hm, Nat.add_sub_cancel_left]
  exact ⟨hirr, hc, (levelIndependence k (Fin n) _ N hN _ hreal).1.trans hc⟩

end Langlands.RootValuation
