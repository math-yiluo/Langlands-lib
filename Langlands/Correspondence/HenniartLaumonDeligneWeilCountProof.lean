import Langlands.Correspondence.HenniartPolarPartTruncatedUniquenessProof
import Langlands.Correspondence.HenniartWeilTruncatedConductorCountProof
import Langlands.Correspondence.HenniartWeilUnramifiedDescentCountProof
import Langlands.Galois.Local.UnramifiedCriterionProof

/-!
# The Weil-side count in the close range from (LD)

Truncated polar-part uniqueness converts the conductor count into the
torsion-number-one count. Unramified descent then gives the refined count.
-/

namespace Langlands.Henniart

open Numerical

universe uK uW

/-- The truncated conductor count determines the torsion-number-one counts. -/
private theorem weilTwistIrreducibleCount_eq_polarTwistCount {p : ℕ} [Fact p.Prime]
    (hLD : LaumonDeligneCountStatement.{uK, uW}) (L : PadicField.{uK} p) :
    ∀ n s : ℕ, 1 ≤ n → s < n * L.canonicalTopologicalData.ramificationIndex →
      weilTwistIrreducibleCount.{uK, uW} L (n - 1) s =
        (polarTwistCount L.canonicalTopologicalData.residueCardinality n s : ℕ∞) := by
  have hq : IsPrimePow L.canonicalTopologicalData.residueCardinality := by
    rw [L.canonicalTopologicalData.residueCardinality_eq_pow]
    exact (Nat.Prime.isPrimePow (Fact.out : p.Prime)).pow
      L.canonicalTopologicalData.residueDegree_pos.ne'
  refine polarPartTruncatedUniqueness _ hq _
    (fun n s => weilTwistIrreducibleCount.{uK, uW} L (n - 1) s) ?_
  intro n j hn hj
  have hrank : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hcount := weilTruncatedConductorCount.{uK, uW} hLD p L (n - 1) j
    (by simpa only [hrank] using hj)
  unfold weilConductorCount at hcount
  rw [hrank] at hcount
  refine Eq.trans ?_ hcount
  apply Finset.sum_congr rfl
  intro d hd
  have hdle : d ≤ n := Nat.divisor_le hd
  have hbound : d * j / n ≤ j := by
    calc
      d * j / n ≤ n * j / n := Nat.div_le_div_right (Nat.mul_le_mul_right j hdle)
      _ = j := Nat.mul_div_cancel_left j hn
  have hindices : (Finset.range (j + 1)).filter (fun t => n * t ≤ d * j) =
      Finset.range (d * j / n + 1) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
    rw [Nat.mul_comm n t, ← Nat.le_div_iff_mul_le hn]
    exact ⟨And.right, fun ht => ⟨ht.trans hbound, ht⟩⟩
  rw [hindices]

/-- The count of refined Weil strata below the absolute ramification bound,
assuming (LD), as in the numerical LLC route note, Proposition `prop:LDcount`. -/
theorem laumonDeligneWeilCount : LaumonDeligneWeilCountStatement.{uK, uW} := by
  intro hLD p _ K k s f hs
  obtain ⟨hnecessary, hdescent⟩ := weilUnramifiedDescentCount.{uK, uW}
  by_cases hvalid : 1 ≤ f ∧ f ∣ k + 1 ∧ f ∣ s
  · obtain ⟨hf, hfn, hfs⟩ := hvalid
    refine hdescent p K k s f hf hfn hfs ?_
    intro i _ L ι hL
    have he := (PadicField.ramificationIndex_eq_iff_extensionResidueDegree_eq K L ι).mpr
      (hL.2.trans hL.1.symm)
    have hn : 1 ≤ (k + 1) / f := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos k) hfn) hf
    have hscaled : s / f < (k + 1) / f * L.canonicalTopologicalData.ramificationIndex := by
      apply (Nat.mul_lt_mul_left hf).mp
      rw [← he, ← Nat.mul_assoc, Nat.mul_div_cancel' hfn, Nat.mul_div_cancel' hfs]
      exact hs
    exact weilTwistIrreducibleCount_eq_polarTwistCount hLD L _ _ hn hscaled
  · have hempty : weilRefinedStratum.{uK, uW} K k s f = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp fun h => hvalid (hnecessary p K k s f h)
    have hzero : polarPartCount K.canonicalTopologicalData.residueCardinality (k + 1) f s = 0 := by
      unfold polarPartCount
      exact dite_eq_right (fun h => hvalid h.2.2)
    simp [hempty, hzero]

end Langlands.Henniart
