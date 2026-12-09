import Langlands.Covering.KazhdanPatterson.KPCommonEndSegmentLadder
import Langlands.Covering.KazhdanPatterson.KPMinimalScalarJacquet
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWordRecognition

/-! # The least scalar modulus in a common-end ladder -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection
    ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

private theorem flatten_append_singleton_multiset {X : Type*} (x : X)
    (rows : List (List X)) :
    ((rows.map (fun row => row ++ [x])).flatten : Multiset X) =
      Multiset.replicate rows.length x + (rows.flatten : Multiset X) := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    simp only [List.map_cons, List.flatten_cons, ← Multiset.coe_add, List.length_cons,
      Multiset.replicate_succ, ih, Multiset.cons_add]
    rw [← Multiset.singleton_add]
    change (row : Multiset X) + ({x} : Multiset X) +
        (Multiset.replicate rows.length x + ↑rows.flatten) =
      ({x} : Multiset X) + (Multiset.replicate rows.length x + (↑row + ↑rows.flatten))
    ac_rfl

namespace KPCuspidalSegment

variable (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε)

/-- The cuspidal word obtained by deleting the final member in each row of
the ladder and concatenating the remaining prefixes in row order. -/
def commonEndLadderPrefixWord (b : ℤ) (k : ℕ) : List (KPWeakClass hn K H c D ε) :=
  (List.ofFn fun i : Fin k =>
    List.ofFn fun j : Fin (i : ℕ) => (Δ.endingAt b i).memberWeakClass j).flatten

/-- The cuspidal word of the ladder has one copy of the final class per row,
in addition to the classes in its prefix word. -/
theorem commonEndLadder_word_multiset (b : ℤ) (k : ℕ) :
    ((Δ.commonEndLadder b k).cuspidalWord : Multiset (KPWeakClass hn K H c D ε)) =
      Multiset.replicate k (Δ.weakClassAt b) + (Δ.commonEndLadderPrefixWord b k : Multiset _) := by
  rw [KPMultisegmentOrdering.cuspidalWord_eq_flatten]
  let rows := List.ofFn fun i : Fin k =>
    List.ofFn fun j : Fin (i : ℕ) => (Δ.endingAt b i).memberWeakClass j
  have hrows : (Δ.commonEndLadder b k).segmentWords =
      rows.map (fun row => row ++ [Δ.weakClassAt b]) := by
    unfold KPMultisegmentOrdering.segmentWords rows
    rw [List.map_ofFn]
    congr 1
    funext i
    change (List.ofFn fun j : Fin ((i : ℕ) + 1) => (Δ.endingAt b i).memberWeakClass j) = _
    rw [List.ofFn_succ', List.concat_eq_append]
    exact congrArg (fun x => _ ++ [x]) (Δ.endingAt_last_memberWeakClass b i)
  rw [hrows]
  simpa only [rows, List.length_ofFn, commonEndLadderPrefixWord] using
    flatten_append_singleton_multiset (Δ.weakClassAt b) rows

set_option maxHeartbeats 60000 in
/-- When `a` has absolute value below one, the final members of the ladder
give the least scalar modulus, with multiplicity exactly the number of rows. -/
theorem commonEndLadder_hasScalarCut (b : ℤ) (k : ℕ) (a : Fˣ)
    (ha : LocalField.residueNormalizedAbsoluteValue F (a : F) < 1) :
    HasKPWeakSupportScalarCut hn K H c D ε hA (k * Δ.val.rank) Δ.val.rank a
      ‖kpWeakClassScalarValue hn K H c D ε hA a (Δ.weakClassAt b)‖
      (Multiset.replicate k (Δ.weakClassAt b)) (Δ.commonEndLadderPrefixWord b k : Multiset _) := by
  let : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
  let x₀ := Δ.weakClassAt b
  let modulus : KPWeakClass hn K H c D ε → ℝ :=
    fun x => ‖kpWeakClassScalarValue hn K H c D ε hA a x‖
  change HasKPWeakSupportScalarCut hn K H c D ε hA (k * Δ.val.rank) Δ.val.rank a (modulus x₀)
    (Multiset.replicate k x₀) (Δ.commonEndLadderPrefixWord b k : Multiset _)
  refine ⟨Δ.val.rank_pos, norm_pos_iff.mpr (kpWeakClassScalarValue_ne_zero hn K H c D ε hA a _),
    by rw [Multiset.card_replicate], ?_, ?_⟩
  · intro x hx
    have he : x = x₀ := Multiset.eq_of_mem_replicate hx
    exact he.symm ▸ (show x₀.1 = Δ.val.rank ∧ modulus x₀ = modulus x₀ from ⟨rfl, rfl⟩)
  · intro x hx
    rw [commonEndLadderPrefixWord, Multiset.mem_coe, List.mem_flatten] at hx
    obtain ⟨row, hrow, hy⟩ := hx
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hrow
    subst row
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hy
    subst x
    change (Δ.endingAt b i).val.rank = Δ.val.rank ∧
      modulus x₀ < modulus ((Δ.endingAt b i).memberWeakClass j)
    refine ⟨rfl, ?_⟩
    calc
      modulus x₀ = modulus ((Δ.endingAt b i).memberWeakClass i) :=
        congrArg modulus (Δ.endingAt_last_memberWeakClass b i).symm
      _ < modulus ((Δ.endingAt b i).memberWeakClass j) := by
        simp only [modulus, KPCuspidalSegment.memberWeakClass, kpWeakClassScalarValue_of,
          kpScalarPowerValue]
        exact (Δ.endingAt b i).memberScalarNorm_strictAnti a ha j.isLt

end KPCuspidalSegment

end Langlands.KazhdanPatterson
