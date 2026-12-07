import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.Archimedean.RealLanglandsQuotientProof
import Langlands.Representation.Archimedean.ComplexLanglandsQuotientProof
import Langlands.Representation.Archimedean.PrincipalSeriesGKModule
import Langlands.Representation.Archimedean.RealJacquetFrobeniusProof

/-!
# Langlands parameters of irreducible admissible archimedean blocks

Every irreducible admissible block of `GL_n(ℂ)` or `GL_n(ℝ)` has a Langlands parameter in the
sense of `realParameterSystem` and `complexParameterSystem`. For `ℂ` this is the Langlands
classification `complexLanglandsQuotient`. For `ℝ`, `realLanglandsQuotient` gives real blocks
in Langlands order whose standard module maps nonzero to the block; the parameter relation of
`realParameterSystem` also asks every induced block to have positive weight. An induced block
of negative weight is replaced by its conjugate, and an induced block of weight `0` by its two
position characters; neither change alters the standard module. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean

/-! ### The complex case -/

/-- Every irreducible admissible block of `GL_n(ℂ)` has a Langlands parameter. -/
theorem exists_complexLanglandsParameter {n : ℕ} {b : Block ℂ n}
    (hb : b.IsIrreducibleAdmissible) : ∃ ds, IsComplexLanglandsParameter b ds :=
  complexLanglandsQuotient n b.KFinite b.gkRep b.gkLie
    (isComplexGKModule_kFinite b.space b.smooth (fun k _ f hf => b.translate k f hf)
      b.derivative) hb.1 hb.2

/-! ### Normalizing the weights of real blocks -/

namespace RealWeightNormalization

/-- Replace every induced block of weight `0` by its two position characters
`sgn · |·|^t` and `|·|^t`, and every induced block of negative weight by its conjugate. -/
def normalizeBlocks : List RealBlock → List RealBlock
  | [] => []
  | .character c :: xs => .character c :: normalizeBlocks xs
  | .induced d :: xs =>
    if d.weight = 0 then
      .character (RealJacquetFrobenius.charData 1 d.exponent) ::
        .character (RealJacquetFrobenius.charData 0 d.exponent) :: normalizeBlocks xs
    else .induced (if 0 < d.weight then d else d.conj) :: normalizeBlocks xs

theorem normalizeBlocks_induced_ne {d : ComplexCharacterData} (xs : List RealBlock)
    (h : d.weight ≠ 0) :
    normalizeBlocks (.induced d :: xs) =
      .induced (if 0 < d.weight then d else d.conj) :: normalizeBlocks xs := by
  simp [normalizeBlocks, h]

theorem normalizeBlocks_induced_zero {d : ComplexCharacterData} (xs : List RealBlock)
    (h : d.weight = 0) :
    normalizeBlocks (.induced d :: xs) =
      .character (RealJacquetFrobenius.charData 1 d.exponent) ::
        .character (RealJacquetFrobenius.charData 0 d.exponent) :: normalizeBlocks xs := by
  simp [normalizeBlocks, h]

/-- The replacement of a nonzero weight keeps the absolute value of the weight and the
exponent. -/
theorem replaced_weight {d : ComplexCharacterData} :
    |(if 0 < d.weight then d else d.conj).weight| = |d.weight| ∧
      (if 0 < d.weight then d else d.conj).exponent = d.exponent := by
  split_ifs
  · exact ⟨rfl, rfl⟩
  · exact ⟨abs_neg d.weight, rfl⟩

theorem replaced_natAbs {d : ComplexCharacterData} :
    (if 0 < d.weight then d else d.conj).weight.natAbs = d.weight.natAbs := by
  split_ifs
  · rfl
  · exact Int.natAbs_neg d.weight

theorem realRank_normalizeBlocks : ∀ ds : List RealBlock,
    realRank (normalizeBlocks ds) = realRank ds
  | [] => rfl
  | .character c :: xs => by
    simp only [normalizeBlocks, realRank_cons, realRank_normalizeBlocks xs]
  | .induced d :: xs => by
    by_cases h : d.weight = 0
    · rw [normalizeBlocks_induced_zero xs h]
      simp only [realRank_cons, realRank_normalizeBlocks xs, RealBlock.rank]
      omega
    · rw [normalizeBlocks_induced_ne xs h]
      simp only [realRank_cons, realRank_normalizeBlocks xs, RealBlock.rank]

/-- Every induced block of a normalized list has positive weight. -/
theorem weight_pos_of_mem_normalizeBlocks : ∀ (ds : List RealBlock) (d : ComplexCharacterData),
    RealBlock.induced d ∈ normalizeBlocks ds → 0 < d.weight
  | [], _, h => by simp [normalizeBlocks] at h
  | .character c :: xs, d, h => by
    simp only [normalizeBlocks, List.mem_cons, reduceCtorEq, false_or] at h
    exact weight_pos_of_mem_normalizeBlocks xs d h
  | .induced e :: xs, d, h => by
    by_cases he : e.weight = 0
    · rw [normalizeBlocks_induced_zero xs he] at h
      simp only [List.mem_cons, reduceCtorEq, false_or] at h
      exact weight_pos_of_mem_normalizeBlocks xs d h
    · rw [normalizeBlocks_induced_ne xs he] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
        split_ifs with hpos
        · exact hpos
        · change 0 < -e.weight
          omega
      · exact weight_pos_of_mem_normalizeBlocks xs d h

/-- Every block of a normalized list has the exponent of some block of the original list. -/
theorem exists_exponent_of_mem_normalizeBlocks : ∀ (ds : List RealBlock) (y : RealBlock),
    y ∈ normalizeBlocks ds → ∃ x ∈ ds, realBlockExponent y = realBlockExponent x
  | [], _, h => by simp [normalizeBlocks] at h
  | .character c :: xs, y, h => by
    simp only [normalizeBlocks, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨x, hx, he⟩ := exists_exponent_of_mem_normalizeBlocks xs y h
      exact ⟨x, List.mem_cons_of_mem _ hx, he⟩
  | .induced e :: xs, y, h => by
    by_cases he : e.weight = 0
    · rw [normalizeBlocks_induced_zero xs he] at h
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hxe⟩ := exists_exponent_of_mem_normalizeBlocks xs y h
        exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
    · rw [normalizeBlocks_induced_ne xs he] at h
      rcases List.mem_cons.mp h with rfl | h
      · refine ⟨_, List.mem_cons_self, ?_⟩
        simp only [realBlockExponent, replaced_weight.2]
      · obtain ⟨x, hx, hxe⟩ := exists_exponent_of_mem_normalizeBlocks xs y h
        exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩

theorem isRealLanglandsOrdered_normalizeBlocks : ∀ {ds : List RealBlock},
    IsRealLanglandsOrdered ds → IsRealLanglandsOrdered (normalizeBlocks ds)
  | [], _ => List.Pairwise.nil
  | x :: xs, h => by
    unfold IsRealLanglandsOrdered at h ⊢
    rw [List.pairwise_cons] at h
    obtain ⟨hx, hxs⟩ := h
    have ih : List.Pairwise (fun x y => realBlockExponent y ≤ realBlockExponent x)
        (normalizeBlocks xs) := isRealLanglandsOrdered_normalizeBlocks hxs
    have hrest : ∀ y ∈ normalizeBlocks xs, realBlockExponent y ≤ realBlockExponent x := by
      intro y hy
      obtain ⟨z, hz, he⟩ := exists_exponent_of_mem_normalizeBlocks xs y hy
      rw [he]
      exact hx z hz
    cases x with
    | character c =>
      simp only [normalizeBlocks]
      exact List.Pairwise.cons hrest ih
    | induced e =>
      by_cases he : e.weight = 0
      · rw [normalizeBlocks_induced_zero xs he]
        refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ ih)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · exact le_refl _
          · exact hrest y hy
        · intro y hy
          exact hrest y hy
      · rw [normalizeBlocks_induced_ne xs he]
        refine List.Pairwise.cons ?_ ih
        intro y hy
        have h := hrest y hy
        simpa only [realBlockExponent, replaced_weight.2] using h

theorem realPositionCharacter_normalizeBlocks : ∀ (ds : List RealBlock) (p : ℕ),
    realPositionCharacter (normalizeBlocks ds) p = realPositionCharacter ds p
  | [], _ => rfl
  | .character c :: xs, 0 => rfl
  | .character c :: xs, p + 1 => by
    simp only [normalizeBlocks, realPositionCharacter]
    exact realPositionCharacter_normalizeBlocks xs p
  | .induced e :: xs, p => by
    by_cases he : e.weight = 0
    · rw [normalizeBlocks_induced_zero xs he]
      match p with
      | 0 =>
        funext x
        simp only [realPositionCharacter, realInducedFirstCharacter,
          RealJacquetFrobenius.charData_character_apply, RealJacquetFrobenius.charFun, he,
          Int.natAbs_zero, Nat.cast_zero, zero_div, add_zero, zero_add]
        rfl
      | 1 =>
        funext x
        simp only [realPositionCharacter, realInducedSecondCharacter,
          RealJacquetFrobenius.charData_character_apply, RealJacquetFrobenius.charFun, he,
          Int.natAbs_zero, Nat.cast_zero, zero_div, sub_zero]
        simp
      | p + 2 =>
        simp only [realPositionCharacter]
        exact realPositionCharacter_normalizeBlocks xs p
    · rw [normalizeBlocks_induced_ne xs he]
      match p with
      | 0 =>
        funext x
        simp only [realPositionCharacter, realInducedFirstCharacter, replaced_natAbs,
          replaced_weight.2]
      | 1 =>
        funext x
        simp only [realPositionCharacter, realInducedSecondCharacter, replaced_natAbs,
          replaced_weight.2]
      | p + 2 =>
        simp only [realPositionCharacter]
        exact realPositionCharacter_normalizeBlocks xs p

/-- The absolute value of the weight of the induced block starting at position `p`, and `0`
if no induced block starts there. -/
def blockWeight (ds : List RealBlock) (p : ℕ) : ℤ :=
  match realInducedBlockAt ds p with
  | some d => |d.weight|
  | none => 0

theorem blockWeight_normalizeBlocks : ∀ (ds : List RealBlock) (p : ℕ),
    blockWeight (normalizeBlocks ds) p = blockWeight ds p
  | [], _ => rfl
  | .character c :: xs, 0 => rfl
  | .character c :: xs, p + 1 => by
    simp only [blockWeight, normalizeBlocks, realInducedBlockAt]
    exact blockWeight_normalizeBlocks xs p
  | .induced e :: xs, p => by
    by_cases he : e.weight = 0
    · rw [normalizeBlocks_induced_zero xs he]
      match p with
      | 0 => simp [blockWeight, realInducedBlockAt, he]
      | 1 => simp [blockWeight, realInducedBlockAt]
      | p + 2 =>
        simp only [blockWeight, realInducedBlockAt]
        exact blockWeight_normalizeBlocks xs p
    · rw [normalizeBlocks_induced_ne xs he]
      match p with
      | 0 => simp only [blockWeight, realInducedBlockAt, replaced_weight.1]
      | 1 => simp [blockWeight, realInducedBlockAt]
      | p + 2 =>
        simp only [blockWeight, realInducedBlockAt]
        exact blockWeight_normalizeBlocks xs p

theorem fourier_condition_iff (ds : List RealBlock) (p : ℕ) (Q : ℤ → Prop) :
    (∀ d : ComplexCharacterData, realInducedBlockAt ds p = some d →
      ∀ k : ℤ, |k| < |d.weight| → Q k) ↔ ∀ k : ℤ, |k| < blockWeight ds p → Q k := by
  unfold blockWeight
  cases h : realInducedBlockAt ds p with
  | none =>
    simp only [reduceCtorEq, false_implies, implies_true, true_iff]
    intro k hk
    exact absurd hk (not_lt.mpr (abs_nonneg k))
  | some d =>
    simp only [Option.some.injEq, forall_eq']

/-- Normalizing the weights does not change the standard module. -/
theorem realStandardModule_normalizeBlocks (N : ℕ) (ds : List RealBlock) :
    realStandardModule N (normalizeBlocks ds) = realStandardModule N ds := by
  ext f
  rw [mem_realStandardModule_iff, mem_realStandardModule_iff]
  have hchar : realPositionCharacter (normalizeBlocks ds) = realPositionCharacter ds :=
    funext (realPositionCharacter_normalizeBlocks ds)
  rw [hchar]
  refine and_congr_right fun _ => forall_congr' fun p => ?_
  rw [fourier_condition_iff, fourier_condition_iff, blockWeight_normalizeBlocks]

end RealWeightNormalization

open RealWeightNormalization in
/-- Every irreducible admissible block of `GL_n(ℝ)` has a Langlands parameter with positive
weights. -/
theorem exists_realLanglandsParameter {n : ℕ} {b : Block ℝ n}
    (hb : b.IsIrreducibleAdmissible) : ∃ ds, IsRealLanglandsParameter b ds := by
  obtain ⟨ds, hrank, hord, B, hB, hBi⟩ := realLanglandsQuotient n b.KFinite b.gkRep b.gkLie
    (isRealGKModule_kFinite b.space b.smooth (fun k _ f hf => b.translate k f hf)
      b.derivative) hb.1 hb.2
  refine ⟨normalizeBlocks ds, by rw [realRank_normalizeBlocks, hrank],
    isRealLanglandsOrdered_normalizeBlocks hord,
    weight_pos_of_mem_normalizeBlocks ds, ?_⟩
  have h := realStandardModule_normalizeBlocks n ds
  unfold IsRealStandardIntertwiner at hBi ⊢
  rw [h]
  exact ⟨B, hB, hBi⟩

/-! ### Parameters of block families -/

/-- Irreducible admissible blocks of `GL_N(ℝ)` have Langlands parameters. -/
theorem exists_realBlockParameters {N : ℕ} {B : BlockShape N} {π : Blocks ℝ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) :
    ∃ ds, IsBlockParameters realParameterSystem π ds :=
  ⟨fun i => (exists_realLanglandsParameter (hπ i)).choose,
    fun i => (exists_realLanglandsParameter (hπ i)).choose_spec⟩

/-- Irreducible admissible blocks of `GL_N(ℂ)` have Langlands parameters. -/
theorem exists_complexBlockParameters {N : ℕ} {B : BlockShape N} {π : Blocks ℂ B}
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) :
    ∃ ds, IsBlockParameters complexParameterSystem π ds :=
  ⟨fun i => (exists_complexLanglandsParameter (hπ i)).choose,
    fun i => (exists_complexLanglandsParameter (hπ i)).choose_spec⟩

end Langlands.NormalizedIntertwining.Archimedean
