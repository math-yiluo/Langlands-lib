import Langlands.Representation.NormalizedIntertwining.SpehPairDominationInputs
import Langlands.Representation.NormalizedIntertwining.SpehPairHolomorphyReduction
import Langlands.Representation.NormalizedIntertwining.SpehBlockSplitAssembly
import Langlands.Representation.Classification.CenteredUnitarySegmentParametrization

/-!
# Reduction of Mœglin–Waldspurger §I.6.3 (i) to its steps

Mœglin–Waldspurger (1989), §I.6.3, proof of the Lemma, printed pp. 622–624.
`spehPairDominationHolomorphy_of` derives `SpehPairDominationHolomorphyStatement` from the
rank-one step `SpehPairRankOneHolomorphyStatement`, MW §I.4 (i) (`DiscretePairPoleStatement`)
and the four statements of `SpehPairDominationInputs`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

/-- For half-lengths `t = (L - 1)/2` and `t' = (L' - 1)/2`, the number
`t + t' + |t - t'| = 2 max(t, t')` is an integer. -/
theorem exists_int_halfLength_add_abs (L L' : ℕ) :
    ∃ M : ℤ, ((L : ℝ) - 1) / 2 + ((L' : ℝ) - 1) / 2 +
      |((L : ℝ) - 1) / 2 - ((L' : ℝ) - 1) / 2| = M := by
  rcases le_total (((L : ℝ) - 1) / 2) (((L' : ℝ) - 1) / 2) with h | h
  · refine ⟨(L' : ℤ) - 1, ?_⟩
    rw [abs_of_nonpos (by linarith)]
    push_cast
    ring
  · refine ⟨(L : ℤ) - 1, ?_⟩
    rw [abs_of_nonneg (by linarith)]
    push_cast
    ring

section Steps

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {n n' : ℕ} {hn : 0 < n} {hn' : 0 < n'}
  {δ : letI := F.canonicalTopologicalData.topology
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
  {δ' : letI := F.canonicalTopologicalData.topology
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n' F.Carrier)}

/-- The hypothesis of `SpehPairDominationHolomorphyStatement` on the first block
`J 0` of a pair says that `J 0` is a Speh block. -/
theorem isSpehBlock_zero_of_exists {k m : ℕ} {hm : 0 < m}
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
      (Shahidi.twoBlocks ((k + 1) * n) m (Nat.mul_pos k.succ_pos hn) hm))
    (h : (∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k + 1) n hn)
          Fin.revPerm (fun _ => δ) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J 0).representation))) :
    IsSpehBlock F ψ ν hn δ k (J 0) := by
  exact h

/-- A Speh block `J 0` satisfies the hypothesis of `SpehPairDominationHolomorphyStatement`
on the first block of a pair. -/
theorem exists_of_isSpehBlock_zero {k m : ℕ} {hm : 0 < m}
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
      (Shahidi.twoBlocks ((k + 1) * n) m (Nat.mul_pos k.succ_pos hn) hm))
    (h : IsSpehBlock F ψ ν hn δ k (J 0)) :
    (∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k + 1) n hn)
          Fin.revPerm (fun _ => δ) (fun j => (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J 0).representation)) := by
  exact h

/-- The hypothesis of `SpehPairDominationHolomorphyStatement` on the second block
`J 1` of a pair says that `J 1` is a Speh block. -/
theorem isSpehBlock_one_of_exists {k' m : ℕ} {hm : 0 < m}
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
      (Shahidi.twoBlocks m ((k' + 1) * n') hm (Nat.mul_pos k'.succ_pos hn')))
    (h : (∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k' + 1) n' hn')
          Fin.revPerm (fun _ => δ') (fun j => (((k' : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J 1).representation))) :
    IsSpehBlock F ψ ν hn' δ' k' (J 1) := by
  exact h

/-- A Speh block `J 1` satisfies the hypothesis of `SpehPairDominationHolomorphyStatement`
on the second block of a pair. -/
theorem exists_of_isSpehBlock_one {k' m : ℕ} {hm : 0 < m}
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
      (Shahidi.twoBlocks m ((k' + 1) * n') hm (Nat.mul_pos k'.succ_pos hn')))
    (h : IsSpehBlock F ψ ν hn' δ' k' (J 1)) :
    (∃ A, IsNormalizedValue F ψ ν (B := BlockShape.uniform (k' + 1) n' hn')
          Fin.revPerm (fun _ => δ') (fun j => (((k' : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ)) A ∧
        letI := F.canonicalTopologicalData.topology
        Nonempty (A.range.toRepresentation.Equiv (J 1).representation)) := by
  exact h

/-- The cuspidal match of `DiscretePairPoleStatement` (the sign-corrected condition (a) of
MW §I.4) for the supercuspidal bases of two segment parameters at the imaginary part `y`:
`ρ ⊗ |det|^(i y) ≅ ρ'`. -/
def SegmentBaseTwist
    (P : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n δ)
    (P' : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n' δ')
    (y : ℝ) : Prop :=
  ∃ h : P'.segment.rank = P.segment.rank, letI := F.canonicalTopologicalData.topology
    Nonempty (SmoothRep.twist
      (F.canonicalTopologicalData.determinantComplexPower P.segment.rank (Complex.I * (y : ℂ)))
      (F.canonicalTopologicalData.isOpen_ker_determinantComplexPower P.segment.rank
        (Complex.I * (y : ℂ))) P.base.obj ≅ h ▸ P'.base.obj)

set_option maxHeartbeats 800000 in
/-- In MW §I.6.3 (printed p. 622), if condition (a) fails, or `b - b' - (t + t')` is not an
integer, or `b' - |t - t'| ≤ a`, then every rank-one operator `N(σ, δ ⊗ δ', ·)` met by the
pair of Speh blocks is holomorphic by MW §I.4 (i), so `N(σ, (J, J'), ·)` is holomorphic at
`s` by the rank-one step. -/
theorem holomorphic_of_rankOne (hA : SpehPairRankOneHolomorphyStatement.{uF, uV})
    (hB : DiscretePairPoleStatement.{uF, uV})
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hδ' : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation)
    (P : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n δ)
    (P' : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n' δ')
    {k k' : ℕ}
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
      (Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n')
        (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn')))
    (hJ0 : IsSpehBlock F ψ ν hn δ k (J 0)) (hJ1 : IsSpehBlock F ψ ν hn' δ' k' (J 1))
    (s : Fin 2 → ℂ)
    (h : ¬ SegmentBaseTwist P P' (s 0 - s 1).im ∨
      ¬ (∃ z : ℤ, ((s 0).re + (k : ℝ) / 2) - ((s 1).re + (k' : ℝ) / 2) -
          (((P.segment.length : ℝ) - 1) / 2 + ((P'.segment.length : ℝ) - 1) / 2) = z) ∨
      (s 1).re + (k' : ℝ) / 2 -
          |((P.segment.length : ℝ) - 1) / 2 - ((P'.segment.length : ℝ) - 1) / 2| ≤
        (s 0).re - (k : ℝ) / 2) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s := by
  have h0 := exists_of_isSpehBlock_zero J hJ0
  have h1 := exists_of_isSpehBlock_one J hJ1
  have hA' := hA p F ψ ν n n' hn hn' δ δ' hδ hδ' k k' J
  have hA'' := hA' h0
  have hA''' := hA'' h1
  refine hA''' (pairBlocks.{uF, uV} hn hn' δ δ') rfl rfl s ?_
  intro j j'
  refine (hB p F ψ ν n n' hn hn' (pairBlocks.{uF, uV} hn hn' δ δ') (Fin.forall_fin_two.2 ⟨hδ, hδ'⟩)
    P.segment P.degree_eq P.base P.base_repr P.unitarizable P.head
    P'.segment P'.degree_eq P'.base P'.base_repr P'.unitarizable P'.head _).1 ?_
  rintro ⟨ha, ⟨z, hz⟩, -, hlt⟩
  have him : ((![s 0 + (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ),
      s 1 + (((k' : ℝ) / 2 - (j' : ℕ) : ℝ) : ℂ)] : Fin 2 → ℂ) 0 -
      (![s 0 + (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ),
        s 1 + (((k' : ℝ) / 2 - (j' : ℕ) : ℝ) : ℂ)] : Fin 2 → ℂ) 1).im = (s 0 - s 1).im := by
    simp
  have hre : ((![s 0 + (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ),
      s 1 + (((k' : ℝ) / 2 - (j' : ℕ) : ℝ) : ℂ)] : Fin 2 → ℂ) 0 -
      (![s 0 + (((k : ℝ) / 2 - (j : ℕ) : ℝ) : ℂ),
        s 1 + (((k' : ℝ) / 2 - (j' : ℕ) : ℝ) : ℂ)] : Fin 2 → ℂ) 1).re =
      ((s 0).re + (k : ℝ) / 2) - ((s 1).re + (k' : ℝ) / 2) - (j : ℕ) + (j' : ℕ) := by
    simp
    ring
  have ha' : SegmentBaseTwist P P' (s 0 - s 1).im := by
    have key : ∀ y : ℝ, y = (s 0 - s 1).im → SegmentBaseTwist P P' y →
        SegmentBaseTwist P P' (s 0 - s 1).im := by
      rintro y rfl hy
      exact hy
    exact key _ him ha
  rw [hre] at hz hlt
  have hj : ((j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
  have hj' : (0 : ℝ) ≤ ((j' : ℕ) : ℝ) := Nat.cast_nonneg _
  rcases h with h | h | h
  · exact h ha'
  · exact h ⟨z + (j : ℕ) - (j' : ℕ), by push_cast; linarith⟩
  · linarith

/-- MW §I.6.3, printed pp. 622–623, the case `k' = 0` of the domination `b' - |t - t'| ≤ b`.
Outside the rank-one case, `c = b' - |t - t'|` satisfies `a < c ≤ b` and `b - c ∈ ℤ`. If
`c = b` this is MW §I.6.2, and otherwise the split
`J(δ, a, b) ⊂ J(δ, a, c) × J(δ, c + 1, b)` reduces it to MW §I.6.2 for `J(δ, a, c)` and to the
rank-one case for `J(δ, c + 1, b)`. -/
theorem holomorphic_of_dominated_zero (hA : SpehPairRankOneHolomorphyStatement.{uF, uV})
    (hB : DiscretePairPoleStatement.{uF, uV}) (hC : SpehBlockLeftSplitStatement.{uF, uV})
    (hE : SpehDiscretePairHolomorphyStatement.{uF, uV})
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hδ' : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation)
    (P : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n δ)
    (P' : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n' δ')
    {k : ℕ}
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
      (Shahidi.twoBlocks ((k + 1) * n) ((0 + 1) * n')
        (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos (0 : ℕ).succ_pos hn')))
    (hJ0 : IsSpehBlock F ψ ν hn δ k (J 0)) (hJ1 : IsSpehBlock F ψ ν hn' δ' 0 (J 1))
    (s : Fin 2 → ℂ)
    (h : (s 1).re -
          |((P.segment.length : ℝ) - 1) / 2 - ((P'.segment.length : ℝ) - 1) / 2| ≤
        (s 0).re + (k : ℝ) / 2) :
    IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s := by
  classical
  by_cases ha : SegmentBaseTwist P P' (s 0 - s 1).im
  swap
  · exact holomorphic_of_rankOne hA hB hδ hδ' P P' J hJ0 hJ1 s (Or.inl ha)
  by_cases hz : ∃ z : ℤ, ((s 0).re + (k : ℝ) / 2) - ((s 1).re + ((0 : ℕ) : ℝ) / 2) -
      (((P.segment.length : ℝ) - 1) / 2 + ((P'.segment.length : ℝ) - 1) / 2) = z
  swap
  · exact holomorphic_of_rankOne hA hB hδ hδ' P P' J hJ0 hJ1 s (Or.inr (Or.inl hz))
  by_cases hc : (s 1).re + ((0 : ℕ) : ℝ) / 2 -
      |((P.segment.length : ℝ) - 1) / 2 - ((P'.segment.length : ℝ) - 1) / 2| ≤
        (s 0).re - (k : ℝ) / 2
  · exact holomorphic_of_rankOne hA hB hδ hδ' P P' J hJ0 hJ1 s (Or.inr (Or.inr hc))
  rw [not_le] at hc
  simp only [Nat.cast_zero, zero_div, add_zero] at hz hc
  obtain ⟨z, hz⟩ := hz
  obtain ⟨M, hM⟩ := exists_int_halfLength_add_abs P.segment.length P'.segment.length
  -- `m = b - c` is a natural number.
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℝ) = (s 0).re + (k : ℝ) / 2 -
      ((s 1).re - |((P.segment.length : ℝ) - 1) / 2 - ((P'.segment.length : ℝ) - 1) / 2|) := by
    have h0 : (0 : ℤ) ≤ z + M := by
      have : (0 : ℝ) ≤ ((z + M : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    refine ⟨(z + M).toNat, ?_⟩
    have : (((z + M).toNat : ℤ) : ℝ) = ((z + M : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg h0
    rw [show (((z + M).toNat : ℕ) : ℝ) = (((z + M).toNat : ℤ) : ℝ) by norm_cast, this]
    push_cast
    linarith
  have hmk : m < k := by
    have : (m : ℝ) < k := by linarith
    exact_mod_cast this
  rcases m with _ | m
  · refine hE p F ψ ν n n' hn hn' δ δ' hδ hδ' P.segment P.degree_eq P.base P.base_repr
      P.unitarizable P.head P'.segment P'.degree_eq P'.base P'.base_repr P'.unitarizable
      P'.head k J hJ0 hJ1 s ha ?_
    push_cast at hm
    linarith
  · obtain ⟨k₁, rfl⟩ : ∃ k₁, k = k₁ + m + 1 := ⟨k - m - 1, by omega⟩
    obtain ⟨J₁, J₂, hJ₁0, hJ₁1, hJ₂0, hJ₂1, hsplit⟩ :=
      hC p F ψ ν n n' hn hn' δ δ' hδ hδ' k₁ m 0 J hJ0 hJ1
    have hJ₁1' : IsSpehBlock F ψ ν hn' δ' 0 (J₁ 1) := by rw [hJ₁1]; exact hJ1
    have hJ₂1' : IsSpehBlock F ψ ν hn' δ' 0 (J₂ 1) := by rw [hJ₂1]; exact hJ1
    push_cast at hm hc
    refine hsplit s ?_ ?_
    · refine hE p F ψ ν n n' hn hn' δ δ' hδ hδ' P.segment P.degree_eq P.base P.base_repr
        P.unitarizable P.head P'.segment P'.degree_eq P'.base P'.base_repr P'.unitarizable
        P'.head k₁ J₁ hJ₁0 hJ₁1' _ ?_ ?_
      · have hy : ((![s 0 - ((((m : ℝ) + 1) / 2 : ℝ) : ℂ), s 1] : Fin 2 → ℂ) 0 -
            (![s 0 - ((((m : ℝ) + 1) / 2 : ℝ) : ℂ), s 1] : Fin 2 → ℂ) 1).im =
            (s 0 - s 1).im := by simp
        show SegmentBaseTwist P P' _
        rw [hy]
        exact ha
      · simp
        linarith
    · refine holomorphic_of_rankOne hA hB hδ hδ' P P' J₂ hJ₂0 hJ₂1' _ (Or.inr (Or.inr ?_))
      simp
      linarith

/-- Under the domination `b' - |t - t'| ≤ b`, the operator `N(σ, (J, J'), ·)` is
holomorphic at `s` (MW §I.6.3, printed pp. 622–623). In the induction on `k'`, the split
`J(δ', a', b') ⊂ δ'[a'] × J(δ', a' + 1, b')` reduces `k' + 1` to the case `k' = 0` at
`b'_new = a'` and to `k'` at the same `b'`. -/
theorem holomorphic_of_dominated (hA : SpehPairRankOneHolomorphyStatement.{uF, uV})
    (hB : DiscretePairPoleStatement.{uF, uV}) (hC : SpehBlockLeftSplitStatement.{uF, uV})
    (hD : SpehBlockRightSplitStatement.{uF, uV})
    (hE : SpehDiscretePairHolomorphyStatement.{uF, uV})
    (hδ : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ.representation ∧ IsUnitarizable δ.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ.representation)
    (hδ' : letI := F.canonicalTopologicalData.topology
      Representation.IsIrreducible δ'.representation ∧ IsUnitarizable δ'.representation ∧
        F.canonicalTopologicalData.IsSquareIntegrable δ'.representation)
    (P : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n δ)
    (P' : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n' δ') :
    ∀ (k' k : ℕ)
      (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData
        (Shahidi.twoBlocks ((k + 1) * n) ((k' + 1) * n')
          (Nat.mul_pos k.succ_pos hn) (Nat.mul_pos k'.succ_pos hn'))),
      IsSpehBlock F ψ ν hn δ k (J 0) → IsSpehBlock F ψ ν hn' δ' k' (J 1) →
      ∀ s : Fin 2 → ℂ,
        (s 1).re + (k' : ℝ) / 2 -
            |((P.segment.length : ℝ) - 1) / 2 - ((P'.segment.length : ℝ) - 1) / 2| ≤
          (s 0).re + (k : ℝ) / 2 →
        IsNormalizedHolomorphicAt F ψ ν (Equiv.swap 0 1) J s := by
  intro k'
  induction k' with
  | zero =>
    intro k J hJ0 hJ1 s h
    refine holomorphic_of_dominated_zero hA hB hC hE hδ hδ' P P' J hJ0 hJ1 s ?_
    simpa using h
  | succ k' ih =>
    intro k J hJ0 hJ1 s h
    obtain ⟨J₁, J₂, hJ₁0, hJ₁1, hJ₂0, hJ₂1, hsplit⟩ :=
      hD p F ψ ν n n' hn hn' δ δ' hδ hδ' k k' J hJ0 hJ1
    have hJ₁0' : IsSpehBlock F ψ ν hn δ k (J₁ 0) := by rw [hJ₁0]; exact hJ0
    have hJ₂0' : IsSpehBlock F ψ ν hn δ k (J₂ 0) := by rw [hJ₂0]; exact hJ0
    push_cast at h
    refine hsplit s ?_ ?_
    · refine holomorphic_of_dominated_zero hA hB hC hE hδ hδ' P P' J₁ hJ₁0' hJ₁1 _ ?_
      have hk : (0 : ℝ) ≤ k' := Nat.cast_nonneg _
      simp
      linarith
    · refine ih k J₂ hJ₂0' hJ₂1 _ ?_
      simp
      linarith

end Steps

set_option maxHeartbeats 800000 in
/-- The rank-one step, MW §I.4 (i) and the four steps of `SpehPairDominationInputs` imply
`SpehPairDominationHolomorphyStatement` (MW §I.6.3 (i), printed pp. 622–624).
`holomorphic_of_dominated` handles `b' - |t - t'| ≤ b`. The case `a' - |t - t'| ≤ a` reduces to it
for the swapped pair `(J', J)` at `(-c̄', -c̄)` by `SpehPairAdjointHolomorphyStatement`. -/
theorem spehPairDominationHolomorphy_of (hA : SpehPairRankOneHolomorphyStatement.{uF, uV})
    (hB : DiscretePairPoleStatement.{uF, uV}) (hC : SpehBlockLeftSplitStatement.{uF, uV})
    (hD : SpehBlockRightSplitStatement.{uF, uV})
    (hE : SpehDiscretePairHolomorphyStatement.{uF, uV})
    (hF : SpehPairAdjointHolomorphyStatement.{uF, uV}) :
    SpehPairDominationHolomorphyStatement.{uF, uV} := by
  intro p _ F ψ ν n n' hn hn' δ δ' hδ hδ' Δ hΔ ρ hρ hρu hhead Δ' hΔ' ρ' hρ' hρu' hhead'
    k k' J hJ0 hJ1 s
  dsimp only
  intro h
  replace hJ0 := isSpehBlock_zero_of_exists J hJ0
  replace hJ1 := isSpehBlock_one_of_exists J hJ1
  let P : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n δ :=
    ⟨Δ, hΔ, ρ, hρ, hρu, hhead⟩
  let P' : Classification.SquareIntegrableSegmentParameter F F.canonicalTopologicalData n' δ' :=
    ⟨Δ', hΔ', ρ', hρ', hρu', hhead'⟩
  rcases h with h | h
  · exact holomorphic_of_dominated hA hB hC hD hE hδ hδ' P P' k' k J hJ0 hJ1 s
      (by show _ ≤ _; linarith)
  · have key := holomorphic_of_dominated (ψ := ψ) (ν := ν) (hn := hn') (hn' := hn)
      hA hB hC hD hE hδ' hδ P' P k k'
      (pairBlocks.{uF, uV} (Nat.mul_pos k'.succ_pos hn') (Nat.mul_pos k.succ_pos hn) (J 1) (J 0))
      (by exact hJ1) (by exact hJ0) ![-(starRingEnd ℂ) (s 1), -(starRingEnd ℂ) (s 0)] (by
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.neg_re,
          Complex.conj_re]
        rw [abs_sub_comm]
        show _ ≤ _
        linarith)
    exact hF p F ψ ν n n' hn hn' δ δ' hδ hδ' k k' J _ hJ0 hJ1 rfl rfl s key

end Langlands.NormalizedIntertwining
