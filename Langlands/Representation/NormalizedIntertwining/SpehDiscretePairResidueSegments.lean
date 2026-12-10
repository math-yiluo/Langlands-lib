import Langlands.Representation.NormalizedIntertwining.SpehDiscretePairResidueInputs
import Langlands.Representation.Classification.SegmentSpecialConstituentExistenceProof

/-!
# Segment blocks for the Speh–discrete residue

The union and intersection in Mœglin–Waldspurger §I.6.2 have total degree equal to
that of the two outer discrete blocks. Their special heads, followed by the shorter
Speh block, give the ordered inducing data in `IsSpehDiscretePairResidueImage`.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
variable {T : F.TopologicalData}

/-- The union segment in the common twist used in MW §I.6.2, p. 620. -/
def spehDiscreteResidueUnion (Δ Δ' : T.Segment.{uV, uF}) (a : ℕ) :
    T.Segment.{uV, uF} where
  base := Δ.base.twist (-((a : ℝ) + 1))
  length := max Δ.length Δ'.length + (a + 1)
  length_pos := Nat.add_pos_right _ a.succ_pos

/-- The intersection segment when it has positive length. -/
def spehDiscreteResidueIntersection (Δ Δ' : T.Segment.{uV, uF}) (a : ℕ)
    (hlt : a + 1 < min Δ.length Δ'.length) : T.Segment.{uV, uF} where
  base := Δ.base.twist ((Δ.length - Δ'.length : ℕ) : ℝ)
  length := min Δ.length Δ'.length - (a + 1)
  length_pos := Nat.sub_pos_of_lt hlt

theorem spehDiscreteResidueUnion_degree_of_boundary
    (Δ Δ' : T.Segment.{uV, uF}) (a : ℕ) (hRank : Δ'.rank = Δ.rank)
    (heq : min Δ.length Δ'.length = a + 1) :
    (spehDiscreteResidueUnion Δ Δ' a).degree = Δ.degree + Δ'.degree := by
  change (max Δ.length Δ'.length + (a + 1)) * Δ.rank =
    Δ.length * Δ.rank + Δ'.length * Δ'.rank
  rw [hRank, ← Nat.add_mul]
  congr 1
  omega

theorem spehDiscreteResidueDegrees_of_overlap
    (Δ Δ' : T.Segment.{uV, uF}) (a : ℕ) (hRank : Δ'.rank = Δ.rank)
    (hlt : a + 1 < min Δ.length Δ'.length) :
    (spehDiscreteResidueIntersection Δ Δ' a hlt).degree +
      (spehDiscreteResidueUnion Δ Δ' a).degree = Δ.degree + Δ'.degree := by
  change (min Δ.length Δ'.length - (a + 1)) * Δ.rank +
    (max Δ.length Δ'.length + (a + 1)) * Δ.rank =
      Δ.length * Δ.rank + Δ'.length * Δ'.rank
  rw [hRank, ← Nat.add_mul, ← Nat.add_mul]
  congr 1
  omega

/-- The boundary shape places the union segment before the shorter Speh block. -/
abbrev spehDiscreteResidueBoundaryShape (m q : ℕ) (hm : 0 < m) (hq : 0 < q)
    {N : ℕ} (h : m + q = N) : BlockShape N where
  length := 2
  size := (Shahidi.twoBlocks m q hm hq).size
  positive := (Shahidi.twoBlocks m q hm hq).positive
  sum_eq := (Shahidi.twoBlocks m q hm hq).sum_eq.trans h

/-- The overlapping shape orders the intersection, union, and shorter Speh block. -/
abbrev spehDiscreteResidueOverlapShape (m q r : ℕ) (hm : 0 < m) (hq : 0 < q) (hr : 0 < r)
    {N : ℕ} (h : m + q + r = N) : BlockShape N where
  length := 3
  size := ![m, q, r]
  positive := by
    intro i
    fin_cases i <;> assumption
  sum_eq := by simpa [Fin.sum_univ_three] using h

section Witnesses

variable (F)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
variable (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
variable {n : ℕ} (hn : 0 < n)
variable (δ : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier))
variable (Δ Δ' : F.canonicalTopologicalData.Segment.{max uF uV, uF}) (a : ℕ)
  (s : Fin 2 → ℂ)
variable (S : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear ((a + 1) * n) F.Carrier))

theorem isSpehDiscretePairResidueImage_boundary
    (heq : min Δ.length Δ'.length = a + 1)
    (U : SmoothRep.{0, uF, max uF uV} ℂ
      (GeneralLinear (spehDiscreteResidueUnion Δ Δ' a).degree F.Carrier))
    (hU : F.canonicalTopologicalData.IsSegmentHead (spehDiscreteResidueUnion Δ Δ' a) U)
    (hS : IsSpehBlock F ψ ν hn δ a S)
    {N : ℕ} (h : (spehDiscreteResidueUnion Δ Δ' a).degree + (a + 1) * n = N) :
    let c := s 0 + ((a : ℂ) + 1) / 2
    let B := spehDiscreteResidueBoundaryShape _ _
      (spehDiscreteResidueUnion Δ Δ' a).degree_pos (Nat.mul_pos a.succ_pos hn) h
    let K : Blocks.{uF, max uF uV} F.canonicalTopologicalData B :=
      Fin.cases U (Fin.cases S finZeroElim)
    IsSpehDiscretePairResidueImage F ψ ν hn δ Δ Δ' a s B K ![c, c - (a : ℂ) / 2] := by
  exact Or.inl ⟨heq, rfl, ⟨rfl, hU⟩, ⟨rfl, hS⟩, rfl, rfl⟩

theorem isSpehDiscretePairResidueImage_overlap
    (hlt : a + 1 < min Δ.length Δ'.length)
    (I : SmoothRep.{0, uF, max uF uV} ℂ
      (GeneralLinear (spehDiscreteResidueIntersection Δ Δ' a hlt).degree F.Carrier))
    (U : SmoothRep.{0, uF, max uF uV} ℂ
      (GeneralLinear (spehDiscreteResidueUnion Δ Δ' a).degree F.Carrier))
    (hI : F.canonicalTopologicalData.IsSegmentHead (spehDiscreteResidueIntersection Δ Δ' a hlt) I)
    (hU : F.canonicalTopologicalData.IsSegmentHead (spehDiscreteResidueUnion Δ Δ' a) U)
    (hS : IsSpehBlock F ψ ν hn δ a S)
    {N : ℕ} (h : (spehDiscreteResidueIntersection Δ Δ' a hlt).degree +
      (spehDiscreteResidueUnion Δ Δ' a).degree + (a + 1) * n = N) :
    let c := s 0 + ((a : ℂ) + 1) / 2
    let B := spehDiscreteResidueOverlapShape _ _ _
      (spehDiscreteResidueIntersection Δ Δ' a hlt).degree_pos
      (spehDiscreteResidueUnion Δ Δ' a).degree_pos (Nat.mul_pos a.succ_pos hn) h
    let K : Blocks.{uF, max uF uV} F.canonicalTopologicalData B :=
      Fin.cases I (Fin.cases U (Fin.cases S finZeroElim))
    IsSpehDiscretePairResidueImage F ψ ν hn δ Δ Δ' a s B K
      ![c, c, c - (a : ℂ) / 2] := by
  exact Or.inr ⟨hlt, rfl, ⟨rfl, hI⟩, ⟨rfl, hU⟩, ⟨rfl, hS⟩, rfl, rfl, rfl⟩

/-- A shorter Speh block and equal cuspidal ranks give the required inducing data. -/
theorem exists_spehDiscretePairResidueImageData
    {n' : ℕ} (hΔ : Δ.degree = n) (hΔ' : Δ'.degree = n')
    (hRank : Δ'.rank = Δ.rank) (hle : a + 1 ≤ min Δ.length Δ'.length)
    (hS : IsSpehBlock F ψ ν hn δ a S) :
    ∃ (B : BlockShape (((a + 1) + 1) * n + (0 + 1) * n'))
      (K : Blocks.{uF, max uF uV} F.canonicalTopologicalData B) (u : Fin B.length → ℂ),
      IsSpehDiscretePairResidueImage F ψ ν hn δ Δ Δ' a s B K u := by
  have hsum : (n + n') + (a + 1) * n = ((a + 1) + 1) * n + (0 + 1) * n' := by
    simp only [Nat.zero_add, Nat.add_mul, one_mul]
    ac_rfl
  obtain ⟨U, hU, _⟩ := Classification.segmentSpecialConstituentExistence F F.canonicalTopologicalData
    (spehDiscreteResidueUnion Δ Δ' a)
  rcases hle.eq_or_lt with heq | hlt
  · have h := spehDiscreteResidueUnion_degree_of_boundary Δ Δ' a hRank heq.symm
    rw [hΔ, hΔ'] at h
    have htotal : (spehDiscreteResidueUnion Δ Δ' a).degree + (a + 1) * n =
        ((a + 1) + 1) * n + (0 + 1) * n' := by
      rw [h]
      exact hsum
    exact ⟨_, _, _, isSpehDiscretePairResidueImage_boundary
      F ψ ν hn δ Δ Δ' a s S heq.symm U hU hS htotal⟩
  · obtain ⟨I, hI, _⟩ := Classification.segmentSpecialConstituentExistence F F.canonicalTopologicalData
      (spehDiscreteResidueIntersection Δ Δ' a hlt)
    have h := spehDiscreteResidueDegrees_of_overlap Δ Δ' a hRank hlt
    rw [hΔ, hΔ'] at h
    have htotal : (spehDiscreteResidueIntersection Δ Δ' a hlt).degree +
        (spehDiscreteResidueUnion Δ Δ' a).degree + (a + 1) * n =
          ((a + 1) + 1) * n + (0 + 1) * n' := by
      rw [h]
      exact hsum
    exact ⟨_, _, _, isSpehDiscretePairResidueImage_overlap
      F ψ ν hn δ Δ Δ' a s S hlt I U hI hU hS htotal⟩

end Witnesses

end Langlands.NormalizedIntertwining
