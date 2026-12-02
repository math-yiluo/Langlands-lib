import Langlands.Covering.KazhdanPatterson.KPSegmentRelations

/-! # Multisegments of genuine cuspidal representations -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- A multisegment presented by a multiset of cuspidal segment presentations,
as in Kaplan, Lapid and Zou, §7.2. -/
abbrev KPMultisegment := Multiset (KPCuspidalSegment.{u, v} hn hA K H c D ε)

namespace KPMultisegment

variable {hn hA K H c D ε} (m m' : KPMultisegment.{u, v} hn hA K H c D ε)

/-- The sum of the degrees of the segments, counted with their multiplicities. -/
def degree : ℕ := (m.map fun Δ => Δ.val.degree).sum

/-- Equality of the underlying multisegments as multisets of sets of
isomorphism classes. -/
def SameSegments : Prop :=
  m.map (fun Δ => Δ.val.support) = m'.map (fun Δ => Δ.val.support)

/-- Weak equivalence (Kaplan, Lapid and Zou, §7.2). The occurrences can be
matched in pairs of weakly equivalent segments. -/
def IsWeaklyEquivalent : Prop := Multiset.Rel KPCuspidalSegment.IsWeaklyEquivalent m m'

end KPMultisegment

/-- An enumeration of segment presentations with their total degree. -/
structure KPMultisegmentOrdering (r : ℕ) where
  /-- The number of segment occurrences. -/
  length : ℕ
  /-- The segment in each position of the enumeration. -/
  segments : Fin length → KPCuspidalSegment.{u, v} hn hA K H c D ε
  /-- The total degree of the segments. -/
  degree_sum : ∑ i, (segments i).val.degree = r

namespace KPMultisegmentOrdering

variable {hn hA K H c D ε} {r : ℕ} (d : KPMultisegmentOrdering.{u, v} hn hA K H c D ε r)

/-- The unordered multiset of the enumerated presentations. -/
def multisegment : KPMultisegment.{u, v} hn hA K H c D ε := ↑(List.ofFn d.segments)

@[simp]
theorem multisegment_degree : d.multisegment.degree = r := by
  rw [KPMultisegment.degree, multisegment, Multiset.map_coe, Multiset.sum_coe,
    List.map_ofFn, List.sum_ofFn]
  exact d.degree_sum

/-- The condition on an enumeration in Kaplan, Lapid and Zou, Theorem 7.5. -/
def IsPrecedenceOrdered : Prop :=
  ∀ i j : Fin d.length, i < j → ¬ KPCuspidalSegment.WeaklyPrecedes (d.segments i) (d.segments j)

/-- The shape whose blocks are the degrees of the segments in order. -/
def shape : BlockShape r where
  length := d.length
  size i := (d.segments i).val.degree
  positive i := (d.segments i).val.degree_pos
  sum_eq := d.degree_sum

/-- Number the positions in the concatenation of the ascending segments. -/
def cuspidalIndex :
    Fin (∑ i, (d.segments i).val.length) ≃ ((i : Fin d.length) × Fin (d.segments i).val.length) :=
  finSigmaFinEquiv.symm

/-- The shape obtained by refining each segment degree into its cuspidal ranks,
in segment order and then in ascending position order. -/
def cuspidalShape : BlockShape r where
  length := ∑ i, (d.segments i).val.length
  size j := (d.segments (d.cuspidalIndex j).1).val.rank
  positive j := (d.segments (d.cuspidalIndex j).1).val.rank_pos
  sum_eq := by
    calc
      _ = ∑ j : (i : Fin d.length) × Fin (d.segments i).val.length,
          (d.segments j.1).val.rank :=
        Equiv.sum_comp d.cuspidalIndex (fun j => (d.segments j.1).val.rank)
      _ = ∑ i, ∑ _j : Fin (d.segments i).val.length, (d.segments i).val.rank :=
        Fintype.sum_sigma _
      _ = r := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact d.degree_sum

theorem cuspidalShape_length_pos (h : 0 < d.length) : 0 < d.cuspidalShape.length :=
  Nat.zero_lt_of_lt (d.cuspidalIndex.symm ⟨⟨0, h⟩, ⟨0, (d.segments ⟨0, h⟩).val.length_pos⟩⟩).isLt

/-- The concatenated family of cuspidal twists, for applying the central
character compatibility condition to the refined shape. -/
def cuspidalFactors (j : Fin d.cuspidalShape.length) :
    let s := d.cuspidalShape.size j
    let σ := (K s).pointwiseMul (determinantTwist H c)
    letI := (D s).topology
    GenuineSmoothRep.{u, u, v} (inl σ) ε :=
  (d.segments (d.cuspidalIndex j).1).val.member (d.cuspidalIndex j).2

end KPMultisegmentOrdering

end Langlands.KazhdanPatterson
