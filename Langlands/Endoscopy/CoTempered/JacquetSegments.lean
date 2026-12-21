import Langlands.Endoscopy.CoTempered.InitialFamilyPresents
import Langlands.Endoscopy.CoTempered.JacquetExpansion
import Langlands.Endoscopy.ECR.NegativeHalfSegment

/-! # The standard segments and their two ordinary labels in a Jacquet step -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.JacquetSegments
open Langlands.Endoscopy.Classification ECR JacquetGamma
open scoped Classical
universe l w g r
variable {Λ : Type l} {W : Type w}

/-- Positive segment from `(d-1)/2` through `(d-1)/2 + j`. -/
abbrev seg (ρ : Λ) (d : ℕ) := NegativePacking.interval ρ ((d : ℤ) - 1)

/-- If the order at `d` is `k > 0` and each of the next `s` orders is one,
there are `k - 1` short segments and one segment of length `s + 1`. -/
def removed (ρ : Λ) (d k s : ℕ) : HalfMultisegment Λ :=
  Multiset.replicate (k-1) (seg ρ d 0) + {seg ρ d s}

/-- The corresponding ordinary blocks, including the reflected blocks. -/
def pairs (b : W) (d k s : ℕ) : Multiset (W × ℤ × ℕ) :=
  (k-1) • twists b ((d : ℤ)-1) 1 + twists b ((d : ℤ)-1+s) (s+1)

/-- Label of the positive segment in the family of twisted Deligne blocks. -/
def label (b : W) (a : HalfSegment Λ) : W × ℤ × ℕ+ := (b,a.mid,a.len)

/-- Label of its conjugate dual when the Weil class is conjugate self-dual. -/
def reflected (b : W) (a : HalfSegment Λ) : W × ℤ × ℕ+ := (b,-a.mid,a.len)

variable {ρ : Λ} {d k s : ℕ} {m m' : HalfMultisegment Λ}

theorem segments {T : Type*} {τ τ' : T} {ord : ℕ → ℕ}
    (H : NegativeStringResult (seg ρ d) s ord m m' τ τ') (h0 : ord 0 = k)
    (hs : ∀ i, 0 < i → i ≤ s → ord i = 1) : m = m' + removed ρ d k s := by
  rw [H.one_after_first hs, h0]
  rfl

theorem hnt (h : m = m' + removed ρ d k s) (δ : Λ) (a b : ℕ+) :
    m.hnt δ a b = (m'.hnt δ a b) + removed ρ d k s := by
  rw [h, HalfMultisegment.hnt, HalfMultisegment.hnt, add_right_comm]

theorem opposite (S : StandardModules.{g,r,l} Λ) (h : m = m' + removed ρ d k s)
    (δ : Λ) (a b : ℕ+) :
    S.opposite (m.hnt δ a b) = S.opposite (m'.hnt δ a b) +
      S.opposite (removed ρ d k s) := by
  rw [hnt h]
  exact Multiset.map_add _ _ _

theorem removed_zero (ρ : Λ) (d k : ℕ) (hk : 0 < k) :
    removed ρ d k 0 = Multiset.replicate k (seg ρ d 0) := by
  rw [removed, ← Multiset.replicate_one, ← Multiset.replicate_add, Nat.sub_add_cancel hk]

private theorem copies {α : Type*} (n : ℕ) (x : α) :
    Multiset.replicate n x = n • ({x} : Multiset α) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Multiset.replicate_succ, ih, succ_nsmul, add_comm, Multiset.singleton_add]

theorem labels (ρ : Λ) (b : W) (d k s : ℕ) :
    ((removed ρ d k s).map (label b) + (removed ρ d k s).map (reflected b)).map initialLabel =
      pairs b d k s := by
  simp only [removed, Multiset.map_add, Multiset.map_replicate, Multiset.map_singleton]
  simp only [initialLabel, label, reflected, seg, NegativePacking.interval, Nat.cast_zero, add_zero,
    copies, pairs, twists, smul_add]
  exact add_add_add_comm _ _ _ _

theorem pairs_zero (b : W) (d k : ℕ) (hk : 0 < k) :
    pairs b d k 0 = k • twists b ((d : ℤ)-1) 1 := by
  rw [pairs, Nat.cast_zero, add_zero, ← succ_nsmul, Nat.sub_add_cancel hk]

theorem pairsA [DecidableEq W] {φ : Multiset (W × ℕ)} {p : W → ℕ → ℂ}
    (C : StarChain φ p) : pairs C.ρ C.d C.m ((C.t-C.d)/2) = extendA C 0 := by
  simp only [pairs, extendA, zero_add]

end Langlands.Endoscopy.CoTempered.JacquetSegments
