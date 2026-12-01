import Langlands.AllFieldBZ.Representation.Classification.SegmentFullJacquetAssembly
import Langlands.AllFieldBZ.Representation.Parabolic.OrderedProductRegroupingProof
import Langlands.Representation.Classification.SegmentSocleJacquetReduction

/-! Ordered induction in stages for consecutive segment subsegments. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

namespace Langlands.AllFieldBZ.Classification.DivisibleBlockSegmentJacquet

open Langlands.GeneralLinear Langlands.Geometric CategoryTheory
open Langlands.Classification.SegmentSocleJacquetReduction
  (uniformRefinement eq_uniform_of_size_eq twistIsoOfEq)
open Langlands.AllFieldBZ.Classification.SegmentFullJacquet (twistedFactor)
open LocalFieldPackage.TopologicalData

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

section Shapes

variable {m r : ℕ} (hr : 0 < r) (C : BlockShape (m * r))
  (hdiv : ∀ i, r ∣ C.size i)

include hdiv in
private theorem size_eq_count_mul (i : Fin C.length) : C.size i = C.size i / r * r :=
  (Nat.div_mul_cancel (hdiv i)).symm

include hdiv in
private theorem count_pos (i : Fin C.length) : 0 < C.size i / r := by
  have h := C.positive i
  rw [size_eq_count_mul C hdiv i] at h
  exact Nat.pos_of_ne_zero (by
    intro hz
    rw [hz, zero_mul] at h
    exact (Nat.lt_irrefl 0) h)

private abbrev divisibleRefinement : BlockRefinement C :=
  uniformRefinement hr C (fun i => C.size i / r) (size_eq_count_mul C hdiv)

private theorem flatten_divisibleRefinement :
    C.flatten (divisibleRefinement hr C hdiv) = BlockShape.uniform m r hr :=
  eq_uniform_of_size_eq hr _ (fun _ => rfl)

private def blockStart (i : Fin C.length) : ℕ :=
  ∑ j : Fin C.length with j < i, C.size j / r

private theorem flattenBlockEquiv_val (i : Fin C.length)
    (j : Fin (C.size i / r)) :
    (C.flattenBlockEquiv (divisibleRefinement hr C hdiv) ⟨i, j⟩).val =
      blockStart C i + j := by
  let S := divisibleRefinement hr C hdiv
  have h := finSigmaFinEquiv_apply (n := fun i => (S i).length) ⟨i, j⟩
  change _ = (∑ a : Fin i.val, C.size (Fin.castLE i.isLt.le a) / r) + j at h
  rw [show (C.flattenBlockEquiv S ⟨i, j⟩).val =
      (finSigmaFinEquiv ⟨i, j⟩ : Fin (∑ a, (S a).length)).val from rfl, h]
  unfold blockStart
  congr 1
  refine (Finset.sum_bij (fun a _ => Fin.castLE i.isLt.le a) ?_ ?_ ?_ ?_)
  · intro a _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩
  · intro a _ b _ hab
    exact Fin.ext (congrArg (fun t : Fin C.length => t.val) hab)
  · intro b hb
    exact ⟨⟨b.val, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩
  · intro a _
    rfl

include hr hdiv in
private theorem blockStart_add_count_le (i : Fin C.length) :
    blockStart C i + C.size i / r ≤ m := by
  let j : Fin (C.size i / r) := ⟨C.size i / r - 1, by have := count_pos C hdiv i; omega⟩
  have h := (C.flattenBlockEquiv (divisibleRefinement hr C hdiv) ⟨i, j⟩).isLt
  rw [flattenBlockEquiv_val hr C hdiv i j, flatten_divisibleRefinement hr C hdiv] at h
  change blockStart C i + (C.size i / r - 1) < m at h
  omega

end Shapes

def orderedSegmentInduced (decreasing : Bool) (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank)) :
    letI := T.topology
    SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier) :=
  if decreasing then T.segmentInducedDown Δ A else T.segmentInduced Δ A

private def orderExponent (decreasing : Bool) (m i : ℕ) : ℕ :=
  if decreasing then m - 1 - i else i

def subsegmentStart {m r : ℕ} (decreasing : Bool) (C : BlockShape (m * r))
    (i : Fin C.length) : ℕ :=
  if decreasing then m - blockStart C i - C.size i / r else blockStart C i

private theorem orderExponent_block {m r : ℕ} (decreasing : Bool) (hr : 0 < r)
    (C : BlockShape (m * r)) (hdiv : ∀ i, r ∣ C.size i) (i : Fin C.length)
    (j : Fin (C.size i / r)) :
    orderExponent decreasing m (blockStart C i + j) =
      subsegmentStart decreasing C i + orderExponent decreasing (C.size i / r) j := by
  have h := blockStart_add_count_le hr C hdiv i
  have := j.isLt
  cases decreasing with
  | false => rfl
  | true =>
    simp only [orderExponent, subsegmentStart, ite_true]
    omega

private def twistedFactorTwiceIso {r : ℕ}
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := r))
    (a b : ℝ) :
    letI := T.topology
    (twistedFactor T (twistedFactor T A a) b).obj ≅ (twistedFactor T A (b + a)).obj := by
  let := T.topology
  let χ := T.determinantPowerCharacter r b
  let η := T.determinantPowerCharacter r a
  have h : IsOpen ((χ * η).ker : Set (GeneralLinear r F.Carrier)) := by
    change IsOpen ((T.determinantPowerCharacter r b * T.determinantPowerCharacter r a).ker :
      Set (GeneralLinear r F.Carrier))
    rw [← realPowerCharacter_add]
    exact T.isOpen_ker_determinantPowerCharacter r (b + a)
  exact SmoothRep.twistTwistIso χ η (T.isOpen_ker_determinantPowerCharacter r b)
    (T.isOpen_ker_determinantPowerCharacter r a) h A.obj ≪≫
      twistIsoOfEq (realPowerCharacter_add _ b a).symm h
        (T.isOpen_ker_determinantPowerCharacter r (b + a)) A.obj

private abbrev orderedFactors (decreasing : Bool) (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank)) :
    letI := T.topology
    Fin Δ.length → SmoothRep.{0,uF,uV} ℂ (GeneralLinear Δ.rank F.Carrier) :=
  fun i => (twistedFactor T A (orderExponent decreasing Δ.length i : ℝ)).obj

private theorem orderedSegmentInduced_eq (decreasing : Bool) (Δ : Segment.{uV, uF} T)
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank)) :
    letI := T.topology
    orderedSegmentInduced T decreasing Δ A =
      (T.normalizedProductInductionFunctor (BlockShape.uniform Δ.length Δ.rank Δ.rank_pos)).obj
        (orderedFactors T decreasing Δ A) := by
  let := T.topology
  cases decreasing with
  | false => rfl
  | true =>
    change _ = (T.normalizedProductInductionFunctor
      (BlockShape.uniform Δ.length Δ.rank Δ.rank_pos)).obj
        (fun i => (twistedFactor T A ((Δ.length - 1 - i.val : ℕ) : ℝ)).obj)
    unfold orderedSegmentInduced
    change (T.normalizedProductInductionFunctor
      (BlockShape.uniform Δ.length Δ.rank Δ.rank_pos)).obj
        (fun i => (twistedFactor T A ((i.rev.val : ℕ) : ℝ)).obj) = _
    simp only [Fin.val_rev, BlockShape.uniform_length, Nat.sub_sub, Nat.add_comm]

private theorem flatInduced_iso_uniform {m r : ℕ} (hr : 0 < r) (B : BlockShape (m * r))
    (hB : B = BlockShape.uniform m r hr)
    (σ : letI := T.topology; ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (B.size i) F.Carrier))
    (τ : letI := T.topology; Fin m → SmoothRep.{0,uF,uV} ℂ (GeneralLinear r F.Carrier))
    (compat : letI := T.topology
      ∀ i j, i.val = j.val → HEq (σ i) (τ j)) :
    letI := T.topology
    Nonempty ((T.normalizedProductInductionFunctor B).obj σ ≅
      (T.normalizedProductInductionFunctor (BlockShape.uniform m r hr)).obj τ) := by
  let := T.topology
  subst B
  exact ⟨(T.normalizedProductInductionFunctor _).mapIso
    (Pi.isoMk fun i => eqToIso (eq_of_heq (compat i i rfl)))⟩

private theorem induced_rankCast_eq {a b : ℕ} (D : BlockShape a) (h : a = b)
    (σ : letI := T.topology; ∀ i, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (D.size i) F.Carrier)) :
    letI := T.topology
    (T.normalizedProductInductionFunctor (D.rankCast h)).obj σ =
      (h ▸ (T.normalizedProductInductionFunctor D).obj σ) := by
  let := T.topology
  subst b
  rfl

section Subsegments

variable (decreasing : Bool) (Δ : Segment.{uV, uF} T) (C : BlockShape Δ.degree)
  (hdiv : ∀ i, Δ.rank ∣ C.size i)

/-- The contiguous subsegment occupying one coarse block in the chosen order. -/
def subsegment (i : Fin C.length) : Segment.{uV, uF} T where
  base := Δ.member (subsegmentStart decreasing C i)
  length := C.size i / Δ.rank
  length_pos := count_pos C hdiv i

theorem subsegment_degree (i : Fin C.length) :
    (subsegment T decreasing Δ C hdiv i).degree = C.size i :=
  (size_eq_count_mul C hdiv i).symm

abbrev subsegmentRepresentative
    (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank))
    (i : Fin C.length) :
    letI := T.topology
    SupercuspidalRep.{uF,uV} (F := F.Carrier)
      (n := (subsegment T decreasing Δ C hdiv i).rank) :=
  twistedFactor T A (subsegmentStart decreasing C i : ℝ)

theorem subsegmentRepresentative_isRepresentedBy
    {A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank)}
    (hA : Δ.base.IsRepresentedBy A) (i : Fin C.length) :
    (subsegment T decreasing Δ C hdiv i).base.IsRepresentedBy
      (subsegmentRepresentative T decreasing Δ C hdiv A i) :=
  congrArg (T.supercuspidalClassRealPowerTwist Δ.rank (subsegmentStart decreasing C i : ℝ)) hA

variable (A : letI := T.topology; SupercuspidalRep.{uF,uV} (F := F.Carrier) (n := Δ.rank))

/-- Induction in stages identifies the ordered product with the product of its
contiguous subsegment inductions. -/
theorem nonempty_segmentInduced_iso_subsegments :
    letI := T.topology
    Nonempty (orderedSegmentInduced T decreasing Δ A ≅
      (T.normalizedProductInductionFunctor.{uF,max uF uV} C).obj (fun i =>
        subsegment_degree T decreasing Δ C hdiv i ▸
          orderedSegmentInduced T decreasing (subsegment T decreasing Δ C hdiv i)
            (subsegmentRepresentative T decreasing Δ C hdiv A i))) := by
  let := T.topology
  let S := divisibleRefinement Δ.rank_pos C hdiv
  let B := C.flatten S
  let e := C.flattenBlockEquiv S
  let h (a : (i : Fin C.length) × Fin (S i).length) : (S a.1).size a.2 = B.size (e a) :=
    (C.flatten_size_flattenBlockEquiv S a).symm
  let σ : ∀ a, SmoothRep.{0,uF,uV} ℂ (GeneralLinear (B.size a) F.Carrier) :=
    fun a => (twistedFactor T A (orderExponent decreasing Δ.length a.val : ℝ)).obj
  obtain ⟨ereg⟩ := AllFieldBZ.Parabolic.orderedProductRegrouping.{uF,uV}
    F T Δ.degree B C S e h (fun i j x => C.index_index_eq_flatten S ⟨i, j⟩ x) σ
  obtain ⟨eflat⟩ := flatInduced_iso_uniform T Δ.rank_pos B
    (flatten_divisibleRefinement Δ.rank_pos C hdiv) σ (orderedFactors T decreasing Δ A)
    (fun _ _ hij => heq_of_eq (congrArg (fun a : ℕ =>
      (twistedFactor T A (orderExponent decreasing Δ.length a : ℝ)).obj) hij))
  rw [orderedSegmentInduced_eq]
  refine ⟨eflat.symm ≪≫ ereg ≪≫ (T.normalizedProductInductionFunctor C).mapIso
    (Pi.isoMk fun i => ?_)⟩
  let Γ := subsegment T decreasing Δ C hdiv i
  let AΓ := subsegmentRepresentative T decreasing Δ C hdiv A i
  let hdeg := subsegment_degree T decreasing Δ C hdiv i
  let U := BlockShape.uniform Γ.length Γ.rank Γ.rank_pos
  let τ : ∀ j : Fin (S i).length,
      SmoothRep.{0,uF,uV} ℂ (GeneralLinear ((S i).size j) F.Carrier) :=
    fun j => (h ⟨i, j⟩).symm ▸ σ (e ⟨i, j⟩)
  have hτ (j : Fin (S i).length) : τ j = σ (e ⟨i,j⟩) := rfl
  have hslot : ∀ j : Fin Γ.length, τ j ≅ orderedFactors T decreasing Γ AΓ j := by
    intro j
    let b := subsegmentStart decreasing C i
    let l := orderExponent decreasing Γ.length j.val
    have hexp : (orderExponent decreasing Δ.length (e ⟨i,j⟩).val : ℝ) =
        (l : ℝ) + (b : ℝ) := by
      rw [flattenBlockEquiv_val Δ.rank_pos C hdiv i j,
        orderExponent_block decreasing Δ.rank_pos C hdiv i j]
      exact_mod_cast (Nat.add_comm b l)
    exact eqToIso (hτ j) ≪≫ eqToIso (congrArg (fun s : ℝ => (twistedFactor T A s).obj) hexp) ≪≫
      (twistedFactorTwiceIso T A (b : ℝ) (l : ℝ)).symm
  have hsource : (T.normalizedProductInductionFunctor (S i)).obj τ =
      (T.normalizedProductInductionFunctor (U.rankCast hdeg)).obj τ := rfl
  have htarget :
      (T.normalizedProductInductionFunctor (U.rankCast hdeg)).obj
          (orderedFactors T decreasing Γ AΓ) =
        (hdeg ▸ orderedSegmentInduced T decreasing Γ AΓ) := by
    rw [induced_rankCast_eq, orderedSegmentInduced_eq]
  exact eqToIso hsource ≪≫
    (T.normalizedProductInductionFunctor _).mapIso (Pi.isoMk hslot) ≪≫ eqToIso htarget

end Subsegments

end Langlands.AllFieldBZ.Classification.DivisibleBlockSegmentJacquet
