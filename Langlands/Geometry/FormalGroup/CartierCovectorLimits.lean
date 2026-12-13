import Langlands.Geometry.FormalGroup.CartierSeriesWittSums
import Langlands.Algebra.FullWittCovectorOperators

/-! # Specializing families of full Witt covectors -/

noncomputable section
set_option autoImplicit false
namespace Langlands.DieudonneCovectors.CartierSeries

open WittCovector
universe u
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]

instance {R : Type u} [CommRing R] [CharP R p] : CharP (stable R) p :=
  charP_of_injective_algebraMap (R := R) (by
    intro a b h
    exact congrArg (fun x : stable R => x.val 0) h) p

/-- Convergence witnessed by a single full covector with coefficients over the
algebra of eventually constant sequences. -/
def Converges (s : ℕ → Full p (C p k)) (x : Full p (C p k)) : Prop :=
  ∃ y : Full p (Family p k), (∀ n, Full.map (evaluate p k n) y = s n) ∧
    Full.map (limit p k) y = x

namespace Converges
variable {s t : ℕ → Full p (C p k)} {x y : Full p (C p k)}

theorem eventually (hs : Converges s x) (j : ℕ) (q : ℚ) :
    ∃ N, ∀ n ≥ N, coeff ((s n).coeff j) q = coeff (x.coeff j) q := by
  obtain ⟨z, h, rfl⟩ := hs
  simp only [← h, Full.map_coeff]
  exact eventually_coeff _ _

theorem unique_of_shift (hs : Converges s x) (ht : Converges t y)
    (a b : ℕ) (h : ∀ n, s (n+a) = t (n+b)) : x = y := by
  apply Full.ext
  intro j
  apply ext
  intro q
  obtain ⟨i, hi⟩ := hs.eventually j q
  obtain ⟨l, hl⟩ := ht.eventually j q
  rw [← hi (i+l+a) (by omega), h, hl _ (by omega)]

theorem unique (hs : Converges s x) (ht : Converges s y) : x = y :=
  hs.unique_of_shift ht 0 0 fun _ => rfl

theorem add (hs : Converges s x) (ht : Converges t y) :
    Converges (fun n => s n + t n) (x+y) := by
  obtain ⟨z, hz, rfl⟩ := hs
  obtain ⟨w, hw, rfl⟩ := ht
  exact ⟨z+w, fun n => by rw [map_add, hz, hw], map_add _ _ _⟩

theorem smul (hs : Converges s x) (a : WittVector p k) :
    Converges (fun n => a • s n) (a • x) := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨a • z, fun n => by rw [map_smul, hz], map_smul _ _ _⟩

theorem frobenius (hs : Converges s x) :
    Converges (fun n => Full.frobenius (k := k) (s n)) (Full.frobenius (k := k) x) := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨Full.frobenius (k := k) z, fun n => by rw [Full.map_frobenius, hz],
    Full.map_frobenius _ _⟩

theorem verschiebung (hs : Converges s x) :
    Converges (fun n => Full.verschiebung (k := k) (s n)) (Full.verschiebung (k := k) x) := by
  obtain ⟨z, hz, rfl⟩ := hs
  exact ⟨Full.verschiebung (k := k) z, fun n => by rw [Full.map_verschiebung, hz],
    Full.map_verschiebung _ _⟩

end Converges

section Window
variable (k) {R : Type u} [CommRing R] [CharP R p] [Algebra k R]

/-- Truncate a Witt vector after coordinate `m` and reverse the indexing. -/
def reverseWindow (m : ℕ) : WittVector p R →+ Full p R where
  toFun x := Full.ofEventuallyZeroLinear
    (ofStage p k R m (WittVector.truncate (m+1) x))
  map_zero' := by rw [map_zero]; exact (map_zero (Full.ofEventuallyZeroLinear.comp
    (ofStage p k R m)))
  map_add' x y := by rw [map_add]; exact map_add (Full.ofEventuallyZeroLinear.comp
    (ofStage p k R m)) _ _

theorem reverseWindow_coeff (m : ℕ) (x : WittVector p R) (j : ℕ) :
    (reverseWindow k m x).coeff j = if j ≤ m then x.coeff (m-j) else 0 := by
  change (Full.ofEventuallyZeroLinear (ofStage p k R m (WittVector.truncate (m+1) x))).coeff j = _
  refine (coeff_ofStage p k R m (WittVector.truncate (m+1) x) j).trans ?_
  split
  · exact WittVector.coeff_truncate x _
  · rfl

theorem map_reverseWindow {S : Type u} [CommRing S] [CharP S p] [Algebra k S]
    (f : R →ₐ[k] S) (m : ℕ) (x : WittVector p R) :
    Full.map f (reverseWindow k m x) = reverseWindow k m (WittVector.map f.toRingHom x) := by
  apply Full.ext
  intro i
  rw [Full.map_coeff, reverseWindow_coeff, reverseWindow_coeff]
  split
  · rfl
  · exact map_zero _
end Window

/-- A common finite window and null coordinate families suffice to sum covectors. -/
theorem converges_partialSums (hw : WittSumsStatement p k) (s : ℕ → Full p (C p k))
    (m : ℕ) (hs : ∀ n j, m < j → (s n).coeff j = 0)
    (h : ∀ j, ∃ t : Family p k, limit p k t = 0 ∧ ∀ n, evaluate p k n t = (s n).coeff j) :
    ∃ x, Converges (fun n => ∑ i ∈ Finset.range n, s i) x := by
  choose t ht he using h
  let w := WittVector.mk p fun j => t (m-j)
  have h0 : WittVector.map (limit p k).toRingHom w = 0 := by
    ext1 j
    rw [WittVector.zero_coeff]
    exact ht _
  have hw' (n : ℕ) : reverseWindow k m (WittVector.map (evaluate p k n).toRingHom w) = s n := by
    apply Full.ext
    intro j
    rw [reverseWindow_coeff]
    split
    · rename_i hj
      change evaluate p k n (t (m-(m-j))) = _
      rw [Nat.sub_sub_self hj, he]
    · exact (hs n j (by omega)).symm
  obtain ⟨y, hy⟩ := hw w h0
  refine ⟨_, reverseWindow k m y, fun n => ?_, rfl⟩
  rw [map_reverseWindow, hy, map_sum]
  exact Finset.sum_congr rfl fun i _ => hw' i

end Langlands.DieudonneCovectors.CartierSeries
