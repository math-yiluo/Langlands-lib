import Langlands.Endoscopy.ECR.SegmentPieces
import Langlands.Representation.Classification.SegmentFullJacquetAdjunction
import Langlands.Representation.Classification.SegmentHeadSupportGeneric
import Langlands.Representation.Aubert.CutTransitionMaps
import Langlands.Representation.CuspidalSupport.StandardJacquetComparisonProof
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups
import Langlands.Representation.Classification.SupercuspidalInductionTransports

/-! # Nonvanishing for all ordered Jacquet modules of segment quotients -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear
universe v w

/-- The full shape of constant block size, transported to a specified total rank. -/
def uniformShape {n : ℕ} (a r : ℕ) (hr : 0 < r) (h : a * r = n) : BlockShape n :=
  h ▸ BlockShape.uniform a r hr

theorem cuts_subset_uniform {n a r : ℕ} (hr : 0 < r) (h : a * r = n)
    (B : BlockShape n) (hd : ∀ i, r ∣ B.size i) : B.cuts ⊆ (uniformShape a r hr h).cuts := by
  subst n
  intro i hi
  rw [BlockShape.mem_cuts_iff, Composition.boundaries, Finset.mem_map] at hi ⊢
  simp only [Finset.mem_univ, true_and, Fin.ext_iff] at hi ⊢
  obtain ⟨j,hj⟩ := hi
  change ((List.ofFn B.size).take j.val).sum = i.val + 1 at hj
  have hdv : r ∣ i.val + 1 := by
    rw [← hj,List.sum_take_ofFn]
    exact Finset.dvd_sum fun l _ => hd l
  obtain ⟨b,hb⟩ := hdv
  have hle : b ≤ a := Nat.le_of_mul_le_mul_left
    (by rw [← hb,Nat.mul_comm r a]; omega) hr
  refine ⟨⟨b,Nat.lt_succ_of_le ?_⟩,?_⟩
  · change b ≤ (List.ofFn (fun _ : Fin a => r)).length
    rwa [List.length_ofFn]
  · change ((List.ofFn (fun _ : Fin a => r)).take b).sum = i.val + 1
    simp [List.ofFn_const,List.take_replicate,hle,hb,Nat.mul_comm]

namespace SegmentModel
variable {n d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} {D : E.TopologicalData}
    {A : letI := D.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier)}
    (J : SegmentModel.{v,w} D A)

/-- Nonvanishing at the full cuspidal shape by second adjointness. -/
theorem full_nontrivial : letI := D.topology
    Nontrivial ((uniformShape J.seg.length J.seg.rank J.seg.rank_pos J.degree).JacquetModule
      A.representation) := by
  let := D.topology
  obtain ⟨Δ,rfl,ρ,_,hi,q,hq⟩ := J
  have : Nontrivial A := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hi
  have hn : q ≠ 0 := by
    obtain ⟨w,hw⟩ := exists_ne (0 : A)
    obtain ⟨v,rfl⟩ := hq w
    exact fun h => hw (by rw [h]; rfl)
  obtain ⟨g,hg⟩ := SegmentFullJacquet.exists_reversedTensor_to_jacquet_ne_zero E D
    Δ.length_pos Δ.rank_pos ρ.obj ρ.property.2.1 A q hq hn
  apply not_subsingleton_iff_nontrivial.mp
  intro hz
  exact hg (by ext; exact hz.elim _ _)

/-- An ordered Jacquet module survives exactly when each block can be divided into
whole cuspidal blocks. -/
theorem ordered_nontrivial_iff (B : BlockShape n) : letI := D.topology
    Nontrivial (B.JacquetModule A.representation) ↔ ∀ i, J.seg.rank ∣ B.size i := by
  let := D.topology
  constructor
  · intro hn
    exact (Or.resolve_left (J.ordered B) (not_subsingleton_iff_nontrivial.mpr hn)).2
  · intro hd
    have h := cuts_subset_uniform J.seg.rank_pos J.degree B hd
    have hp := Aubert.Transition.quotient_surjective A.representation
      (Aubert.unipotentSubgroup_le_of_cuts_subset h)
    have := J.full_nontrivial
    exact hp.nontrivial
/-- Supercuspidality singles out the one-member segments even for an input given
only as an irreducible quotient. -/
theorem supercuspidal_iff : letI := D.topology
    IsSupercuspidal A.representation ↔ J.seg.length = 1 := by
  let := D.topology
  constructor
  · intro hsc
    let B := uniformShape J.seg.length J.seg.rank J.seg.rank_pos J.degree
    have htop : B.parabolic E.Carrier = ⊤ := by
      by_contra hproper
      have hz := ((CuspidalSupport.standardJacquetSupercuspidalityClause D n
        A.obj A.representation).mp hsc).2 B hproper
      exact not_subsingleton_iff_nontrivial.mpr J.full_nontrivial hz
    have h := CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top B htop
    have he : B.length = J.seg.length := by
      unfold B
      obtain ⟨Δ,rfl,_⟩ := J
      rfl
    rw [he] at h
    have hp := J.seg.length_pos
    by_contra hn
    have hc := h.elim ⟨0,hp⟩ ⟨1,by omega⟩
    exact Nat.zero_ne_one (congrArg Fin.val hc)
  · obtain ⟨Δ,rfl,hq⟩ := J
    exact fun h => (hq.supercuspidal_of_length_one D h).2


variable {U : letI := D.topology; SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    (L : SegmentModel.{v,w} D U) (hd : 0 < d)

theorem symmetric_nontrivial_iff : letI := D.topology
    Nontrivial (jacquet hd D U) ↔ L.seg.rank ∣ d ∧ L.seg.rank ∣ m := by
  let := D.topology
  change Nontrivial ((blocks hd m).JacquetModule U.representation) ↔ _
  rw [L.ordered_nontrivial_iff]
  cases m with
  | zero =>
    refine ⟨fun h => ⟨h 0,dvd_zero _⟩,fun h i => ?_⟩
    change Fin 2 at i
    fin_cases i <;> exact h.1
  | succ m =>
    refine ⟨fun h => ⟨h 0,h 1⟩,fun h i => ?_⟩
    change Fin 3 at i
    fin_cases i
    · exact h.1
    · exact h.2
    · exact h.1

end SegmentModel
end Langlands.Endoscopy.ECR.SymmetricBlocks
