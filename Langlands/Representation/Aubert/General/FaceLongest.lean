import Langlands.Representation.Aubert.General.CorrectedGradedContraction
import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Group.RelativeWeylAssociatedSubsetProof
import Langlands.Group.RelativeWeylLongestProof
import Langlands.Group.RelativeWeylSolomonProof

/-! # Nesting of the cells attached to the longest representatives -/

namespace Langlands.Group.RelativeWeylIndexing

universe u v
variable {B : Type u} {W : Type v} [Group W] {C : CoxeterMatrix B}
  (cs : CoxeterSystem C W) [Fintype W]

/-- The longest element lies in the left parabolic coset of the longest
minimal representative. -/
theorem longestRep_mul_longest_inv_mem (I : Finset B) {w : W}
    (hw : ∀ y, cs.length y ≤ cs.length w) :
    longestRep cs I * w⁻¹ ∈ standardSubgroup cs I := by
  obtain ⟨z, ⟨a, ha, b, hb, hz⟩, hmin⟩ := exists_minimal_in_doubleCoset cs I ∅ w
  have hb1 : b = 1 := by simpa using hb
  rw [hb1, mul_one] at hz
  have ha' := (standardSubgroup cs I).inv_mem ha
  have hlen {x : W} (hx : IsMinimal cs I ∅ x) :
      cs.length (a⁻¹ * x) = cs.length a⁻¹ + cs.length x := by
    apply length_mul_of_left_minimal cs _ ha'
    intro y hy
    simpa using hx y hy 1 (standardSubgroup cs ∅).one_mem
  have he : z = longestRep cs I := by
    apply longestRepresentativeUnique_proof cs I z ((mem_minimalReps cs I ∅ z).mpr hmin)
    intro x hx
    have hle := hw (a⁻¹ * x)
    have h := hlen hmin
    rw [hz, inv_mul_cancel_left] at h
    rw [hlen ((mem_minimalReps cs I ∅ x).mp hx)] at hle
    rw [hz]
    omega
  rw [← he, hz, mul_inv_cancel_right]
  exact ha

/-- Refinement of the parabolic changes the longest representative by a
factor in the coarse Weyl subgroup. -/
theorem longestRep_mul_inv_mem_of_subset {I K : Finset B} (h : I ⊆ K) :
    longestRep cs K * (longestRep cs I)⁻¹ ∈ standardSubgroup cs K := by
  obtain ⟨w, -, hw⟩ := Finset.univ.exists_max_image cs.length Finset.univ_nonempty
  have hw' : ∀ y, cs.length y ≤ cs.length w := fun y => hw y (Finset.mem_univ _)
  have hI := standardSubgroup_mono cs h (longestRep_mul_longest_inv_mem cs I hw')
  have hK := longestRep_mul_longest_inv_mem cs K hw'
  simpa [mul_assoc] using (standardSubgroup cs K).mul_mem hK ((standardSubgroup cs K).inv_mem hI)

/-- Associated label sets respect refinement. -/
theorem associatedSubset_mono [Fintype B] : Monotone (associatedSubset cs) := by
  intro I K h i hi
  have hW := simple_mem_standardSubgroup cs hi
  apply mem_of_simple_mem_standardSubgroup cs
  rw [(associatedSubsetLaws_proof cs I).2.2] at hW
  rw [(associatedSubsetLaws_proof cs K).2.2]
  obtain ⟨x, hx, he⟩ := hW
  let a := longestRep cs K * (longestRep cs I)⁻¹
  have ha : a ∈ standardSubgroup cs K := longestRep_mul_inv_mem_of_subset cs h
  refine ⟨a * x * a⁻¹, (standardSubgroup cs K).mul_mem
    ((standardSubgroup cs K).mul_mem ha (standardSubgroup_mono cs h hx))
    ((standardSubgroup cs K).inv_mem ha), ?_⟩
  rw [← he]
  change (longestRep cs K)⁻¹ * (a * x * a⁻¹) * ((longestRep cs K)⁻¹)⁻¹ =
    (longestRep cs I)⁻¹ * x * ((longestRep cs I)⁻¹)⁻¹
  dsimp [a]
  group

variable {G : Type v} [Group G] {T : Subgroup G} (M : Finset B → Subgroup G)
  (actual : ActualCoxeterSystem T C) [Fintype (RelativeWeyl.Weyl T)]

/-- Choose the finer lift so that its discrepancy with a prescribed coarse
lift is a point of the coarse Levi. -/
theorem exists_nested_longestLift (hM : actualLeviWeylIdentification T M actual)
    {I K : Finset B} (h : I ⊆ K) (n : RelativeWeyl.normalizer T)
    (hn : QuotientGroup.mk n = longestRep actual K) :
    ∃ m : RelativeWeyl.normalizer T, QuotientGroup.mk m = longestRep actual I ∧
      (n : G) * (m : G)⁻¹ ∈ M K := by
  have hx := longestRep_mul_inv_mem_of_subset actual h
  rw [← hM K, mem_inclusion_range_iff] at hx
  obtain ⟨a, ha, ha'⟩ := hx
  refine ⟨a⁻¹ * n, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ha', hn]
    group
  · change (n : G) * ((a : G)⁻¹ * (n : G))⁻¹ ∈ M K
    simpa [mul_assoc] using ha

/-- A finer lift with its Weyl image and its compatibility with the prescribed
coarse lift. -/
noncomputable def nestedLongestLift (hM : actualLeviWeylIdentification T M actual)
    {I K : Finset B} (h : I ⊆ K) (n : RelativeWeyl.normalizer T)
    (hn : QuotientGroup.mk n = longestRep actual K) :
    {m : RelativeWeyl.normalizer T // QuotientGroup.mk m = longestRep actual I ∧
      (n : G) * (m : G)⁻¹ ∈ M K} :=
  let hm := exists_nested_longestLift M actual hM h n hn
  ⟨hm.choose, hm.choose_spec⟩

end Langlands.Group.RelativeWeylIndexing

namespace Langlands.Aubert.General.FaceStage
open Langlands.Group Langlands.Group.RelativeWeylIndexing

/-- The surviving double coset for an inner index translates into the coarse
open cell. Here the parabolics are indexed by retained roots. -/
theorem nestedCell_subset {B G : Type*} [Group G] [Fintype B] {T : Subgroup G}
    {C : CoxeterMatrix B} (cs : ActualCoxeterSystem T C) [Fintype (RelativeWeyl.Weyl T)]
    (P : Finset B → Subgroup G) (hP : Monotone P) {M U Q : Subgroup G}
    {I K : Finset B} (h : I ⊆ K) (d : IsSemidirectDecomposition (P K) M U) (hM : M ≤ Q)
    (n m : G) (hQ : ∀ x : G, x ∈ P (associatedSubset cs K) ↔ n * x * n⁻¹ ∈ Q)
    (hm : n * m⁻¹ ∈ M) {g : G}
    (hg : ∃ p ∈ P (associatedSubset cs I), ∃ q ∈ P I, g = p * m⁻¹ * q) :
    ∃ p ∈ Q, ∃ u ∈ U, n * g = p * u := by
  obtain ⟨p, hp, q, hq, rfl⟩ := hg
  have hp' := (hQ p).mp (hP (associatedSubset_mono cs h) hp)
  let y : P K := ⟨q, hP h hq⟩
  refine ⟨_, Q.mul_mem (Q.mul_mem hp' (hM hm)) (hM (d.projection y).property),
    _, d.projection_inv_mul_mem y, ?_⟩
  change n * (p * m⁻¹ * q) = _ * ((d.projection y : G)⁻¹ * q)
  group

end Langlands.Aubert.General.FaceStage
