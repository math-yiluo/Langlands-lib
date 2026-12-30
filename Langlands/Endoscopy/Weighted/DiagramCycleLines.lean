import Langlands.Endoscopy.Weighted.DiagramCycleRaise
import Langlands.Endoscopy.Weighted.FacetSubsystemClosed
import Langlands.Ngo.Local.PinnedCentrePoints

/-! # Raising operators on the root lines of a split pinning -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramRootCycle
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo.Local
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 10000

variable {K : Type} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- Nonzero vectors of a root line. -/
def line (a : p.rootIndex) : Set (Additive (lieKernel G K)) :=
  {v | v ∈ weightSpace p.inclusion (p.rootDatum.root a) ∧ v ≠ 0}

theorem line_nonempty (a : p.rootIndex) : (line p a).Nonempty := by
  have h : p.rootDatum.root a ∈ roots p.inclusion := by
    rw [← p.isRootDatum.2.1]
    exact Set.mem_range_self a
  exact (Submodule.ne_bot_iff _).mp h.2

/-- Extend the simple root vectors to a choice on all root lines. -/
def vector (a : p.rootIndex) : Additive (lieKernel G K) :=
  if ha : a ∈ p.base.support then p.pinning.rootVector ⟨a,ha⟩
  else (line_nonempty p a).choose

theorem vector_simple (a : p.rootIndex) (ha : a ∈ p.base.support) :
    vector p a = p.pinning.rootVector ⟨a,ha⟩ := dite_eq_left ha

theorem vector_line (a : p.rootIndex) : vector p a ∈ line p a := by
  unfold vector
  split
  · rename_i ha
    exact ⟨p.pinning.rootVector_mem ⟨a,ha⟩,p.pinning.rootVector_ne_zero ⟨a,ha⟩⟩
  · exact (line_nonempty p a).choose_spec

theorem multiple (a : p.rootIndex) {v w : Additive (lieKernel G K)} (hv : v ∈ line p a)
    (hw : w ∈ weightSpace p.inclusion (p.rootDatum.root a)) : ∃ t : K, w = t • v := by
  have hfin := SplitKillingForm.finrank_weightSpace_root p.isConnectedReductive
    p.isSplitTorus p.inclusion p.isMaximalTorus p.rootDatum p.isRootDatum a
  obtain ⟨t,ht⟩ := (finrank_eq_one_iff_of_nonzero'
    (⟨v,hv.1⟩ : weightSpace p.inclusion (p.rootDatum.root a))
    (fun h => hv.2 (congrArg Subtype.val h))).mp hfin ⟨w,hw⟩
  exact ⟨t,(congrArg Subtype.val ht).symm⟩

variable [LocallyOfFiniteType G.X.hom] [CharZero K]

theorem bracket_vector {a b c : p.rootIndex}
    (he : p.rootDatum.root c = p.rootDatum.root a + p.rootDatum.root b)
    {v : Additive (lieKernel G K)} (hv : v ∈ line p b) : ⁅vector p a,v⁆ ∈ line p c := by
  have hm (i) := (vector_line p i).1
  have hn (i) := (vector_line p i).2
  have hK : ∀ n : ℕ, 0 < n → n < 5 → (n : K) ≠ 0 :=
    fun n h _ => Nat.cast_ne_zero.mpr h.ne'
  obtain ⟨κ,hκ,hb⟩ := Facet.SplitPinning.opposite_bracket p (by norm_num) (vector p) hm hn a
  have hne := Facet.SplitPinning.lie_ne_zero p (vector p) hm hn hK hκ
    (Lie.cocharacterTangent (p.rootDatum.coroot a)) (by
      intro ψ
      rw [Lie.characterValue_cocharacterTangent_snd,← p.isRootDatum.1]) hb (j := b) ⟨c,he⟩
  refine ⟨?_,?_⟩
  · rw [he]
    exact Lie.lie_mem_weightSpace_add p.inclusion (hm a) hv.1
  · obtain ⟨t,ht⟩ := multiple p b (vector_line p b) hv.1
    have ht0 : t ≠ 0 := fun e => hv.2 (by rw [ht,e,zero_smul])
    rw [ht,lie_smul]
    exact smul_ne_zero ht0 hne

theorem opposite_test (a : p.rootIndex) : ∃ d : K, d ≠ 0 ∧
    ⁅⁅vector p a,vector p (p.rootDatum.reflectionPerm a a)⁆,vector p a⁆ = d • vector p a := by
  obtain ⟨κ,hκ,hb⟩ := Facet.SplitPinning.opposite_bracket p (by norm_num) (vector p)
    (fun i => (vector_line p i).1) (fun i => (vector_line p i).2) a
  have he := Facet.lie_lie_toral _ κ hb (vector_line p a).1
  rw [Lie.characterValue_cocharacterTangent_snd,← p.isRootDatum.1,
    p.rootDatum.root_coroot_two,Int.cast_ofNat] at he
  exact ⟨_,mul_ne_zero hκ (by norm_num : (2 : K) ≠ 0),he⟩

/-- Raising by bracketing with the chosen root vectors of a split pinning. -/
def raising : Raising (datumOfPinning p) (Additive (lieKernel G K)) where
  V := line p
  X := vector p
  mem := vector_line p
  bracket he _ hv := bracket_vector p he hv
  vanish := by
    intro a b hne hn
    by_contra hz
    apply hn
    change p.rootDatum.root a + p.rootDatum.root b ∈ Set.range p.rootDatum.root
    rw [p.isRootDatum.2.1]
    refine ⟨hne,(Submodule.ne_bot_iff _).mpr ⟨_,?_,hz⟩⟩
    exact Lie.lie_mem_weightSpace_add p.inclusion (vector_line p a).1 (vector_line p b).1

end Langlands.Endoscopy.Weighted.DiagramRootCycle
