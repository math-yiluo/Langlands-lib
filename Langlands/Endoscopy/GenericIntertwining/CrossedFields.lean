import Langlands.Endoscopy.GenericIntertwining.GammaPath
import Langlands.Endoscopy.GenericIntertwining.ClassicalFoldProof

/-! # Reduced fields crossed by a minimal gallery in a fixed frame -/

noncomputable section
open Filter Topology
open scoped Classical Pointwise
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor.CommonClosure Aubert.General ArthurNormalization
open ClassicalTits ClassicalWeight ClassicalFold ClassicalPinned PadicClassical
open InversionProduct SignedPermutation ClassicalTable SameLeviFamily RelativeInversions
open CoTempered.WeylInversions (move)
universe u v

namespace ClassicalFold

/-- A positive coroot crosses the relative wall exactly when its
nonzero restricted weight goes from positive to negative. -/
theorem inversion_iff {k : Kind} {n : ℕ} {L M : Levi k n} {a : Signed n}
    (hL : L.Standard) (hM : M.Standard) (ha : L.Relative M a)
    {r : Lattice n} (hr : r ∈ positive k n) :
    -a.act (fold L r) ∈ labels M ↔
      restrict L r ∈ inverted (positiveWeights L) (positiveWeights M) (move a) := by
  have hi := Function.LeftInverse.injective (Signed.inverse_act_act a)
  have ht : move a (restrict L r) = restrict M (a.act r) :=
    weightTransport_restrict a (center_iff ha hi a.dotProduct_act) r
  rw [← step ha hi r, RelativeInversions.inverted, Finset.mem_filter, ht]
  rcases Finset.mem_union.mp (Coroot.act_mem_union ha.1 (Finset.mem_union_left _ hr)) with h | h
  · have h₁ := Finset.mem_image_of_mem (fold M) h
    have hn : -fold M (a.act r) ∉ labels M :=
      fun hh => Finset.disjoint_left.mp (ClassicalFold.disjoint hM) h₁ (Finset.mem_neg'.mpr hh)
    refine iff_of_false hn ?_
    rintro ⟨_, hp⟩
    have hne := neg_ne_zero.mp (Finset.mem_erase.mp hp).1
    exact Finset.disjoint_left.mp (ClassicalWeight.disjoint hM)
      (Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ h⟩) (Finset.mem_neg'.mpr hp)
  · have hm : -a.act r ∈ positive k n := Finset.mem_neg'.mp h
    have hn : -fold M (a.act r) ∈ labels M := by
      rw [← fold_neg]
      exact Finset.mem_image_of_mem _ hm
    have hne : restrict L r ≠ 0 := by
      intro h₀
      have hab := ClassicalWeight.based hL ha r hr h₀
      exact Finset.disjoint_left.mp (ClassicalFold.disjoint hM)
        (Finset.mem_image_of_mem _ hab) (Finset.mem_neg'.mpr hn)
    have hn' : restrict M (a.act r) ≠ 0 := ht ▸ (weightTransport a).injective.ne hne
    refine iff_of_true hn ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_image_of_mem _ hr⟩, ?_⟩
    exact Finset.mem_erase.mpr ⟨neg_ne_zero.mpr hn', Finset.mem_image.mpr ⟨_, hm, map_neg _ _⟩⟩

end ClassicalFold

namespace PairAssembly.WeylWeights
variable {G : Type*} [Group G] [TopologicalSpace G] {D P : Parabolic G} {w : Lift D P}
    {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
    {x : PairAssembly.{u,v} F E m} {d : Direction m} {l : List (Root m)}
    {k : Type*} [Field k] {ι : Type*} [Fintype ι] {η : Type*}
    (W : x.WeylWeights w d l k ι η) {Q R : LeviParabolic D.M}

/-- Fold after taking the positive coroots whose nonzero restrictions
have been lost since the starting chamber. -/
def crossed (R : LeviParabolic D.M) : Finset (Lattice W.n) :=
  ((positive W.kind W.n).filter fun r =>
    restrict W.L r ∈ nilradicalWeights W.frame W.L D.P \ nilradicalWeights W.frame W.L R.P).image
    (fold W.L)

def fieldsOf (a : Finset (Lattice W.n)) : List (RankOneFields (InversionField F E)) :=
  a.toList.map fun j => rootFields (W.S.root x.μ (shape W.L j))

def edgeFields (Q R : LeviParabolic D.M) := W.fieldsOf (W.crossed R \ W.crossed Q)

theorem crossed_start : W.crossed D.toLevi = ∅ := by
  change ((positive W.kind W.n).filter fun r =>
    restrict W.L r ∈ nilradicalWeights W.frame W.L D.P \ nilradicalWeights W.frame W.L D.P).image
    (fold W.L) = ∅
  simp

theorem crossed_end [NonarchimedeanGroup G] (hL : W.L.Standard) :
    W.crossed w.pullback = inverted (labels W.L) (labels W.M) W.a.act := by
  unfold crossed
  rw [nilradicalWeights_sdiff W.faithful W.standard W.relative w W.matrix_eq
    W.source_weights W.target_weights]
  ext z
  constructor
  · intro h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hp, hβ⟩ := Finset.mem_filter.mp hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hp,
      (ClassicalFold.inversion_iff hL W.standard W.relative hp).mpr hβ⟩
  · intro h
    obtain ⟨hz, hm⟩ := Finset.mem_filter.mp h
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨hr, (ClassicalFold.inversion_iff hL W.standard W.relative hr).mp hm⟩)

theorem fields_end [NonarchimedeanGroup G] (hL : W.L.Standard) :
    W.fieldsOf (W.crossed w.pullback) = W.line.roots := by
  rw [W.crossed_end hL]
  rfl

private theorem partition_list {α : Type*} [DecidableEq α] {s t : Finset α} (h : s ⊆ t) :
    (s.toList ++ (t \ s).toList).Perm t.toList := by
  have hd : List.Disjoint s.toList (t \ s).toList := by
    intro a ha hb
    exact (Finset.mem_sdiff.mp (Finset.mem_toList.mp hb)).2 (Finset.mem_toList.mp ha)
  refine (List.perm_ext_iff_of_nodup
    (List.nodup_append.mpr ⟨s.nodup_toList, (t \ s).nodup_toList,
      fun _ ha _ hb he => hd ha (he.symm ▸ hb)⟩) t.nodup_toList).mpr ?_
  intro a
  simp only [List.mem_append, Finset.mem_toList, Finset.mem_sdiff]
  exact ⟨fun e => e.elim (fun ha => h ha) And.left,
    fun ha => or_iff_not_imp_left.mpr fun he => ⟨ha, he⟩⟩

theorem fields_step [NonarchimedeanGroup G]
    (g : ChamberDistance (parabolicsWithLevi W.std D.M) (chamberDistance W.std D.M))
    (hq : Q ∈ parabolicsWithLevi W.std D.M) (hr : R ∈ parabolicsWithLevi W.std D.M)
    (adj : chamberDistance W.std D.M Q R = 1)
    (add : chamberDistance W.std D.M D.toLevi R = chamberDistance W.std D.M D.toLevi Q + 1) :
    (W.fieldsOf (W.crossed Q) ++ W.edgeFields Q R).Perm (W.fieldsOf (W.crossed R)) := by
  have hp := (framed_membership w W.source W.target).1
  have hrp : chamberDistance W.std D.M R D.toLevi = chamberDistance W.std D.M Q D.toLevi + 1 := by
    rw [g.symm _ hr _ hp, g.symm _ hq _ hp, add]
  have hb := W.partition.between g hr hq hp ((g.symm _ hq _ hr).symm.trans adj) hrp
  have hsub : W.crossed Q ⊆ W.crossed R := by
    apply Finset.image_mono
    intro r h
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp h
    obtain ⟨hd, hn⟩ := Finset.mem_sdiff.mp h₂
    exact Finset.mem_filter.mpr ⟨h₁, Finset.mem_sdiff.mpr
      ⟨hd, fun he => hn (hb (Finset.mem_inter.mpr ⟨he, hd⟩))⟩⟩
  unfold edgeFields fieldsOf
  rw [← List.map_append]
  exact (partition_list hsub).map _

end PairAssembly.WeylWeights
end Langlands.Endoscopy.GenericIntertwining
