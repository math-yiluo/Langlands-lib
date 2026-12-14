import Langlands.Representation.Hecke.LevelHeckeCutoffTrace
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Lifting invariant clopen tests along injective powers -/

namespace Langlands.Shimura.LevelHecke

open Set Topology

section Separation

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A clopen union of conjugacy classes. -/
structure ClassClopen (V : Set G) : Prop where
  clopen : IsClopen V
  inv : ∀ a x : G, a * x * a⁻¹ ∈ V ↔ x ∈ V

variable {U V R : Set G}

theorem ClassClopen.inter (hu : ClassClopen U) (hv : ClassClopen V) : ClassClopen (U ∩ V) :=
  ⟨hu.clopen.inter hv.clopen, fun a x => and_congr (hu.inv a x) (hv.inv a x)⟩

theorem ClassClopen.union (hu : ClassClopen U) (hv : ClassClopen V) : ClassClopen (U ∪ V) :=
  ⟨hu.clopen.union hv.clopen, fun a x => or_congr (hu.inv a x) (hv.inv a x)⟩

theorem ClassClopen.compl (hv : ClassClopen V) : ClassClopen Vᶜ :=
  ⟨hv.clopen.compl, fun a x => (hv.inv a x).not⟩

theorem ClassClopen.const {x y : G} (hv : ClassClopen V) (h : IsConj x y) :
    x ∈ V ↔ y ∈ V := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp h
  exact (hv.inv a x).symm

/-- Every class in the locus has an invariant clopen neighborhood inside the
locus and can be separated by such a test from any other class in the group. -/
def HasClassSeparation (R : Set G) : Prop :=
  ∀ x ∈ R, (∃ V : Set G, ClassClopen V ∧ x ∈ V ∧ V ⊆ R) ∧
    ∀ y : G, ¬IsConj x y → ∃ V : Set G, ClassClopen V ∧ x ∈ V ∧ y ∉ V

theorem HasClassSeparation.avoid (hR : HasClassSeparation R) {x : G} (hx : x ∈ R)
    {B : Set G} (hb : IsCompact B) (hd : ∀ y ∈ B, ¬IsConj x y) :
    ∃ V : Set G, ClassClopen V ∧ x ∈ V ∧ V ⊆ R ∧ Disjoint V B := by
  refine hb.induction_on (p := fun b => ∃ V : Set G, ClassClopen V ∧ x ∈ V ∧ V ⊆ R ∧
    Disjoint V b) ?_ ?_ ?_ ?_
  · obtain ⟨V, hv, h, hsub⟩ := (hR x hx).1
    exact ⟨V, hv, h, hsub, disjoint_empty _⟩
  · rintro b c hbc ⟨V, hv, h, hsub, hdis⟩
    exact ⟨V, hv, h, hsub, hdis.mono_right hbc⟩
  · rintro b c ⟨V, hv, h, hsub, hdis⟩ ⟨U, hu, h', _, hdis'⟩
    exact ⟨V ∩ U, hv.inter hu, ⟨h, h'⟩, inter_subset_left.trans hsub,
      disjoint_union_right.mpr ⟨hdis.mono_left inter_subset_left, hdis'.mono_left inter_subset_right⟩⟩
  · intro y hy
    obtain ⟨V, hv, h, hsub⟩ := (hR x hx).1
    obtain ⟨U, hu, h', hy'⟩ := (hR x hx).2 y (hd y hy)
    exact ⟨Uᶜ, mem_nhdsWithin_of_mem_nhds (hu.clopen.compl.isOpen.mem_nhds hy'),
      V ∩ U, hv.inter hu, ⟨h, h'⟩, inter_subset_left.trans hsub,
      disjoint_compl_right.mono_left inter_subset_right⟩

theorem HasClassSeparation.separate (hR : HasClassSeparation R) {A B : Set G}
    (ha : IsCompact A) (hb : IsCompact B) (har : A ⊆ R)
    (hd : ∀ x ∈ A, ∀ y ∈ B, ¬IsConj x y) :
    ∃ V : Set G, ClassClopen V ∧ A ⊆ V ∧ V ⊆ R ∧ Disjoint V B := by
  refine ha.induction_on (p := fun a => ∃ V : Set G, ClassClopen V ∧ a ⊆ V ∧ V ⊆ R ∧
    Disjoint V B) ?_ ?_ ?_ ?_
  · exact ⟨∅, ⟨isClopen_empty, by simp⟩, empty_subset _, empty_subset _, empty_disjoint _⟩
  · rintro a b hab ⟨V, hv, h, hsub, hdis⟩
    exact ⟨V, hv, hab.trans h, hsub, hdis⟩
  · rintro a b ⟨V, hv, h, hsub, hdis⟩ ⟨U, hu, h', hsub', hdis'⟩
    exact ⟨V ∪ U, hv.union hu, union_subset_union h h', union_subset hsub hsub',
      disjoint_union_left.mpr ⟨hdis, hdis'⟩⟩
  · intro x hx
    obtain ⟨V, hv, h, hsub, hdis⟩ := hR.avoid (har hx) hb (hd x hx)
    exact ⟨V, mem_nhdsWithin_of_mem_nhds (hv.clopen.isOpen.mem_nhds h), V, hv,
      Subset.rfl, hsub, hdis⟩

end Separation

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {R V : Set G}

/-- Separate the powered images of the two parts of the compact set. -/
theorem HasClassSeparation.powerLifts (hR : HasClassSeparation R) (hv : ClassClopen V)
    (hvr : V ⊆ R) (M : ℕ) (hp : ∀ p > M, p.Prime → ∀ n : ℕ,
      Function.Injective (fun x : G => x ^ (p ^ n)) ∧ MapsTo (fun x : G => x ^ (p ^ n)) R R) :
    HasClassPowerLifts (V.indicator (1 : G → ℤ)) := by
  classical
  intro C hc
  refine ⟨M, ?_⟩
  intro p hpm hpr n
  obtain ⟨hi, hm⟩ := hp p hpm hpr n
  let P : G → G := fun x => x ^ (p ^ n)
  have hP : Continuous P := continuous_id.pow _
  have hd : ∀ x ∈ P '' (C ∩ V), ∀ y ∈ P '' (C ∩ Vᶜ), ¬IsConj x y := by
    rintro _ ⟨x, ⟨_, hx⟩, rfl⟩ _ ⟨y, ⟨_, hy⟩, rfl⟩ h
    obtain ⟨a, ha⟩ := isConj_iff.mp h
    have he : a * x * a⁻¹ = y := hi (by simpa only [P, conj_pow] using ha)
    exact hy (he ▸ (hv.inv a x).mpr hx)
  obtain ⟨U, hu, ha, _, hb⟩ := hR.separate ((hc.inter_right hv.clopen.isClosed).image hP)
    ((hc.inter_right hv.clopen.compl.isClosed).image hP)
    (image_subset_iff.mpr (fun x hx => hm (hvr hx.2))) hd
  refine ⟨U.indicator 1, (LocallyConstant.charFn ℤ hu.clopen).isLocallyConstant, ?_, ?_⟩
  · intro g k
    have he : g * k ∈ U ↔ k * g ∈ U := by simpa [mul_assoc] using hu.inv g (k * g)
    simp [Set.indicator, he]
  · intro x hx
    by_cases h : x ∈ V
    · rw [indicator_of_mem (ha ⟨x, ⟨hx, h⟩, rfl⟩), indicator_of_mem h]
      rfl
    · have h' : P x ∉ U := fun h'' => disjoint_left.mp hb h'' ⟨x, ⟨hx, h⟩, rfl⟩
      exact (indicator_of_notMem h' _).trans (indicator_of_notMem h _).symm

end Langlands.Shimura.LevelHecke
