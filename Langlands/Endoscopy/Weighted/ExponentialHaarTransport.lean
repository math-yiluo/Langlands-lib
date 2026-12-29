import Langlands.Endoscopy.Weighted.SubgroupExp
import Langlands.Ngo.Nonstandard.HaarTransportProof

/-! # Local transport of Haar measures through exponential coordinates -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology Langlands.Ngo.Nonstandard
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.RationalLie.SubgroupExp
variable {X Y G H : Type*} [AddCommGroup X] [AddCommGroup Y] [Group G] [Group H]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H]

/-- The image of an exponential chart on an additive subgroup. -/
def imageGroup (e : SubgroupExp X G) : OpenSubgroup G := by
  let U : Subgroup G := {
    carrier := e.f '' (e.src : Set X)
    one_mem' := ⟨0, e.src.zero_mem, e.zero⟩
    mul_mem' := by
      rintro _ _ ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩
      exact ⟨_, e.src.add_mem hx hy, e.add x hx y hy⟩
    inv_mem' := by
      rintro _ ⟨x,hx,rfl⟩
      have h := e.add (-x) (e.src.neg_mem hx) x hx
      rw [neg_add_cancel, e.zero] at h
      exact ⟨_, e.src.neg_mem hx, eq_inv_of_mul_eq_one_left h.symm⟩ }
  exact ⟨U, U.isOpen_of_mem_nhds e.nhds⟩

private def cut (e : SubgroupExp X G) (K : OpenSubgroup G) : SubgroupExp X G where
  src := {
    carrier := {x | x ∈ e.src ∧ e.f x ∈ K}
    zero_mem' := ⟨e.src.zero_mem, e.zero.symm ▸ K.one_mem⟩
    add_mem' := fun hx hy => ⟨e.src.add_mem hx.1 hy.1, by
      rw [e.add _ hx.1 _ hy.1]; exact K.mul_mem hx.2 hy.2⟩
    neg_mem' := by
      intro x hx
      have hn := e.src.neg_mem hx.1
      refine ⟨hn, ?_⟩
      have h := e.add _ hn _ hx.1
      rw [neg_add_cancel, e.zero] at h
      rw [eq_inv_of_mul_eq_one_left h.symm]
      exact K.inv_mem hx.2 }
  f := e.f
  op := e.cont.isOpen_inter_preimage e.op K.isOpen
  add := fun _ hx _ hy => e.add _ hx.1 _ hy.1
  inj := fun _ hx _ hy h => e.inj hx.1 hy.1 h
  cont := e.cont.mono (fun _ hx => hx.1)
  nhds := by
    apply Filter.mem_of_superset (Filter.inter_mem e.nhds (K.isOpen.mem_nhds K.one_mem))
    rintro _ ⟨⟨x,hx,rfl⟩,h⟩
    exact ⟨x, ⟨hx,h⟩, rfl⟩

private def project (e : SubgroupExp X G) (f : G →* H) (hc : Continuous f)
    (ho : IsOpenMap f) (hi : Set.InjOn f (e.imageGroup : Set G)) :
    SubgroupExp X H where
  src := e.src
  f := f ∘ e.f
  op := e.op
  add := by
    intro x hx y hy
    simp only [Function.comp_apply, e.add _ hx _ hy, map_mul]
  inj := fun x hx y hy h => e.inj hx hy (hi ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ h)
  cont := hc.comp_continuousOn e.cont
  nhds := by
    have h := ho.image_mem_nhds e.nhds
    rw [map_one, Set.image_image] at h
    exact h

variable [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace G] [MeasurableSpace H]

/-- The additive map goes from target to source. Both exponential
charts preserve volume and their domains correspond under this map. -/
structure Transport (e : SubgroupExp X G) (d : SubgroupExp Y H)
    (f : G →* H) (a : Y ≃ₜ+ X) (dg : Measure G) (dh : Measure H) where
  dx : Measure X
  dy : Measure Y
  haarX : dx.IsAddHaarMeasure
  haarY : dy.IsAddHaarMeasure
  push : dy.map a = dx
  volumeX : ∀ A : Set X, IsOpen A → A ⊆ e.src → dg (e.f '' A) = dx A
  volumeY : ∀ B : Set Y, IsOpen B → B ⊆ d.src → dh (d.f '' B) = dy B
  compact : IsCompact (e.imageGroup : Set G)
  domain : ∀ y, y ∈ d.src ↔ a y ∈ e.src
  square : ∀ y ∈ d.src, d.f y = f (e.f (a y))

variable [BorelSpace X] [BorelSpace Y] [BorelSpace G] [BorelSpace H]
  {f : G →* H} {a : Y ≃ₜ+ X} {dg : Measure G} {dh : Measure H}

omit [BorelSpace G] [BorelSpace H] in
theorem Transport.compatible {e : SubgroupExp X G} {d : SubgroupExp Y H}
    (t : Transport e d f a dg dh) (hc : Continuous f) (hg : dg.IsHaarMeasure)
    (hh : dh.IsHaarMeasure) : MatchesHaar f dg dh := by
  have hi : Set.InjOn f (e.imageGroup : Set G) := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ h
    obtain ⟨u,rfl⟩ := a.surjective x
    obtain ⟨v,rfl⟩ := a.surjective y
    have hu := (t.domain u).mpr hx
    have hv := (t.domain v).mpr hy
    rw [← t.square u hu, ← t.square v hv] at h
    rw [d.inj hu hv h]
  have him : f '' (e.imageGroup : Set G) = (d.imageGroup : Set H) := by
    ext z
    constructor
    · rintro ⟨_, ⟨x,hx,rfl⟩, rfl⟩
      obtain ⟨y,rfl⟩ := a.surjective x
      have hy := (t.domain y).mpr hx
      exact ⟨y, hy, t.square y hy⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, ⟨a y, (t.domain y).mp hy, rfl⟩, (t.square y hy).symm⟩
  refine ⟨hg, hh, e.imageGroup, ⟨hc,t.compact,hi,him.symm ▸ d.imageGroup.isOpen⟩, ?_⟩
  rw [him]
  change dg (e.f '' (e.src : Set X)) = dh (d.f '' (d.src : Set Y))
  have hpre : a ⁻¹' (e.src : Set X) = (d.src : Set Y) := Set.ext fun y => (t.domain y).symm
  have ha : Measurable a := a.continuous.measurable
  rw [t.volumeX _ e.op (Set.Subset.refl _), t.volumeY _ d.op (Set.Subset.refl _),
    ← t.push, Measure.map_apply ha e.op.measurableSet, hpre]

variable [IsTopologicalAddGroup X] [IsTopologicalAddGroup Y]
  [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [T2Space H] [LocallyCompactSpace H]

/-- Shrink a given source exponential and project it along a local
isomorphism. The target Lie measure is determined by the source one. -/
theorem exists_transport (e₀ : SubgroupExp X G) (a : Y ≃ₜ+ X) (h : MatchesHaar f dg dh) :
    ∃ (e : SubgroupExp X G) (d : SubgroupExp Y H),
      (∀ x ∈ e.src, x ∈ e₀.src ∧ e.f x = e₀.f x) ∧ Nonempty (Transport e d f a dg dh) := by
  obtain ⟨K,hK,-⟩ := h.2.2
  let e := e₀.cut K
  have hs : (e.imageGroup : Set G) ⊆ (K : Set G) := by
    rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  have hn : Set.range f ∈ 𝓝 (1 : H) :=
    Filter.mem_of_superset (hK.2.2.2.mem_nhds ⟨1,K.one_mem,map_one f⟩)
      (Set.image_subset_range _ _)
  let d := (e.project f hK.1 (open_hom f hK.1 hn) (hK.2.2.1.mono hs)).transport a
    (ContinuousMulEquiv.refl H)
  have := h.1
  obtain ⟨c,hc,hv⟩ := e.volume addHaar dg
  let dx : Measure X := c • addHaar
  have hx : dx.IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul _ hc.ne'
  let dy := dx.map a.symm
  have hy : dy.IsAddHaarMeasure := a.symm.isAddHaarMeasure_map dx
  have ha : Measurable a := a.continuous.measurable
  have hb : Measurable a.symm := a.symm.continuous.measurable
  refine ⟨e, d, fun _ hm => ⟨hm.1,rfl⟩, ⟨⟨dx,dy,hx,hy,?_,hv,?_,
    hK.2.1.of_isClosed_subset e.imageGroup.isClosed hs, fun _ => Iff.rfl, fun _ _ => rfl⟩⟩⟩
  · unfold dy
    rw [Measure.map_map ha hb, show a ∘ a.symm = id from funext a.apply_symm_apply, Measure.map_id]
  · intro B ho hB
    have he : a '' B ⊆ (e.src : Set X) := by
      rintro _ ⟨y,hy,rfl⟩
      exact hB hy
    have hk : e.f '' (a '' B) ⊆ (K : Set G) := Set.Subset.trans (Set.image_mono he) hs
    have hm : dh (d.f '' B) = dg (e.f '' (a '' B)) := by
      rw [h.image_eq hK hk, Set.image_image, Set.image_image]
      rfl
    have hp : a.symm ⁻¹' B = a '' B := by
      ext x
      exact ⟨fun hx => ⟨a.symm x,hx,a.apply_symm_apply x⟩, by
        rintro ⟨y,hy,rfl⟩
        simpa only [Set.mem_preimage, a.symm_apply_apply] using hy⟩
    unfold dy
    rw [hm, Measure.map_apply hb ho.measurableSet, hp]
    exact hv _ (a.toHomeomorph.isOpenMap _ ho) he

end Langlands.Endoscopy.Weighted.RationalLie.SubgroupExp
