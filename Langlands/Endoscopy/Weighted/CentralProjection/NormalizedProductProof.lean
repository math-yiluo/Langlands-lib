import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedProduct
import Langlands.Endoscopy.Weighted.CentralProjection.CongruenceProductProof
import Mathlib.Tactic.Group

/-! # Choosing a common small product chart -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology

namespace Langlands.Endoscopy.Weighted.CentralProjection

universe u v w x y z

private lemma lift_neighborhood {L M : Type*} [Zero L] [One M]
    [TopologicalSpace L] [TopologicalSpace M] [MeasurableSpace L] [MeasurableSpace M]
    {dL : Measure L} {dm : Measure M} (e : MeasuredExponential dL dm)
    (A : Set L) (ho : IsOpen A) (ha : 0 ∈ A) :
    ∃ W : Set M, IsOpen W ∧ 1 ∈ W ∧ ∀ U : Set M, IsOpen U → 1 ∈ U → U ⊆ W →
      ∃ B : Set L, IsOpen B ∧ 0 ∈ B ∧ B ⊆ A ∧ B ⊆ e.exp.source ∧ e.exp '' B = U ∧ dm U = dL B := by
  refine ⟨e.exp '' (e.exp.source ∩ A), e.exp.isOpen_image_source_inter ho,
    ⟨0, ⟨e.zero_mem, ha⟩, e.exp_zero⟩, ?_⟩
  intro U hu h1 sub
  let B := (e.exp.source ∩ e.exp ⁻¹' U) ∩ A
  have hB : IsOpen B := (e.exp.isOpen_inter_preimage hu).inter ho
  have h0 : 0 ∈ B := ⟨⟨e.zero_mem, show e.exp 0 ∈ U by rw [e.exp_zero]; exact h1⟩, ha⟩
  have hs : B ⊆ e.exp.source := fun _ hx => hx.1.1
  have he : e.exp '' B = U := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨b, hb, rfl⟩
      exact hb.1.2
    · intro m hm
      obtain ⟨b, ⟨hb, ha'⟩, rfl⟩ := sub hm
      exact ⟨b, ⟨⟨hb, hm⟩, ha'⟩, rfl⟩
  exact ⟨B, hB, h0, Set.inter_subset_right, hs, he, he ▸ e.volume B hB h0 hs⟩

section Stabilizer

variable {G : Type v} {Z : Type w} {H : Type x} [Group G] [Group Z] [Group H]
    {T : Subgroup G} {S : Subgroup H} {a : G}
    {i : Z →* G} {j : H →* G} {f : Z × H →* G}

private lemma cover_mem (prod : ∀ b c, f (b,c) = i b * j c)
    (hs : IsStabilizer j T S a) (hi : ∀ b, a * i b * a⁻¹ ∈ T)
    (t : T) {b : Z} {c : H} (ht : f (b,c) = a⁻¹ * t.val * a) : c ∈ S := by
  apply (hs c).mpr
  have he : a * j c * a⁻¹ = (a * i b * a⁻¹)⁻¹ * t.val := by
    have he' : t.val = a * (i b * j c) * a⁻¹ := by rw [← prod, ht]; group
    rw [he']
    group
  rw [he]
  exact T.mul_mem (T.inv_mem (hi b)) t.property

private lemma stabilizer_image (prod : ∀ b c, f (b,c) = i b * j c)
    (hs : IsStabilizer j T S a) (hi : ∀ b, a * i b * a⁻¹ ∈ T)
    {X Y : Type*} (ez : X → Z) (es : Y → S) (et : X × Y → T)
    {A : Set X} {B : Set Y} {U : Set Z} {V : Set H}
    (hu : ez '' A = U) (hv : es '' B = {s : S | s.val ∈ V})
    (he : ∀ b ∈ A, ∀ c ∈ B, (et (b,c)).val = a * f (ez b, (es c).val) * a⁻¹) :
    {t : T | a⁻¹ * t.val * a ∈ f '' (U ×ˢ V)} = et '' (A ×ˢ B) := by
  ext t
  constructor
  · rintro ⟨⟨b,c⟩, ⟨hb,hc⟩, ht⟩
    have hc' : c ∈ S := cover_mem prod hs hi t ht
    have hh : (⟨c, hc'⟩ : S) ∈ es '' B := by rw [hv]; exact hc
    obtain ⟨v, hv', hcv⟩ := hh
    rw [← hu] at hb
    obtain ⟨u, hu', rfl⟩ := hb
    refine ⟨(u,v), ⟨hu',hv'⟩, Subtype.ext ?_⟩
    rw [he _ hu' _ hv', hcv, ht]
    group
  · rintro ⟨⟨u,v⟩, ⟨hu',hv'⟩, rfl⟩
    have hmem : es v ∈ {s : S | s.val ∈ V} := hv ▸ Set.mem_image_of_mem es hv'
    refine ⟨(ez u, (es v).val), ⟨hu ▸ Set.mem_image_of_mem ez hu', hmem⟩, ?_⟩
    rw [he _ hu' _ hv']
    group

end Stabilizer

open scoped CategoryTheory.MonObj

/-- Use the same small central neighborhood for the ambient group and stabilizer. -/
theorem normalizedProduct : NormalizedProductStatement.{u,v,w,x,y,z} := by
  intro R _ I _ k K _ _ _ _ _ G₀ Z₀ H₀ _ _ _ _ _ _ _ iso G Z H _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g z h dg dz dh _ _ _ _ _ hg hz hh f hf ef
    i j prod T S a hs hi _ _ _ _ dt ds _ _ X Y _ _ _ _ _ _ _ _ _ _ dx dy _ _ _ ez es et compat
  obtain ⟨A,B,hA,hB,ha,hb,hbox⟩ := isOpen_prod_iff.mp et.exp.open_source 0 0 et.zero_mem
  obtain ⟨W,hW,hw,lz⟩ := lift_neighborhood ez A hA ha
  obtain ⟨Q,hQ,hq,ls⟩ := lift_neighborhood es B hB hb
  obtain ⟨J,hJ,hj⟩ := (isOpen_induced_iff (f := (Subtype.val : S → H))).mp hQ
  have h1 : (1 : H) ∈ J := show (1 : S) ∈ Subtype.val ⁻¹' J by rw [hj]; exact hq
  obtain ⟨U,hU⟩ := NonarchimedeanGroup.is_nonarchimedean _
    ((z.first.isOpen.inter hW).mem_nhds ⟨z.first.one_mem,hw⟩)
  obtain ⟨V,hV⟩ := NonarchimedeanGroup.is_nonarchimedean _
    ((h.first.isOpen.inter hJ).mem_nhds ⟨h.first.one_mem,h1⟩)
  have hu : U ≤ z.first := fun _ hx => (hU hx).1
  have hv : V ≤ h.first := fun _ hx => (hV hx).1
  obtain ⟨C,hC,hc,ca,cs,cu,vm⟩ := lz U U.isOpen U.one_mem (fun _ hx => (hU hx).2)
  have vq : (Subtype.val : S → H) ⁻¹' (V : Set H) ⊆ Q := by
    rw [← hj]
    exact fun _ hx => (hV hx).2
  obtain ⟨D,hD,hd,db,ds',dv,vn⟩ := ls _ (V.isOpen.preimage continuous_subtype_val) V.one_mem vq
  have xs : C ×ˢ D ⊆ et.exp.source := fun _ hp => hbox ⟨ca hp.1, db hp.2⟩
  obtain ⟨hop, hcp, hvol⟩ := (congruenceProduct R I k K G₀ Z₀ H₀ iso G Z H g z h dg dz dh
    hg hz hh f hf ef).2 U V hu hv
  let L : OpenSubgroup G := ⟨(U.toSubgroup.prod V.toSubgroup).map f, hop⟩
  refine ⟨⟨i '' (U : Set Z), ⟨1, U.one_mem, map_one i⟩, ?_, L, V, hcp,
    h.compact_first.of_isClosed_subset V.isClosed hv, ?_, dz U,
    U.isOpen.measure_pos dz ⟨1,U.one_mem⟩,
    (z.compact_first.of_isClosed_subset U.isClosed hu).measure_lt_top, hvol, ?_⟩⟩
  · rintro _ ⟨b, _, rfl⟩
    exact hi b
  · intro t
    constructor
    · rintro ⟨⟨b,c⟩, ⟨hu',hv'⟩, rfl⟩
      exact ⟨i b, ⟨b,hu',rfl⟩, c, hv', prod _ _⟩
    · rintro ⟨_, ⟨b, hu', rfl⟩, c, hv', rfl⟩
      exact ⟨(b,c), ⟨hu',hv'⟩, prod _ _⟩
  · have he := stabilizer_image prod hs hi ez.exp es.exp et.exp cu (V := (V : Set H)) dv
      (fun b cb c dc => compat b (cs cb) c (ds' dc) (xs ⟨cb,dc⟩))
    change dt {t : T | a⁻¹ * t.val * a ∈ f '' ((U : Set Z) ×ˢ (V : Set H))} =
      dz U * ds ((Subtype.val : S → H) ⁻¹' (V : Set H))
    rw [he, et.volume _ (hC.prod hD) ⟨hc,hd⟩ xs, Measure.prod_prod, vm, vn]

end Langlands.Endoscopy.Weighted.CentralProjection
