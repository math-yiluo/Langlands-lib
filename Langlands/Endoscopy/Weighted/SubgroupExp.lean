import Langlands.Endoscopy.Weighted.CentralProjection.NormalizedProduct
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # Haar comparison on open subgroups -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal

namespace Langlands.Endoscopy.Weighted.RationalLie

open CentralProjection

/-- Local additive-to-multiplicative homomorphism, with a neighborhood in its image. -/
structure SubgroupExp (L G : Type*) [AddCommGroup L] [Group G]
    [TopologicalSpace L] [TopologicalSpace G] where
  src : AddSubgroup L
  f : L → G
  op : IsOpen (src : Set L)
  add : ∀ x ∈ src, ∀ y ∈ src, f (x + y) = f x * f y
  inj : Set.InjOn f src
  cont : ContinuousOn f src
  nhds : f '' (src : Set L) ∈ 𝓝 (1 : G)

namespace SubgroupExp

variable {X Y G H : Type*} [AddCommGroup X] [AddCommGroup Y] [Group G] [Group H]
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace G] [TopologicalSpace H]

lemma zero (e : SubgroupExp X G) : e.f 0 = 1 := by
  have h := e.add 0 e.src.zero_mem 0 e.src.zero_mem
  rw [zero_add] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- Change both coordinates by topological group isomorphisms. -/
def transport (e : SubgroupExp X G) (a : Y ≃ₜ+ X) (b : G ≃ₜ* H) : SubgroupExp Y H where
  src := e.src.comap a.toAddMonoidHom
  f y := b (e.f (a y))
  op := e.op.preimage a.continuous
  add x hx y hy := by rw [map_add, e.add (a x) hx (a y) hy, map_mul]
  inj _ hx _ hy h := a.injective (e.inj hx hy (b.injective h))
  cont := b.continuous.comp_continuousOn (e.cont.comp a.continuous.continuousOn (fun _ h => h))
  nhds := by
    have h := b.toHomeomorph.isOpenMap.image_mem_nhds e.nhds
    change _ ∈ 𝓝 (b 1) at h
    rw [map_one] at h
    apply Filter.mem_of_superset h
    rintro _ ⟨_, ⟨x,hx,rfl⟩, rfl⟩
    obtain ⟨y,rfl⟩ := a.surjective x
    exact ⟨y,hx,rfl⟩

/-- Product before transport to the target stabilizer. -/
def prod (e : SubgroupExp X G) (d : SubgroupExp Y H) : SubgroupExp (X × Y) (G × H) where
  src := e.src.prod d.src
  f := Prod.map e.f d.f
  op := e.op.prod d.op
  add x hx y hy := Prod.ext (e.add _ hx.1 _ hy.1) (d.add _ hx.2 _ hy.2)
  inj _ hx _ hy h := Prod.ext (e.inj hx.1 hy.1 (congrArg Prod.fst h))
    (d.inj hx.2 hy.2 (congrArg Prod.snd h))
  cont := (e.cont.comp continuous_fst.continuousOn (fun _ hx => hx.1)).prodMk
    (d.cont.comp continuous_snd.continuousOn (fun _ hx => hx.2))
  nhds := by
    change Prod.map e.f d.f '' ((e.src : Set X) ×ˢ (d.src : Set Y)) ∈ 𝓝 (1,1)
    rw [Set.prodMap_image_prod]
    exact prod_mem_nhds e.nhds d.nhds

/-- A homomorphism open at the identity and injective on an open subgroup
transports the chart after shrinking its source. -/
theorem post (e : SubgroupExp X G) (j : G →* H) (hj : Continuous j)
    (ho : IsOpenMap j) (W : Subgroup G) (hw : IsOpen (W : Set G)) (hi : Set.InjOn j W) :
    ∃ d : SubgroupExp X H, ∀ x, d.f x = j (e.f x) := by
  let S : AddSubgroup X := {
    carrier := {x | x ∈ e.src ∧ e.f x ∈ W}
    zero_mem' := ⟨e.src.zero_mem, e.zero.symm ▸ W.one_mem⟩
    add_mem' := fun hx hy => ⟨e.src.add_mem hx.1 hy.1, by
      rw [e.add _ hx.1 _ hy.1]; exact W.mul_mem hx.2 hy.2⟩
    neg_mem' := by
      intro x hx
      have hn := e.src.neg_mem hx.1
      refine ⟨hn, ?_⟩
      have h := e.add _ hn _ hx.1
      rw [neg_add_cancel, e.zero] at h
      rw [eq_inv_of_mul_eq_one_left h.symm]
      exact W.inv_mem hx.2 }
  refine ⟨⟨S, j ∘ e.f, ?_, ?_, ?_, hj.comp_continuousOn (e.cont.mono (fun _ h => h.1)), ?_⟩,
    fun _ => rfl⟩
  · exact e.cont.isOpen_inter_preimage e.op hw
  · intro x hx y hy
    simp only [Function.comp_apply, e.add _ hx.1 _ hy.1, map_mul]
  · intro x hx y hy h
    exact e.inj hx.1 hy.1 (hi hx.2 hy.2 h)
  · have h := ho.image_mem_nhds (Filter.inter_mem e.nhds (hw.mem_nhds W.one_mem))
    rw [map_one] at h
    apply Filter.mem_of_superset h
    rintro _ ⟨_,⟨⟨x,hx,rfl⟩,hw'⟩,rfl⟩
    exact ⟨x, ⟨hx,hw'⟩, rfl⟩

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalAddGroup X]

omit [IsTopologicalAddGroup X] in
theorem open_hom [SigmaCompactSpace G] [T2Space H] [LocallyCompactSpace H]
    (j : G →* H) (hj : Continuous j) (hn : Set.range j ∈ 𝓝 (1 : H)) : IsOpenMap j := by
  have ho : IsOpen (j.range : Set H) := j.range.isOpen_of_mem_nhds hn
  have : LocallyCompactSpace j.range := ho.isOpenEmbedding_subtypeVal.locallyCompactSpace
  exact ho.isOpenEmbedding_subtypeVal.isOpenMap.comp
    (j.rangeRestrict.isOpenMap_of_sigmaCompact j.rangeRestrict_surjective (hj.subtype_mk _))

variable [T2Space G] [LocallyCompactSpace G] [LocallyCompactSpace X] [T2Space X]
  [SecondCountableTopology X] (e : SubgroupExp X G)

private def hom : e.src →+ Additive G where
  toFun x := Additive.ofMul (e.f x.val)
  map_zero' := congrArg Additive.ofMul e.zero
  map_add' x y := congrArg Additive.ofMul (e.add _ x.property _ y.property)

omit [T2Space X] in
private theorem embedding : IsOpenEmbedding e.hom := by
  let j := e.hom.toMultiplicativeLeft
  have : LocallyCompactSpace e.src := e.op.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology e.src := IsInducing.subtypeVal.secondCountableTopology
  have : SigmaCompactSpace (Multiplicative e.src) :=
    inferInstanceAs (SigmaCompactSpace e.src)
  have hc : Continuous j := continuousOn_iff_continuous_domRestrict.mp e.cont
  have hn : Set.range j ∈ 𝓝 (1 : G) := by
    refine Filter.mem_of_superset e.nhds ?_
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨Multiplicative.ofAdd ⟨x,hx⟩,rfl⟩
  have hj : IsOpenEmbedding j := IsOpenEmbedding.of_continuous_injective_isOpenMap
    hc (fun x y h => congrArg Multiplicative.ofAdd
      (Subtype.ext (e.inj x.toAdd.property y.toAdd.property h) : x.toAdd = y.toAdd))
    (open_hom j hc hn)
  exact hj

/-- The open partial homeomorphism has the same underlying function on the entire space. -/
def chart : OpenPartialHomeomorph X G :=
  OpenPartialHomeomorph.ofContinuousOpenRestrict (e.inj.toPartialEquiv e.f e.src)
    e.cont e.embedding.isOpenMap e.op

section Measures
variable [MeasurableSpace X] [BorelSpace X] [MeasurableSpace G] [bg : BorelSpace G]

/-- Haar comparison on the two open embeddings of the source subgroup. -/
theorem volume (dx : Measure X) [dx.IsAddHaarMeasure] (dg : Measure G) [dg.IsHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ A : Set X, IsOpen A → A ⊆ e.src → dg (e.f '' A) = c • dx A := by
  let : MeasurableSpace (Additive G) := inferInstanceAs (MeasurableSpace G)
  let : BorelSpace (Additive G) := ⟨bg.measurable_eq⟩
  let μ : Measure (Additive G) := dg
  have : μ.IsAddHaarMeasure := {
    lt_top_of_isCompact := fun K hK => (show IsCompact (X := G) K from hK).measure_lt_top (μ := dg)
    map_add_left_eq_self := fun x => map_mul_left_eq_self dg x.toMul
    open_pos := fun U hU h => ((show IsOpen (X := G) U from hU).measure_pos dg h).ne' }
  have : LocallyCompactSpace e.src := e.op.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have hs : IsOpenEmbedding e.src.subtype := e.op.isOpenEmbedding_subtypeVal
  have h₁ := IsAddHaarMeasure.comap (mH := inferInstance) μ e.embedding
  have h₂ := IsAddHaarMeasure.comap (mH := inferInstance) dx hs
  refine ⟨addHaarScalarFactor (μ.comap e.hom) (dx.comap e.src.subtype),
    addHaarScalarFactor_pos_of_isAddHaarMeasure _ _, ?_⟩
  intro A hA h
  let B := e.src.subtype ⁻¹' A
  have hB : IsOpen B := hA.preimage continuous_subtype_val
  have he : e.src.subtype '' B = A := Set.image_preimage_eq_of_subset (fun x hx => ⟨⟨x,h hx⟩,rfl⟩)
  have hv := measure_isAddHaarMeasure_eq_smul_of_isOpen (μ.comap e.hom)
    (dx.comap e.src.subtype) hB
  rw [e.embedding.measurableEmbedding.comap_apply, hs.measurableEmbedding.comap_apply, he] at hv
  have he' : e.f '' A = (e.f ∘ e.src.subtype) '' B := by rw [Set.image_comp, he]
  rw [he']
  exact hv

/-- Package the chart when the measure ratio is one. -/
def measured {dx : Measure X} {dg : Measure G}
    (h : ∀ A : Set X, IsOpen A → A ⊆ e.src → dg (e.f '' A) = dx A) : MeasuredExponential dx dg where
  exp := e.chart
  zero_mem := e.src.zero_mem
  exp_zero := e.zero
  volume A ho _ ha := h A ho ha

end Measures
end SubgroupExp
end Langlands.Endoscopy.Weighted.RationalLie
