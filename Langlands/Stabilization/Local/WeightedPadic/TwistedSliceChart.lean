import Langlands.Stabilization.Local.WeightedPadic.TwistedSliceTopology
import Langlands.Endoscopy.Transfer.SmallInvariantChart
import Langlands.Endoscopy.GeometricTransfer.SemisimpleSupport

/-! # Clopen Lie coordinates invariant under the full centralizer -/

noncomputable section
open Set Topology CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Local.WeightedPadic.SliceTopology
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open Endoscopy.Transfer.Exponential GeometricTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances GroupScheme.Lie.FieldLie
  Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances

set_option maxHeartbeats 800000

private theorem restrict_embedding {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set X} (hS : IsClopen S) {f : S → Y} (hf : IsEmbedding f)
    {D : Set Y} (hD : IsClosed D) (ho : IsOpen (f ⁻¹' D)) :
    ∃ (U : Set X) (_ : IsClopen U) (i : U → S), (∀ x, (i x).val = x.val) ∧
      (∀ z : S, f z ∈ D → ∃ x : U, i x = z) ∧ IsEmbedding (f ∘ i) ∧
      range (f ∘ i) = range f ∩ D := by
  let U := Subtype.val '' (f ⁻¹' D)
  have hU : IsClopen U := ⟨hS.isClosed.isClosedMap_subtype_val _ (hD.preimage hf.continuous),
    hS.isOpen.isOpenMap_subtype_val _ ho⟩
  have hs : U ⊆ S := by rintro _ ⟨x,_,rfl⟩; exact x.property
  let i := Set.inclusion hs
  have hall (z : S) (hz : f z ∈ D) : ∃ x : U, i x = z :=
    ⟨⟨z, z, hz, rfl⟩, rfl⟩
  refine ⟨U,hU,i,fun _ => rfl,hall,hf.comp (IsEmbedding.inclusion hs),?_⟩
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨z,hz,he⟩ := x.property
    have hi : i x = z := Subtype.ext he.symm
    exact ⟨⟨i x,rfl⟩, by change f (i x) ∈ D; rwa [hi]⟩
  · rintro ⟨⟨z,rfl⟩,hz⟩
    obtain ⟨x,rfl⟩ := hall z hz
    exact ⟨x,rfl⟩

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {J G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom J.X.hom] [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Coordinates on a relatively open piece of the stabilizer, before translation
by the semisimple point. -/
structure Piece (C : Subgroup (rationalPoints G)) (j : J ⟶ G) where
  U : Set (RationalLie.Space J)
  clopen : IsClopen U
  e : U → rationalPoints G
  embedding : IsClosedEmbedding e
  relative : ∃ O, IsOpen O ∧ range e = (C : Set (rationalPoints G)) ∩ O
  one : 1 ∈ range e
  stable : ∀ c ∈ C, ∀ z ∈ range e, c⁻¹ * z * c ∈ range e
  equiv : ∀ (g : rationalPoints J) (x : U), ∃ y : U,
    y.val = g • x.val ∧ e y = rationalPoints.map j g * e x * (rationalPoints.map j g)⁻¹
  unipotent : ∀ z ∈ C, unipotentPoint z → ∃ y : U, e y = z ∧
    y.val ∈ LieAlgebra.derivedSeries F (RationalLie.Space J) 1 ∧ LieTrace.NullDirection J y.val

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType J.X.hom] in
lemma chart_conj (L : Chart (Iso.refl J)) (g : rationalPoints J) (x : L.U) :
    (L.exp ⟨g⁻¹ • x.val, L.inv g x⟩).val = g⁻¹ * (L.exp x).val * g := by
  rw [← L.conj]
  change g⁻¹ * (L.exp x).val * rationalPoints.map (𝟙 J) g = _
  rw [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]

lemma exists_piece [CharZero F] (small : SmallInvariantChartStatement.{0})
    (C : Subgroup (rationalPoints G)) (j : J ⟶ G) (hj : IsClosedSubgroup j)
    (red : IsConnectedReductive J) (chart : Nonempty (Chart (Iso.refl J)))
    (emb : IsClosedEmbedding (rationalPoints.map j)) (le : (rationalPoints.map j).range ≤ C)
    (fin : Finite (C ⧸ (rationalPoints.map j).range.subgroupOf C))
    (lift : ∀ z ∈ C, unipotentPoint z → z ∈ (rationalPoints.map j).range)
    {W : Set (rationalPoints G)} (hW : W ∈ 𝓝 1) :
    ∃ P : Piece C j, ∀ z ∈ range P.e, ∃ c ∈ C, c⁻¹ * z * c ∈ W := by
  let m := rationalPoints.map j
  have hw : m ⁻¹' W ∈ 𝓝 1 := emb.continuous.continuousAt (show W ∈ 𝓝 (m 1) by rwa [map_one])
  obtain ⟨L, hsmall, hlog⟩ := small j hj red chart _ hw
  let f : L.U → rationalPoints G := fun x => m (L.exp x).val
  have hf : IsClosedEmbedding f := emb.comp
    (L.target.isClosed.isClosedEmbedding_subtypeVal.comp L.exp.isClosedEmbedding)
  have hr : range f = m '' L.V := by
    ext z
    exact ⟨by rintro ⟨x,rfl⟩; exact ⟨_,(L.exp x).property,rfl⟩,
      by rintro ⟨z,hz,rfl⟩; exact ⟨L.exp.symm ⟨z,hz⟩, by simp [f]⟩⟩
  have hle : range f ⊆ C := by rintro _ ⟨x,rfl⟩; exact le ⟨_,rfl⟩
  have hconj (g : rationalPoints J) (x : L.U) :
      f ⟨g⁻¹ • x.val, L.inv g x⟩ = (m g)⁻¹ * f x * m g := by
    simp only [f, chart_conj, map_mul, map_inv]
  have hstab : ∀ h ∈ m.range, ∀ z ∈ range f, h⁻¹ * z * h ∈ range f := by
    rintro _ ⟨g,rfl⟩ _ ⟨x,rfl⟩
    exact ⟨_,hconj g x⟩
  let D := core C (range f)
  have hd : IsClosed D := core_closed C hf.isClosed_range
  obtain ⟨O, ho, he⟩ := core_open C m (D := range f)
    (by rw [hr]; exact image_open C m emb le fin L.target.isOpen) fin hstab
  have hdo : IsOpen (f ⁻¹' D) := by
    have heq : f ⁻¹' D = f ⁻¹' O := by
      ext x
      change f x ∈ core C (range f) ↔ _
      rw [he]
      exact and_iff_right (hle (mem_range_self x))
    rw [heq]
    exact ho.preimage hf.continuous
  obtain ⟨U,hU,i,hi,hall,hem,hrange⟩ := restrict_embedding L.source hf.isEmbedding hd hdo
  have hr' : range (f ∘ i) = D := hrange.trans (inter_eq_self_of_subset_right (core_subset C _))
  have hu (z : rationalPoints G) (hz : z ∈ C) (h : unipotentPoint z) :
      ∃ y : L.U, f y = z ∧ y.val ∈ LieAlgebra.derivedSeries F (RationalLie.Space J) 1 ∧
        LieTrace.NullDirection J y.val := by
    obtain ⟨w, rfl⟩ := lift z hz h
    obtain ⟨v,hv,hdv,hn⟩ := hlog w h
    exact ⟨v, congrArg m hv, hdv, hn⟩
  have hmem (z : rationalPoints G) (hz : z ∈ C) (h : unipotentPoint z) : z ∈ D := by
    intro c
    have hc : unipotentPoint (c.val⁻¹ * z * c.val) := by simpa using h.conj c.val⁻¹
    obtain ⟨y,hy,_⟩ := hu _ (C.mul_mem (C.mul_mem (C.inv_mem c.property) hz) c.property) hc
    exact ⟨y,hy⟩
  refine ⟨⟨U,hU,f ∘ i,⟨hem,hr'.symm ▸ hd⟩,⟨O, ho, hr'.trans he⟩,?_,?_,?_,?_⟩,?_⟩
  · rw [hr']
    exact hmem 1 C.one_mem TraceFormula.Local.isUnipotentRational_one
  · rw [hr']
    exact fun _ hc _ hz => core_stable C hc hz
  · intro g x
    let y : L.U := ⟨g⁻¹⁻¹ • (i x).val, L.inv g⁻¹ (i x)⟩
    have hy : f y = (m g) * f (i x) * (m g)⁻¹ := by
      simpa only [y, map_inv, inv_inv] using hconj g⁻¹ (i x)
    have hx : f (i x) ∈ D := by rw [← hr']; exact ⟨x,rfl⟩
    have hmy : f y ∈ D := by
      rw [show f y = _ from hconj g⁻¹ (i x)]
      exact core_stable C (le ⟨g⁻¹,rfl⟩) hx
    obtain ⟨z,hz⟩ := hall y hmy
    refine ⟨z, ?_, by change f (i z) = _; rw [hz]; exact hy⟩
    rw [← hi z, hz]
    simp only [y, inv_inv, hi]
  · intro z hz h
    obtain ⟨y,hy,hdy,hny⟩ := hu z hz h
    obtain ⟨x,hx⟩ := hall y (hy.symm ▸ hmem z hz h)
    refine ⟨x, by change f (i x) = z; rwa [hx], ?_⟩
    rw [← hi x, hx]
    exact ⟨hdy,hny⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨g,hg⟩ := hsmall _ (L.exp (i x)).property
    refine ⟨m g,le ⟨g,rfl⟩,?_⟩
    change m (g⁻¹ * (L.exp (i x)).val * g) ∈ W at hg
    rwa [map_mul, map_mul, map_inv] at hg

end Langlands.Stabilization.Local.WeightedPadic.SliceTopology
