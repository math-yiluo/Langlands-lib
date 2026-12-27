import Langlands.Endoscopy.Weighted.PairedRealization
import Langlands.Endoscopy.Weighted.PairedTraceScale
import Langlands.Endoscopy.Weighted.IntegralDualLattice

/-! # Covolumes of the paired projected relation lattices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Submodule MeasureTheory
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 170000
set_option maxRecDepth 13000

variable {ι X W : Type*} [PartialOrder ι] [OrderBot ι] [AddCommGroup X]
  [AddCommGroup W] [Module ℚ W] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {G : LeviSpaces ι V}

namespace CenterPresentation

omit [Module ℚ W] in
theorem finite_saturatedImage [Module.Finite ℤ X] (P : CenterPresentation ι X W) (L : ι) :
    Module.Finite ℤ (P.saturatedImage L) := by
  let A := latticeSaturation (P.relations L)
  have : Module.Finite ℤ A := inferInstanceAs (Module.Finite ℤ A.toIntSubmodule)
  let f : A →+ P.saturatedImage L := (P.q.comp A.subtype).codRestrict _ (fun x => ⟨x, x.property, rfl⟩)
  refine Module.Finite.of_surjective f.toIntLinearMap ?_
  rintro ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, hx⟩, rfl⟩

namespace Realization
variable {P : CenterPresentation ι X W} (R : P.Realization G) (L : ι)

/-- Real coordinates of a point of the common rational comparison space. -/
def embed : W →+ V := R.f.toAddMonoidHom.comp (TensorProduct.mk ℚ ℝ W 1).toAddMonoidHom

theorem embed_injective : Function.Injective R.embed :=
  R.inj.comp (Module.Flat.tensorProduct_mk_injective ℚ W ℝ)

/-- Realize an integral subgroup in the relative space for `L`. -/
def inFace (A : AddSubgroup W) : Submodule ℤ (G.relative L) :=
  ((A.map R.embed).comap (G.relative L).subtype.toAddMonoidHom).toIntSubmodule

private theorem span_le_of_index {A B : AddSubgroup W} (hi : A.relIndex B ≠ 0) :
    span ℝ (R.embed '' (B : Set W)) ≤ span ℝ (R.embed '' (A : Set W)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x, hx, rfl⟩
  have h := A.nsmul_relIndex_mem hx
  have hs : R.embed (A.relIndex B • x) ∈ span ℝ (R.embed '' (A : Set W)) :=
    subset_span ⟨_, h, rfl⟩
  rwa [map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_mem_iff _ (Nat.cast_ne_zero.mpr hi)] at hs

theorem span_embed (A : AddSubgroup W) (ha : A.Commensurable (P.lattice L)) :
    span ℝ (R.embed '' (A : Set W)) = G.relative L := by
  have he : span ℝ (R.embed '' (P.lattice L : Set W)) = G.relative L := by
    have h := R.image L
    rw [baseChange_span, map_span, Set.image_image] at h
    exact h
  rw [← he]
  exact le_antisymm (R.span_le_of_index ha.2.relIndex_ne_zero)
    (R.span_le_of_index ha.1.relIndex_ne_zero)

private theorem image_eq (A : AddSubgroup W) (ha : A.Commensurable (P.lattice L)) :
    (R.inFace L A).toAddSubgroup.map (G.relative L).subtype.toAddMonoidHom = A.map R.embed := by
  rw [inFace, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.map_comap_eq]
  apply inf_eq_right.mpr
  rintro _ ⟨x, hx, rfl⟩
  have h : R.embed x ∈ G.relative L := by
    rw [← R.span_embed L A ha]
    exact subset_span ⟨x, hx, rfl⟩
  exact ⟨⟨_, h⟩, rfl⟩

theorem basis (A : AddSubgroup W) [Module.Finite ℤ A] (ha : A.Commensurable (P.lattice L)) :
    HasLatticeBasis (R.inFace L A) := by
  classical
  let _ : Module.IsTorsionFree ℤ W := Module.IsTorsionFree.trans ℚ
  let _ : Module.IsTorsionFree ℤ A := inferInstanceAs (Module.IsTorsionFree ℤ A.toIntSubmodule)
  obtain ⟨n, b⟩ : Σ n, Module.Basis (Fin n) ℤ A := Module.basisOfFiniteTypeTorsionFree'
  let f : A →ₗ[ℤ] ↥(G.relative L) := (R.embed.comp A.subtype).toIntLinearMap.codRestrict
      ((G.relative L).restrictScalars ℤ) (by
    intro x
    change R.embed x.val ∈ G.relative L
    rw [← R.span_embed L A ha]
    exact subset_span ⟨x.val, x.property, rfl⟩)
  let v := f ∘ b
  have hi : LinearIndependent ℝ v := by
    apply LinearIndependent.of_comp (G.relative L).subtype
    have hb : LinearIndependent ℚ (fun i => (b i).val) := by
      apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
      exact b.linearIndependent.map' A.subtype.toIntLinearMap
        (LinearMap.ker_eq_bot.mpr A.subtype_injective)
    exact (Module.Flat.linearIndependent_one_tmul (S := ℝ) hb).map' R.f
      (LinearMap.ker_eq_bot.mpr R.inj)
  have hz : span ℤ (Set.range v) = R.inFace L A := by
    rw [show Set.range v = f '' Set.range b from Set.range_comp _ _, ← map_span,
      b.span_eq, Submodule.map_top]
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.val, x.property, rfl⟩
    · rintro ⟨x, hx, hy⟩
      exact ⟨⟨x, hx⟩, Subtype.ext hy⟩
  have hr : span ℝ (Set.range v) = ⊤ := by
    have hs : (G.relative L).subtype '' (R.inFace L A : Set (G.relative L)) =
        R.embed '' (A : Set W) := congrArg SetLike.coe (R.image_eq L A ha)
    apply map_injective_of_injective (G.relative L).subtype_injective
    rw [← span_span_of_tower (R := ℤ), hz, map_span, hs, R.span_embed L A ha,
      Submodule.map_top, range_subtype]
  exact ⟨n, Module.Basis.mk hi hr.ge, by simpa only [Module.Basis.coe_mk] using hz⟩

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

theorem covolume_ratio {K A : AddSubgroup W} [Module.Finite ℤ A]
    (hk : K.Commensurable (P.lattice L)) (ha : A.Commensurable (P.lattice L)) (h : K ≤ A) :
    ZLattice.covolume (R.inFace L K) / ZLattice.covolume (R.inFace L A) =
      (K.relIndex A : ℝ) := by
  have : Module.Finite ℤ K := Module.Finite.of_injective (AddSubgroup.inclusion h).toIntLinearMap
    (AddSubgroup.inclusion_injective h)
  have hi : R.inFace L K ≤ R.inFace L A := AddSubgroup.comap_mono (AddSubgroup.map_mono h)
  have hr : (R.inFace L K).toAddSubgroup.relIndex (R.inFace L A).toAddSubgroup = K.relIndex A := by
    rw [← AddSubgroup.relIndex_map_map_of_injective
      (f := (G.relative L).subtype.toAddMonoidHom) _ _ (G.relative L).subtype_injective,
      R.image_eq L K hk, R.image_eq L A ha, AddSubgroup.relIndex_map_map_of_injective _ _
        R.embed_injective]
  rw [← hr]
  obtain ⟨_, b, hb⟩ := R.basis L K hk
  obtain ⟨_, c, hc⟩ := R.basis L A ha
  rw [← hb, ← hc] at hi ⊢
  exact ZLattice.covolume_div_covolume_eq_relIndex' _ _ hi

end Realization

theorem saturatedImage_commensurable [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : CenterPresentation ι X W) (L : ι) :
    (P.saturatedImage L).Commensurable (P.lattice L) :=
  ⟨AddSubgroup.isFiniteRelIndex_of_le_left (P.lattice L) (P.lattice_le_saturatedImage L),
    ⟨P.index_ne_zero L⟩⟩

end CenterPresentation

namespace PairedInterval
variable [OrderTop ι] {Γ : Type*} [Group Γ] [Finite Γ] {A B : BasedDatum}
  {ψ : Isogeny A B} {ρ : CommonAction ψ Γ} {M : LeviPair ρ}
  (I : PairedInterval M ι)

theorem common_commensurable (L : ι) :
    (I.commonLattice L).Commensurable (I.first.lattice L) := by
  refine ⟨⟨?_⟩, AddSubgroup.isFiniteRelIndex_of_le_right (I.first.lattice L)
    (show I.commonLattice L ≤ I.first.lattice L from inf_le_left)⟩
  rw [commonLattice, AddSubgroup.inf_relIndex_left]
  exact (I.commensurable L).1.relIndex_ne_zero

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (R : I.first.Realization G)

/-- Both ratios use the same unit of volume in the very same relative space. -/
theorem covolumes (L : ι) :
    ZLattice.covolume (R.inFace L (I.commonLattice L)) /
        ZLattice.covolume (R.inFace L (I.first.saturatedImage L)) =
      ((I.commonLattice L).relIndex (I.first.saturatedImage L) : ℝ) ∧
    ZLattice.covolume (R.inFace L (I.commonLattice L)) /
        ZLattice.covolume (R.inFace L (I.second.saturatedImage L)) =
      ((I.commonLattice L).relIndex (I.second.saturatedImage L) : ℝ) := by
  have := I.first.finite_saturatedImage L
  have := I.second.finite_saturatedImage L
  exact ⟨R.covolume_ratio L (I.common_commensurable L) (I.first.saturatedImage_commensurable L)
      (le_trans inf_le_left (I.first.lattice_le_saturatedImage L)),
    R.covolume_ratio L (I.common_commensurable L)
      ((I.second.saturatedImage_commensurable L).trans (I.commensurable L))
      (le_trans inf_le_right (I.second.lattice_le_saturatedImage L))⟩

end PairedInterval
end Langlands.Endoscopy.Weighted
