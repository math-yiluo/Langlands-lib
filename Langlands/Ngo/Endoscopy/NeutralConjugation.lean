import Langlands.Ngo.Endoscopy.Conjugation
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.RegularMatrixProductSemisimple
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.HomConjugacy

/-! # Restriction of conjugation to the neutral centralizer -/

noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.GroupScheme SemidirectProduct

variable {D : BasedDatum.{0,0,0}} {κ : DualTorus D} {b : (kappaRootDatum D κ).Base}
  {i : complexDual (kappaDatum D κ b) ⟶ complexDual D}

/-- The scheme automorphism gives conjugation on the identity factor of the extension. -/
theorem dualConjugation_inl (z : ExtendedDual D) (x : DualPoints D) :
    inl (x ≫ (dualConjugation D z).asIso.hom.hom.hom) = z * inl x * z⁻¹ := by
  rw [dualConjugation_hom, Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom]
  rw [show (complexDual D).constantPoint z.left (𝟙_ (Over _)) = z.left from
    constantPoint_self _ _]
  change inl (z.left * dualPointAction D z.right x * z.left⁻¹) = _
  rw [map_mul, map_inv, map_mul, inl_aut, map_inv]
  conv_rhs => rw [← inl_left_mul_inr_right z]
  group

namespace IsDualNeutralEmbedding

variable (hi : IsDualNeutralEmbedding D κ b i)
include hi

theorem mono_hom : Mono i.hom.hom := by
  obtain ⟨_, C, j, _, hj, hs, ha, e, rfl⟩ := hi
  have := hj.mono_overHom
  have := (IdentityComponent.isClosedSubgroup_identityComponentι C).mono_overHom
  rw [Grp.comp_hom_hom, Grp.comp_hom_hom]
  infer_instance

theorem on_torus (t : DualTorus D) :
    dualNeutralPoints D κ b i (dualSection (kappaDatum D κ b) t) = extendedSection D t := by
  change inl ((dualTorusSections D t ≫ (dualTorusInclusion (kappaDatum D κ b)).hom.hom) ≫
    i.hom.hom) = _
  exact congrArg (inl (φ := dualPointAction D)) ((Category.assoc _ _ _).trans
    (congrArg (fun f => dualTorusSections D t ≫ f.hom.hom) hi.1))

/-- Restriction through any identification of the actual identity component. -/
theorem exists_restriction (z : extendedCentralizer D κ) :
    ∃ E : complexDual (kappaDatum D κ b) ≅ complexDual (kappaDatum D κ b),
      E.hom ≫ i = i ≫ (dualConjugation D z.val).asIso.hom := by
  have hz : dualSection D κ ≫ (dualConjugation D z.val).asIso.hom.hom.hom = dualSection D κ := by
    apply inl_injective (φ := dualPointAction D)
    rw [dualConjugation_inl, mul_inv_eq_iff_eq_mul]
    exact Subgroup.mem_centralizer_singleton_iff.mp z.property
  obtain ⟨_, C, j, hj, _, hs, ha, e, rfl⟩ := hi
  have hj' := isRepresentedBy_pointCentralizer_comp_iso hj (dualConjugation D z.val).asIso
  rw [hz] at hj'
  refine ⟨e ≪≫ hj'.identityComponentIso hj ≪≫ e.symm, ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
  rw [hj'.identityComponentIso_hom_comp hj]

/-- The image of the neutral model is stable under the whole extended centralizer. -/
theorem normal : (dualNeutralSubgroup D κ b i).Normal := by
  constructor
  rintro _ ⟨x, hx⟩ z
  obtain ⟨E, hE⟩ := hi.exists_restriction z
  refine ⟨x ≫ E.hom.hom.hom, ?_⟩
  change inl ((x ≫ E.hom.hom.hom) ≫ i.hom.hom) = z.val * _ * z.val⁻¹
  rw [Category.assoc, ← Grp.comp_hom_hom, hE, Grp.comp_hom_hom, ← Category.assoc,
    dualConjugation_inl]
  exact congrArg (fun y => z.val * y * z.val⁻¹) hx

end IsDualNeutralEmbedding

end Langlands.Ngo
