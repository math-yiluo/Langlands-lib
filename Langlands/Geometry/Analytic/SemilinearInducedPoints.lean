import Langlands.Geometry.Analytic.SemilinearInducedSpace
import Langlands.Geometry.Analytic.InducedSpacePoints

/-! # Underlying points of the semilinear coset-copy action -/

noncomputable section

open CategoryTheory Filter Opposite Set
open scoped Topology

universe u v z

namespace Langlands.Analytic.SpaceOverField.SemilinearInduction

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizedSaturationEquivalence
  localizedSaturationEquivalence_spaceFunctor)
open PresentedAffinoidAlgebra.InducedAction (correction correction_coe correction_spec)

set_option backward.isDefEq.respectTransparency false

variable {K : CompleteUltrametricField.{u}} {J : Type z}
  (A : J → K.CompatibleAnalyticCategory.{u, max z v})

private def unionHomeomorph :
    underlyingSpaceFunctor.{u, max z v}.obj (fixedFieldUnion.{u, v, z} A) ≃ₜ
      (Σ j, underlyingSpaceFunctor.{u, max z v}.obj (withField.{u, max z v} K (A j))) :=
  TopCat.homeoOfIso
    (SaturatedAtlasPresentation.localizedSpaceFunctor.mapIso (fixedFieldCofanIso.{u, v, z} A))

private theorem unionHomeomorph_inclusion (j : J)
    (x : underlyingSpaceFunctor.{u, max z v}.obj (withField.{u, max z v} K (A j))) :
    unionHomeomorph A (underlyingSpaceFunctor.{u, max z v}.map
      (fixedFieldUnionInclusion.{u, v, z} A j) x) = ⟨j, x⟩ := by
  let E := localizedSaturationEquivalence.{u, max u z v} (K := K.carrier)
  let S := SaturatedAtlasPresentation.localizedSpaceFunctor (K := K.carrier)
  let F := CompleteUltrametricField.underlyingSpace.{u, max z v} K
  let i := (fixedFieldCofan.{u, v, z} A).inj j
  have hi : S.map (E.functor.map i) = F.map i :=
    Functor.congr_hom localizedSaturationEquivalence_spaceFunctor i
  have hs := congrArg S.map (map_fixedFieldCofan_inj A j)
  rw [Functor.map_comp] at hs
  change S.map (E.functor.map i) ≫ S.map (fixedFieldCofanIso.{u, v, z} A).hom = _ at hs
  rw [hi] at hs
  change S.map (fixedFieldCofanIso.{u, v, z} A).hom
    (underlyingSpaceFunctor.{u, max z v}.map ((fixedFieldAnalyticInclusion.{u, max z v} K).map i) x) = _
  rw [underlyingSpaceFunctor_map_fixedFieldAnalyticInclusion]
  change (F.map i ≫ S.map (fixedFieldCofanIso.{u, v, z} A).hom) x = _
  rw [hs]
  exact SaturatedAtlasPresentation.localizedSigmaCofan_inj_space_apply
    (fun j => E.functor.obj (A j)) j x

variable {G : Type z} [Group G] (H : Subgroup G)
  (X : K.CompatibleAnalyticCategory.{u, max z v}) (χ : G →* Aut (op K))
  (ρ : H →* Aut (withField.{u, max z v} K X))
  (hχ : ∀ h : H, fieldProjection.{u, max z v}.map (ρ h).asIso.hom = (χ (h : G)).asIso.hom)

private abbrev pointsOver (B : K.CompatibleAnalyticCategory.{u, v}) :=
  underlyingSpaceFunctor.{u, v}.obj (withField.{u, v} K B)

private def twistPoints (c : G ⧸ H) :
    pointsOver.{u, max z v} X ≃ₜ pointsOver.{u, max z v} (twistedCopies H X χ c) :=
  TopCat.homeoOfIso (underlyingSpaceFunctor.{u, max z v}.mapIso (twist H X χ c))

private def sigmaHomeomorph {I : Type*} {S T : I → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, TopologicalSpace (T i)]
    (e : ∀ i, S i ≃ₜ T i) : (Σ i, S i) ≃ₜ (Σ i, T i) where
  toEquiv := Equiv.sigmaCongrRight fun i => (e i).toEquiv
  continuous_toFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).continuous
  continuous_invFun := continuous_sigma fun i => continuous_sigmaMk.comp (e i).symm.continuous

private theorem sigmaHomeomorph_apply {I : Type*} {S T : I → Type*}
    [∀ i, TopologicalSpace (S i)] [∀ i, TopologicalSpace (T i)]
    (e : ∀ i, S i ≃ₜ T i) (i : I) (x : S i) :
    sigmaHomeomorph e ⟨i, x⟩ = ⟨i, e i x⟩ := rfl

/-- The points of the semilinear induced space are the topological sum of
the original space's points indexed by cosets. -/
def copiesHomeomorph :
    (Σ _ : G ⧸ H, pointsOver.{u, max z v} X) ≃ₜ underlyingSpaceFunctor.{u, max z v}.obj (space H X χ) :=
  (sigmaHomeomorph (twistPoints H X χ)).trans (unionHomeomorph (twistedCopies H X χ)).symm

/-- The induced space is Hausdorff if the original space is Hausdorff. -/
theorem t2Space_inducedPoints [T2Space (pointsOver.{u, max z v} X)] :
    T2Space (underlyingSpaceFunctor.{u, max z v}.obj (space H X χ)) :=
  (copiesHomeomorph H X χ).t2Space

/-- Each actual copy inclusion is an open embedding on analytic points. -/
theorem isOpenEmbedding_copy (c : G ⧸ H) :
    Topology.IsOpenEmbedding
      (⇑(underlyingSpaceFunctor.{u, max z v}.map (copy H X χ c))) := by
  let e := unionHomeomorph (twistedCopies H X χ)
  have he : (⇑(underlyingSpaceFunctor.{u, max z v}.map (copy H X χ c))) =
      fun x => e.symm ⟨c, x⟩ := by
    funext x
    exact e.injective ((unionHomeomorph_inclusion (twistedCopies H X χ) c x).trans
      (e.apply_symm_apply ⟨c, x⟩).symm)
  rw [he]
  exact e.symm.isOpenEmbedding.comp (Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_sigmaMk sigma_mk_injective isOpenMap_sigmaMk)

theorem copiesHomeomorph_apply (c : G ⧸ H) (x : pointsOver.{u, max z v} X) :
    copiesHomeomorph H X χ ⟨c, x⟩ =
      underlyingSpaceFunctor.{u, max z v}.map ((twist H X χ c).hom ≫ copy H X χ c) x := by
  rw [copiesHomeomorph, Homeomorph.trans_apply, sigmaHomeomorph_apply]
  let e := unionHomeomorph (twistedCopies H X χ)
  apply e.injective
  change e (e.symm ⟨c, twistPoints H X χ c x⟩) = _
  rw [Homeomorph.apply_symm_apply, Functor.map_comp]
  exact (unionHomeomorph_inclusion (twistedCopies H X χ) c (twistPoints H X χ c x)).symm

/-- In the coset coordinates an operator acts by translation of the coset
and by the original subgroup correction on the point. -/
theorem actionMap_copiesHomeomorph (g : G) (c : G ⧸ H) (x : pointsOver.{u, max z v} X) :
    underlyingSpaceFunctor.{u, max z v}.map (actionMap H X χ ρ hχ g) (copiesHomeomorph H X χ ⟨c, x⟩) =
      copiesHomeomorph H X χ
        ⟨g • c, underlyingSpaceFunctor.{u, max z v}.map (ρ (correction H g c)).asIso.hom x⟩ := by
  rw [copiesHomeomorph_apply, copiesHomeomorph_apply, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp]
  rw [Category.assoc, copy_actionMap, actionLeg, Iso.hom_inv_id_assoc]

section Continuity

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Near the identity, a fixed coset is stabilized and its subgroup
correction obeys any prescribed identity-neighbourhood condition. -/
theorem eventually_cosetCorrection (hH : IsOpen (H : Set G))
    (c : G ⧸ H) {P : H → Prop} (hP : ∀ᶠ h in 𝓝 (1 : H), P h) :
    ∀ᶠ g in 𝓝 (1 : G), g • c = c ∧ P (correction H g c) := by
  have h1 : Subtype.val '' {h : H | P h} ∈ 𝓝 ((1 : H) : G) :=
    hH.isOpenMap_subtype_val.image_mem_nhds hP
  have hcont : Continuous fun g : G => c.out⁻¹ * g * c.out := by fun_prop
  have hpre : (fun g : G => c.out⁻¹ * g * c.out) ⁻¹' (Subtype.val '' {h : H | P h}) ∈ 𝓝 (1 : G) := by
    apply hcont.continuousAt.preimage_mem_nhds
    have he : c.out⁻¹ * 1 * c.out = ((1 : H) : G) := by simp
    rw [he]
    exact h1
  filter_upwards [hpre] with g hg
  obtain ⟨h, hhP, hh⟩ := hg
  have hgc : g • c = c := by
    rw [← MulAction.Quotient.coe_smul_out H g c, smul_eq_mul]
    conv_rhs => rw [← QuotientGroup.out_eq' c]
    rw [QuotientGroup.eq]
    have he : (g * c.out)⁻¹ * c.out = (h : G)⁻¹ := by
      rw [hh]
      group
    exact he.symm ▸ H.inv_mem h.2
  have hcorr : correction H g c = h := by
    apply Subtype.ext
    rw [correction_coe, hgc]
    exact (mul_assoc c.out⁻¹ g c.out).symm.trans hh.symm
  exact ⟨hgc, hcorr.symm ▸ hhP⟩

@[instance_reducible]
private def originalPointAction : MulAction H (pointsOver.{u, max z v} X) where
  smul h x := underlyingSpaceFunctor.{u, max z v}.map (ρ h).asIso.hom x
  one_smul x := by
    change underlyingSpaceFunctor.{u, max z v}.map (ρ 1).asIso.hom x = x
    rw [map_one]
    exact congrArg (fun f : pointsOver.{u, max z v} X ⟶ pointsOver.{u, max z v} X => f x)
      (CategoryTheory.Functor.map_id underlyingSpaceFunctor.{u, max z v} _)
  mul_smul h k x := by
    change underlyingSpaceFunctor.{u, max z v}.map (ρ (h * k)).asIso.hom x =
      underlyingSpaceFunctor.{u, max z v}.map (ρ h).asIso.hom
        (underlyingSpaceFunctor.{u, max z v}.map (ρ k).asIso.hom x)
    rw [map_mul, ← autHom_comp, Functor.map_comp]
    rfl

/-- For an open subgroup, joint continuity of the original point action
gives joint continuity of the induced action on analytic points. -/
theorem continuous_actionMap_points (hH : IsOpen (H : Set G))
    (hρ : Continuous fun p : H × pointsOver.{u, max z v} X =>
      underlyingSpaceFunctor.{u, max z v}.map (ρ p.1).asIso.hom p.2) :
    Continuous fun p : G × underlyingSpaceFunctor.{u, max z v}.obj (space H X χ) =>
      underlyingSpaceFunctor.{u, max z v}.map (actionMap H X χ ρ hχ p.1) p.2 := by
  let := originalPointAction H X ρ
  let : ContinuousSMul H (pointsOver.{u, max z v} X) := ⟨hρ⟩
  let b := TopologicalInduction.cosetCopiesHomeomorph (X := pointsOver.{u, max z v} X) H hH
  let e := b.symm.trans (copiesHomeomorph H X χ)
  have he (g : G) (z : TopologicalInduction.Space H (pointsOver.{u, max z v} X)) :
      e (g • z) = underlyingSpaceFunctor.{u, max z v}.map (actionMap H X χ ρ hχ g) (e z) := by
    obtain ⟨⟨c, x⟩, rfl⟩ := b.surjective z
    rw [show g • b ⟨c, x⟩ = b ⟨g • c, correction H g c • x⟩ from
      TopologicalInduction.smul_cosetCopiesHomeomorph H hH g c (g • c)
        (correction H g c) (correction_spec H g c) x]
    change copiesHomeomorph H X χ (b.symm (b ⟨g • c, correction H g c • x⟩)) = _
    simp only [e, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    exact (actionMap_copiesHomeomorph H X χ ρ hχ g c x).symm
  refine (e.continuous.comp (continuous_smul.comp
    (continuous_id.prodMap e.symm.continuous))).congr ?_
  rintro ⟨g, x⟩
  change e (g • e.symm x) = _
  rw [he, Homeomorph.apply_symm_apply]

end Continuity

end Langlands.Analytic.SpaceOverField.SemilinearInduction
