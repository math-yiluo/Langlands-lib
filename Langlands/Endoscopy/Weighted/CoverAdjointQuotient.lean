import Langlands.Endoscopy.Weighted.CoverSpecialIsogeny
import Langlands.GroupScheme.Adjoint.RelativeExistenceProof
import Langlands.GroupScheme.Adjoint.RelativeReductivity
import Langlands.GroupScheme.Adjoint.SourceIsomorphismTransport
import Langlands.GroupScheme.CentralSurjection.DerivedMap
import Langlands.GroupScheme.IntegralModel.GenericRigidity
import Langlands.GroupScheme.Reductive.FiniteProductHomKernel
import Langlands.GroupScheme.Torus.CentralRigidityReduction

/-! # Extending the adjoint quotient along the simply connected cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.CoverLieMotion
open GroupScheme
universe u
set_option maxRecDepth 4096

section Field
variable {K : Type u} [Field K] {G D H A : GroupScheme (Spec (CommRingCat.of K))}

/-- A central isogeny of semisimple groups with adjoint target realizes the
    full adjoint quotient, including the scheme universal property. -/
theorem adjoint_of_isogeny {f : H ⟶ A} (hf : IsCentralIsogeny f) (hH : IsSemisimple H)
    (hA : IsAdjoint A) : IsAdjointQuotient f := by
  let : Flat f.hom.hom.left := hf.flat
  let : Surjective f.hom.hom.left := hf.surjective
  refine isAdjointQuotient_of_fppf_kernel_range f hH.isConnectedReductive
    hA.isSemisimple.isConnectedReductive hA.center_eq_bot hf.flat hf.surjective
    hf.locallyOfFinitePresentation (le_antisymm hf.kernel_range_le_center ?_)
  intro T x hx
  apply (mem_range_kernelι_iff f x).mpr
  have h := mem_center_comp_of_flat_surjective f hx
  rw [hA.center_eq_bot] at h
  exact Subgroup.mem_bot.mp (show x ≫ f.hom.hom ∈ (⊥ : Subgroup (T ⟶ A.X)) from h)

/-- Restrict the quotient to the derived group, then pull it back to the
    simply connected cover. Perfectness controls both steps. -/
theorem cover_isogeny {d : D ⟶ G} {π : H ⟶ D} (c : IsSimplyConnectedDerivedCover d π)
    {p : G ⟶ A} (hp : IsAdjointQuotient p) : IsCentralIsogeny ((π ≫ d) ≫ p) := by
  have hs := hp.isAdjoint.isSemisimple
  have hid : IsDerivedSubgroup (𝟙 A) :=
    ⟨(derivedSubgroup_total_admissible A).1,
      (SubgroupFunctor.range_id A).trans (semisimplePerfect K A hs).symm⟩
  have : Surjective p.hom.hom.left := hp.surjective
  have hm := c.isDerivedSubgroup.isCentralIsogeny_map hid p hp.isConnectedReductive
    hs.isConnectedReductive hp.kernelCenter.isCentral
  have he : d ≫ p = c.isDerivedSubgroup.map hid p := by
    simpa only [Category.comp_id] using (c.isDerivedSubgroup.map_comp hid p).symm
  rw [Category.assoc, he]
  exact IsCentralIsogeny.comp_of_derivedSubgroup_eq_top
    (semisimplePerfect K H c.isSimplyConnectedCover.isSimplyConnected.isSemisimple)
    c.isSimplyConnectedCover.isCentralIsogeny hm

end Field

section Integral
variable {R : Type u} [CommRing R] [IsDomain R] (K : Type u) [Field K]
  [Algebra R K] [IsFractionRing R K] {G A B : GroupScheme (Spec (CommRingCat.of R))}

/-- Two homomorphisms with the same generic adjoint quotient have the same
    kernel when both are flat. This direction needs flatness only for `f`. -/
private theorem kernel_le {f : G ⟶ A} {g : G ⟶ B} (hf : Flat f.hom.hom.left)
    (hB : IsReductive B)
    (h₁ : IsAdjointQuotient ((GroupScheme.baseChange (Spec.algebraMap R K)).map f))
    (h₂ : IsAdjointQuotient ((GroupScheme.baseChange (Spec.algebraMap R K)).map g)) :
    SubgroupFunctor.range (kernelι f) ≤ SubgroupFunctor.range (kernelι g) := by
  have : Flat (kernel f).X.hom := MorphismProperty.of_isPullback (kernel_isPullback_scheme f) hf
  have : IsAffineHom B.X.hom := hB.isAffineHom
  have hk : kernelι f ≫ f = 0 := by
    apply Grp.hom_ext
    change (kernelι f).hom.hom ≫ f.hom.hom = 1
    exact (mem_range_kernelι_iff f _).mp ⟨𝟙 _, Category.id_comp (kernelι f).hom.hom⟩
  have he : (GroupScheme.baseChange (Spec.algebraMap R K)).map (kernelι f ≫ g) =
      (GroupScheme.baseChange (Spec.algebraMap R K)).map (0 : kernel f ⟶ B) := by
    rw [Functor.map_comp, ← h₁.comp_quotientIso_hom h₂, ← Category.assoc,
      ← Functor.map_comp, hk, CentralRigidity.baseChange_map_zero,
      CentralRigidity.baseChange_map_zero, Limits.zero_comp]
  have h : (kernelι f).hom.hom ≫ g.hom.hom = 1 :=
    Langlands.AbelianScheme.genericFibre_map_injective K (congrArg (fun x => x.hom.hom) he)
  rintro T _ ⟨y, rfl⟩
  apply (mem_range_kernelι_iff g _).mpr
  change T ⟶ (kernel f).X at y
  change (y ≫ (kernelι f).hom.hom) ≫ g.hom.hom = 1
  rw [Category.assoc, h, MonObj.comp_one]

/-- A homomorphism between reductive models over a DVR that is a central
    isogeny onto the adjoint generic fibre is the relative adjoint quotient. -/
theorem relative_of_generic [IsDiscreteValuationRing R] {f : G ⟶ A}
    (hG : IsReductive G) (hA : IsReductive A)
    (hf : IsAdjointQuotient ((GroupScheme.baseChange (Spec.algebraMap R K)).map f))
    (hi : IsIsogeny ((GroupScheme.baseChange (Spec.algebraMap R K)).map f)) :
    IsRelativeAdjointQuotient f := by
  obtain ⟨B, g, ha, hg⟩ := relativeAdjointQuotientExistence _ G hG
  have : IsAffineHom B.X.hom := ha
  have hg' := hg.isRelativeAdjointQuotient hG
  have h₂ := hg'.fieldQuotient (Spec.algebraMap R K)
  have h := isIsogeny_of_generic K f hG hA hi
  have : Smooth G.X.hom := hG.smooth
  have : Smooth A.X.hom := hA.smooth
  refine ⟨hG, hA, h.2.1, h.2.2, ?_, ?_⟩
  · have : LocallyOfFiniteType (f.hom.hom.left ≫ A.X.hom) := by
      rw [Over.w]
      infer_instance
    have : LocallyOfFiniteType f.hom.hom.left := locallyOfFiniteType_of_comp _ A.X.hom
    have : IsLocallyNoetherian A.X.left := LocallyOfFiniteType.isLocallyNoetherian A.X.hom
    exact LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  · rw [← hg.2.2.2]
    exact le_antisymm (kernel_le K h.2.1 hg'.isReductive_target hf h₂)
      (kernel_le K hg.1 hA h₂ hf)

end Integral

section Models
variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
  [IsFractionRing R K] {G D H : GroupScheme (Spec (CommRingCat.of K))}
  {A : GroupScheme (Spec (CommRingCat.of R))}
  {M : IntegralModel R K G} {N : IntegralModel R K H} {p : M.group ⟶ A}

/-- Identify the source of the generic quotient with the prescribed group. -/
theorem model_quotient (hp : IsRelativeAdjointQuotient p) :
    IsAdjointQuotient (M.genericIso.inv ≫
      (GroupScheme.baseChange (Spec.algebraMap R K)).map p) := by
  have hs := (hp.baseChange (Spec.algebraMap R K)).precompose M.genericIso.symm
  have hq := hp.fieldQuotient (Spec.algebraMap R K)
  exact isAdjointQuotient_of_fppf _ (IsConnectedReductive.of_iso M.genericIso.symm
    hq.isConnectedReductive) hq.isAdjoint hs.isQuotient.1 hs.isQuotient.2.1
    hs.isQuotient.2.2.1 hs.kernelCenter

/-- Any extension of the covering homomorphism to reductive DVR models
    identifies their two relative adjoint quotients. -/
theorem cover_quotient [IsDiscreteValuationRing R] {d : D ⟶ G} {π : H ⟶ D}
    (c : IsSimplyConnectedDerivedCover d π) (j : N.Hom M (π ≫ d))
    (hN : IsReductive N.group) (hp : IsRelativeAdjointQuotient p) :
    IsRelativeAdjointQuotient (j.hom ≫ p) := by
  have hq := model_quotient (M := M) hp
  have hi := (cover_isogeny c hq).iso_comp N.genericIso
  have he : IsCentralIsogeny ((GroupScheme.baseChange (Spec.algebraMap R K)).map
      (j.hom ≫ p)) := by
    rw [Functor.map_comp]
    rw [← Category.assoc, ← j.generic_comm, Category.assoc, Iso.hom_inv_id_assoc] at hi
    exact hi
  have hs := IsSemisimple.of_iso N.genericIso c.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  exact relative_of_generic K hN hp.isReductive_target (adjoint_of_isogeny he hs hq.isAdjoint)
    he.isIsogeny

variable [IsDiscreteValuationRing R] {d : D ⟶ G} {π : H ⟶ D}
    (c : IsSimplyConnectedDerivedCover d π) (j : N.Hom M (π ≫ d))
    (hN : IsReductive N.group) (hp : IsRelativeAdjointQuotient p)
    {B : GroupScheme (Spec (CommRingCat.of K))} {a : H ⟶ B} (ha : IsAdjointQuotient a)

/-- Identify the generic fibre of the relative quotient of the original model
    with a prescribed adjoint quotient of the simply connected cover. -/
def coverQuotientIso : (GroupScheme.baseChange (Spec.algebraMap R K)).obj A ≅ B :=
  (model_quotient (M := N) (cover_quotient c j hN hp)).quotientIso ha

theorem coverQuotientIso_comp :
    (π ≫ d) ≫ M.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map p ≫
      (coverQuotientIso c j hN hp ha).hom = a := by
  have hj : (π ≫ d) ≫ M.genericIso.inv =
      N.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map j.hom := by
    apply (cancel_mono M.genericIso.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, j.generic_comm,
      Iso.inv_hom_id_assoc]
  refine Eq.trans ?_ ((model_quotient (M := N) (cover_quotient c j hN hp)).comp_quotientIso_hom ha)
  change _ = (N.genericIso.inv ≫ (GroupScheme.baseChange (Spec.algebraMap R K)).map
    (j.hom ≫ p)) ≫ (coverQuotientIso c j hN hp ha).hom
  rw [← Category.assoc _ M.genericIso.inv, hj, Functor.map_comp]
  simp only [Category.assoc]

end Models
end Langlands.Endoscopy.Weighted.CoverLieMotion
