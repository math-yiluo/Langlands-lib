import Langlands.AbelianScheme.CommutativeChevalleyStatement
import Langlands.AbelianScheme.CommutativeAffinenessCriterionStatement
import Langlands.GroupScheme.SmoothCommutativeSubgroupQuotient
import Langlands.GroupScheme.ProperQuotientTower
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.FiniteTypeIdentityComponent
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import Langlands.AbelianScheme.ChevalleyKernelIdentityComponent

/-! # Chevalley's theorem for commutative groups from the affineness criterion -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.GroupScheme

/-- The affineness criterion implies Chevalley's theorem for smooth connected commutative
groups over algebraically closed fields. -/
def CommutativeChevalleyReductionStatement : Prop :=
  CommutativeAffinenessCriterionStatement.{u} → CommutativeChevalleyStatement.{u}

/-- A homomorphism of commutative group schemes is zero when its group-object
homomorphism is the zero morphism. -/
theorem eq_zero_of_groupHom_eq_zero {S : Scheme.{u}} {G H : CommGroupScheme S} (f : G ⟶ H)
    (hf : CommGroupScheme.groupHom f = 0) : f = 0 := by
  change Additive.ofMul (CommGroupScheme.groupHom f) = Additive.ofMul 1
  rw [hf]
  rfl

section Assembly

variable {k : Type u} [Field k]

/-- An affine smooth connected closed subgroup with a proper smooth fppf quotient gives the
conclusion of Chevalley's theorem. -/
theorem chevalley_of_affine_proper_quotient (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [Smooth G.X.hom] [QuasiCompact G.X.hom] [ConnectedSpace G.X.left]
    {L Q : GroupScheme (Spec (CommRingCat.of k))} (i : L ⟶ G.toGrp) (q : G.toGrp ⟶ Q)
    (hi : IsClosedSubgroup i) (hLs : Smooth L.X.hom) (hLc : ConnectedSpace L.X.left)
    (hLa : IsAffineHom L.X.hom)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q)
    [IsSeparated Q.X.hom] [LocallyOfFiniteType Q.X.hom] [QuasiCompact Q.X.hom]
    (hqs : Smooth q.hom.hom.left) (hQp : IsProper Q.X.hom) :
    ∃ (A : AbelianScheme (Spec (CommRingCat.of k))) (q : G ⟶ A.toCommGroupScheme),
      Smooth (CommGroupScheme.hom q) ∧ Surjective (CommGroupScheme.hom q) ∧
      Smooth (CommGroupScheme.kernel q).X.hom ∧
      IsAffineHom (CommGroupScheme.kernel q).X.hom ∧
      ConnectedSpace (CommGroupScheme.kernel q).X.left := by
  have : Flat q.hom.hom.left := hq.1
  have : Surjective q.hom.hom.left := hq.2.1
  have : LocallyOfFinitePresentation q.hom.hom.left := hq.2.2.1
  have : QuasiCompact q.hom.hom.left := by
    have : QuasiCompact (q.hom.hom.left ≫ Q.X.hom) := by
      rw [Over.w q.hom.hom]; exact (inferInstance : QuasiCompact G.X.hom)
    exact QuasiCompact.of_comp _ Q.X.hom
  have : Smooth G.toGrp.X.hom := (inferInstance : Smooth G.X.hom)
  have hcomm : IsCommMonObj Q.X := isCommMonObj_of_fpqc q
  have : Smooth Q.X.hom := smooth_target_of_surjective_flat_hom q
  have : ConnectedSpace G.toGrp.X.left := (inferInstance : ConnectedSpace G.X.left)
  have : ConnectedSpace Q.X.left :=
    Function.Surjective.connectedSpace q.hom.hom.left.surjective q.hom.hom.left.continuous
  have : GeometricallyConnected Q.X.hom := by
    have : IsOpenImmersion (𝟙 Q : Q ⟶ Q).hom.hom.left := by
      change IsOpenImmersion (𝟙 Q.X.left); infer_instance
    have : IsClosedImmersion (𝟙 Q : Q ⟶ Q).hom.hom.left := by
      change IsClosedImmersion (𝟙 Q.X.left); infer_instance
    let e := IdentityComponent.FiniteType.isoOfIsOpenImmersion Q (𝟙 Q)
    have hw : Q.X.hom = e.hom.hom.hom.left ≫ (finiteTypeIdentityComponent Q).X.hom :=
      (Over.w e.hom.hom.hom).symm
    have : IsIso e.hom.hom.hom.left :=
      (Over.forget _).map_isIso ((Grp.forget _).map e.hom)
    have : MorphismProperty.RespectsIso @GeometricallyConnected.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    rw [hw]
    exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected _ _).mpr
      inferInstance
  let A : AbelianScheme (Spec (CommRingCat.of k)) :=
    { toCommGroupScheme := { toGrp := Q, comm := hcomm }
      smooth := inferInstance
      proper := hQp
      geometricallyConnected := inferInstance }
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have hrep1 : (SubgroupFunctor.range i).IsRepresentedBy i := ⟨inferInstance, rfl⟩
  have hrep2 : (SubgroupFunctor.range i).IsRepresentedBy (kernelι q) :=
    ⟨inferInstance, hq.2.2.2⟩
  let e : GroupScheme.kernel q ≅ L := SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy hrep2 hrep1
  have hw : (GroupScheme.kernel q).X.hom = e.hom.hom.hom.left ≫ L.X.hom := (Over.w e.hom.hom.hom).symm
  have : IsIso e.hom.hom.hom.left := (Over.forget _).map_isIso ((Grp.forget _).map e.hom)
  have : IsIso e.inv.hom.hom.left := (Over.forget _).map_isIso ((Grp.forget _).map e.inv)
  refine ⟨A, Additive.ofMul q, hqs, (inferInstance : Surjective q.hom.hom.left), ?_, ?_, ?_⟩
  · change Smooth (GroupScheme.kernel q).X.hom
    rw [hw]; infer_instance
  · change IsAffineHom (GroupScheme.kernel q).X.hom
    rw [hw]; infer_instance
  · change ConnectedSpace (GroupScheme.kernel q).X.left
    exact Function.Surjective.connectedSpace e.inv.hom.hom.left.surjective
      e.inv.hom.hom.left.continuous

end Assembly

section Main

/-- Chevalley's theorem for smooth connected commutative groups over algebraically closed
fields follows from the affineness criterion. -/
theorem commutativeChevalleyReduction : CommutativeChevalleyReductionStatement.{u} := by
  intro hAC k _ _ G hGs hGqc hGc
  have : Smooth G.X.hom := hGs
  have : QuasiCompact G.X.hom := hGqc
  have : ConnectedSpace G.X.left := hGc
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : IsNoetherian G.X.left := {}
  -- closed subsets that are smooth connected closed subgroups with a proper quotient
  let Good : TopologicalSpace.Closeds G.X.left → Prop := fun Z =>
    ∃ (L Q : GroupScheme (Spec (CommRingCat.of k))) (i : L ⟶ G.toGrp) (q : G.toGrp ⟶ Q),
      IsClosedSubgroup i ∧ Smooth L.X.hom ∧ ConnectedSpace L.X.left ∧
      RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) q ∧
      IsSeparated Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧ QuasiCompact Q.X.hom ∧
      Smooth q.hom.hom.left ∧ IsProper Q.X.hom ∧
      (Z : Set G.X.left) = Set.range i.hom.hom.left
  have hbase : Good ⊤ := by
    have hcl : IsClosedSubgroup (𝟙 G.toGrp) := by
      change IsClosedImmersion (𝟙 G.X.left); infer_instance
    obtain ⟨Q, q, hQs, hQl, hQc, hqs, hq⟩ :=
      exists_smooth_quotient_of_isCommMonObj (𝟙 G.toGrp) hcl hGs
    have : IsSeparated Q.X.hom := hQs
    have : LocallyOfFiniteType Q.X.hom := hQl
    refine ⟨G.toGrp, Q, 𝟙 G.toGrp, q, hcl, hGs, hGc, hq, hQs, hQl, hQc, hqs,
      isProper_of_quotient_top q hq, ?_⟩
    have : Surjective (𝟙 G.toGrp : G.toGrp ⟶ G.toGrp).hom.hom.left := by
      change Surjective (𝟙 G.X.left); infer_instance
    rw [TopologicalSpace.Closeds.coe_top]
    exact (Set.range_eq_univ.mpr
      (Scheme.Hom.surjective (𝟙 G.toGrp : G.toGrp ⟶ G.toGrp).hom.hom.left)).symm
  obtain ⟨Z₀, hZ₀, hmin⟩ :=
    (wellFounded_lt (α := TopologicalSpace.Closeds G.X.left)).has_min {Z | Good Z} ⟨⊤, hbase⟩
  obtain ⟨L, Q, i, q, hi, hLs, hLc, hq, hQs, hQl, hQc, hqs, hQp, hZ⟩ := hZ₀
  have : IsClosedImmersion i.hom.hom.left := hi
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : Smooth L.X.hom := hLs
  have : ConnectedSpace L.X.left := hLc
  have : IsSeparated Q.X.hom := hQs
  have : LocallyOfFiniteType Q.X.hom := hQl
  have : QuasiCompact Q.X.hom := hQc
  have : IsProper Q.X.hom := hQp
  have hLqc : QuasiCompact L.X.hom := by
    rw [← Over.w i.hom.hom]
    exact (inferInstance : QuasiCompact (i.hom.hom.left ≫ G.X.hom))
  have : QuasiCompact L.X.hom := hLqc
  have hLaff : IsAffineHom L.X.hom := by
    by_contra hna
    have : IsCommMonObj L.X := isCommMonObj_of_mono i
    let Lc : CommGroupScheme (Spec (CommRingCat.of k)) := { toGrp := L, comm := inferInstance }
    obtain ⟨B, ψ, hψ⟩ : ∃ (B : AbelianScheme (Spec (CommRingCat.of k)))
        (ψ : Lc ⟶ B.toCommGroupScheme), ψ ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hna (hAC k Lc hLs hLqc hLc hcon)
    have hψ' : CommGroupScheme.groupHom ψ ≠ 0 := fun h0 =>
      hψ (eq_zero_of_groupHom_eq_zero ψ h0)
    obtain ⟨H, j, hj, hHs, hHc, -, -, hjne, hprop⟩ :=
      exists_chevalleyKernelIdentityComponent (L := L) (B := B) (CommGroupScheme.groupHom ψ) hψ'
    have : IsClosedImmersion j.hom.hom.left := hj
    have : Smooth H.X.hom := hHs
    obtain ⟨R, r, hRs, hRl, hRc, hrs, hr⟩ := exists_smooth_quotient_of_isCommMonObj j hj hHs
    have hRp : IsProper R.X.hom := hprop R r hr hRs hRl hRc hrs
    have hiH : IsClosedSubgroup (j ≫ i) := by
      change IsClosedImmersion (j.hom.hom.left ≫ i.hom.hom.left); infer_instance
    obtain ⟨RH, qH, hRHs, hRHl, hRHc, hqHs, hqH⟩ :=
      exists_smooth_quotient_of_isCommMonObj (j ≫ i) hiH hHs
    have : IsSeparated RH.X.hom := hRHs
    have : LocallyOfFiniteType RH.X.hom := hRHl
    have : QuasiCompact RH.X.hom := hRHc
    have : IsSeparated R.X.hom := hRs
    have : IsProper R.X.hom := hRp
    have : QuasiCompact qH.hom.hom.left := by
      have : QuasiCompact (qH.hom.hom.left ≫ RH.X.hom) := by
        rw [Over.w qH.hom.hom]; exact (inferInstance : QuasiCompact G.X.hom)
      exact QuasiCompact.of_comp _ RH.X.hom
    have : QuasiCompact r.hom.hom.left := by
      have : QuasiCompact (r.hom.hom.left ≫ R.X.hom) := by
        rw [Over.w r.hom.hom]; exact hLqc
      exact QuasiCompact.of_comp _ R.X.hom
    have hRHp : IsProper RH.X.hom := isProper_of_tower i j q qH r inferInstance hq hqH hr
    have : IsClosedImmersion (j ≫ i).hom.hom.left := hiH
    let Z' : TopologicalSpace.Closeds G.X.left :=
      ⟨Set.range (j ≫ i).hom.hom.left, (j ≫ i).hom.hom.left.isClosedEmbedding.isClosed_range⟩
    have hgood : Good Z' :=
      ⟨H, RH, j ≫ i, qH, hiH, hHs, hHc, hqH, hRHs, hRHl, hRHc, hqHs, hRHp, rfl⟩
    apply hmin Z' hgood
    have hrange : Set.range (j ≫ i).hom.hom.left =
        i.hom.hom.left '' Set.range j.hom.hom.left := by
      change Set.range (j.hom.hom.left ≫ i.hom.hom.left) = _
      rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
    refine lt_of_le_of_ne (SetLike.coe_subset_coe.mp ?_) ?_
    · change Set.range (j ≫ i).hom.hom.left ⊆ (Z₀ : Set G.X.left)
      rw [hZ, hrange]
      exact Set.image_subset_range _ _
    · intro heq
      apply hjne
      have h : Set.range (j ≫ i).hom.hom.left = (Z₀ : Set G.X.left) :=
        congrArg (fun Z : TopologicalSpace.Closeds G.X.left => (Z : Set G.X.left)) heq
      rw [hZ, hrange] at h
      exact Set.image_injective.mpr i.hom.hom.left.isClosedEmbedding.injective
        (h.trans Set.image_univ.symm)
  exact chevalley_of_affine_proper_quotient G i q hi hLs hLc hLaff hq hqs hQp

end Main

end Langlands.AbelianScheme
