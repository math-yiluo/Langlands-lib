import Langlands.Endoscopy.Weighted.DiagramFixedSubtorus
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.Endoscopy.Weighted.IntegralFixedCosetCompletedProof
import Langlands.Endoscopy.Weighted.FixedLeviCentralizerProof
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Torus.MultiplicativeTypeSubgroups
import Langlands.GroupScheme.Torus.SmoothConnectedKernelCocharacters
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.BaseChangeReflection
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # The neutral fixed torus of a torus automorphism with a regular fixed direction -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

open GroupScheme

universe u

namespace DiagramExistence

/-- A smooth connected closed subgroup of a split torus over a field is a split torus. -/
private theorem isSplitTorus_of_closed {k : Type u} [Field k]
    {A T : GroupScheme (Spec (CommRingCat.of k))} [ConnectedSpace A.X.left] [Smooth A.X.hom]
    (j : A ⟶ T) (hj : IsClosedSubgroup j) (hT : IsSplitTorus T) : IsSplitTorus A := by
  classical
  obtain ⟨Λ, _, hfg, ⟨e⟩⟩ := exists_diagonalizableIso_of_isClosedSubgroup_splitTorus hT j hj
  let D := (Diagonalizable.groupScheme (CommRingCat.of k) Λ).toGrp
  have : IsIso e.inv.hom.hom.left := (Grp.forget _ ⋙ Over.forget _).map_isIso e.inv
  have : Smooth D.X.hom := by
    rw [← Over.w e.inv.hom.hom]
    infer_instance
  have : ConnectedSpace D.X.left :=
    (Scheme.homeoOfIso ((Grp.forget _ ⋙ Over.forget _).mapIso e)).connectedSpace_iff.mp
      (by change ConnectedSpace A.X.left; infer_instance)
  let := Diagonalizable.free_of_smooth_connected k Λ
  let : Module.Finite ℤ Λ := Module.Finite.iff_addGroup_fg.mpr hfg
  exact IsSplitTorus.of_iso e
    (Diagonalizable.isSplitTorus (CommRingCat.of k)
      (Module.Free.chooseBasis ℤ Λ).equivFun.toAddEquiv)

variable {F : Type u} [Field F]

/-- Let `s : S → G` be a maximal torus over a field of characteristic zero and `β`
an automorphism of `S` with a fixed regular direction. The identity component `W`
of the fixed group of `β` is a torus, it is the neutral fixed group of `β`, and the
centralizer of `W` in `G` is `S`. -/
theorem exists_fixedTorus [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ G) (hs : IsMaximalTorus s)
    (β : Aut S.toGrp) (hreg : HasFixedRegularDirection s β) :
    ∃ (W : CommGroupScheme (Spec (CommRingCat.of F))) (w : W.toGrp ⟶ S.toGrp),
      IsTorus W.toGrp ∧ IsConnectedFixed β w ∧
        (torusCentralizer (w ≫ s)).IsRepresentedBy s := by
  have hST : IsTorus S.toGrp := hs.1
  have : Smooth S.toGrp.X.hom := hST.smooth
  have : IsAffine S.toGrp.X.left := SplittingAssembly.isAffine_of_isTorus _ hST
  have : IsAffineHom S.toGrp.X.hom := inferInstance
  obtain ⟨H, j, hrep, hjcl, hsm, haff⟩ := exists_smooth_fixed β.asIso
  let i₀ : identityComponent H ⟶ S.toGrp := identityComponentι H ≫ j
  have hicl : IsClosedSubgroup i₀ :=
    (IdentityComponent.isClosedSubgroup_identityComponentι H).comp hjcl
  have : IsClosedImmersion i₀.hom.hom.left := hicl
  have : Mono i₀.hom.hom := Over.mono_of_mono_left _
  let W : CommGroupScheme (Spec (CommRingCat.of F)) :=
    { toGrp := identityComponent H
      comm := isCommMonObj_of_mono i₀ }
  have hfix : IsConnectedFixed β (D := W.toGrp) i₀ :=
    ⟨inferInstance, H, j, identityComponentι H, hrep, inferInstance, rfl⟩
  refine ⟨W, i₀, ?_, hfix, ?_⟩
  · obtain ⟨K, _, _, hK⟩ := hST
    exact ⟨K, inferInstance, inferInstance,
      isSplitTorus_of_closed (A := (GroupScheme.baseChange
        (Spec.map (CommRingCat.ofHom (algebraMap F K)))).obj (identityComponent H))
        _ (hicl.baseChange _) hK⟩
  · have hscl : IsClosedSubgroup s := hs.2.1
    have : IsClosedImmersion s.hom.hom.left := hscl
    have : Mono s.hom.hom := Over.mono_of_mono_left _
    refine ⟨inferInstance, le_antisymm ?_ ?_⟩
    · intro U x hx V a t
      obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
      rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc t]
      exact FixedLeviCentralizerProof.commute_comp_hom s (Commute.all _ _)
    · obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F (SeparableClosure F)
      apply SubgroupFunctor.le_range_of_baseChange_le (algebraBaseMap F (SeparableClosure F)) s
      rw [← torusCentralizer_baseChange, ← SubgroupFunctor.range_baseChangeHom]
      unfold HasFixedRegularDirection at hreg
      obtain ⟨ν, hνβ, hνrep⟩ := hreg
      rw [hνrep.2]
      have : ConnectedSpace (Gm (Spec (CommRingCat.of (SeparableClosure F)))).toGrp.X.left :=
        isSplitTorus_gm.connectedSpace
      obtain ⟨ν', hν'⟩ := FixedLeviCentralizerProof.exists_lift_of_isConnectedFixed
        (hfix.baseChange (algebraBaseMap F (SeparableClosure F)))
        (CommGroupScheme.groupHom ν) hνβ
      have e : CommGroupScheme.groupHom ν ≫
          (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map s =
          ν' ≫ (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map (i₀ ≫ s) := by
        rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hν']
        rfl
      intro U x hx V a t
      have h := hx V a (t ≫ ν'.hom.hom)
      rw [e, Grp.comp_hom_hom, ← Category.assoc]
      exact h

end DiagramExistence

end Langlands.Endoscopy.Weighted
