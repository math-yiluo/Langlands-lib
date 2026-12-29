import Langlands.Ngo.Hitchin.DiscSheetBranch
import Langlands.AlgebraicGeometry.NisnevichSquareGluing

/-! # Extending units by one away from a clopen branch -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop
open Langlands.AlgebraicGeometry.NisnevichSquare
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
open MarkedModification Local

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000

private theorem extend_clopen_unit {Y W : Scheme.{u}} (i : W ⟶ Y)
    [IsOpenImmersion i] [IsClosedImmersion i] (a : Γ(W, ⊤)ˣ) :
    ∃ b : Γ(Y, ⊤)ˣ, Units.map i.appTop.hom.toMonoidHom b = a ∧
      ∀ (j : W ⟶ Y), (∀ w, j w ∉ Set.range i) → Units.map j.appTop.hom.toMonoidHom b = 1 := by
  let U : Y.Opens := ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have hcov (y : Y) : y ∈ Set.range i ∨ y ∈ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    exact em _
  have : IsEmpty (pullback (C := Scheme.{u}) i U.ι) := ⟨fun w => by
    have he := congrArg (fun f : pullback i U.ι ⟶ Y => f w)
      (pullback.condition (f := i) (g := U.ι))
    exact (pullback.snd i U.ι w).property ⟨pullback.fst i U.ι w, he⟩⟩
  obtain ⟨b, hb, hb'⟩ := exists_glue_of_pair i U.ι hcov
    ((Gm.unitsHomEquiv W).symm a) ((Gm.unitsHomEquiv U).symm 1)
    (by rw [(cancel_mono i).mp (pullback.condition (f := i) (g := i))])
    (isInitialOfIsEmpty.hom_ext _ _)
    (by rw [(cancel_mono U.ι).mp (pullback.condition (f := U.ι) (g := U.ι))])
  refine ⟨Gm.unitsHomEquiv Y b, ?_, fun j hj => ?_⟩
  · rw [← Gm.unitsHomEquiv_comp, hb, Equiv.apply_symm_apply]
  · have hr : Set.range j ⊆ Set.range U.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨w, rfl⟩
      exact hj w
    rw [← Gm.unitsHomEquiv_comp, ← IsOpenImmersion.lift_fac U.ι j hr, Category.assoc, hb',
      Gm.unitsHomEquiv_comp, Equiv.apply_symm_apply, map_one]

variable {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
  {H : CommGroupScheme X.left} {D : Support (X := X) H} {v₀ : D.bad} (d : D.Disc v₀)
  {J : CommGroupScheme X.left} {p : Z ⟶ X}
  {G : Type v} [Group G] (τ : G →* Aut (Over.mk p.left))
  {B : Type u} [CommRing B] [Algebra (PowerSeries k) B]
  (m : d.branchTest B ⟶ Over.mk p.left)

theorem branchSheet_one : d.branchSheet τ m 1 = d.branchInclusion m := by
  apply pullback.hom_ext
  · rw [branchSheet, Category.assoc,
      (RelativeIdentityComponent.overPullback_isPullback p.left (d.branchProjection B)).w,
      deckSheet_fst_assoc]
    exact (pullback.lift_fst (Spec.algebraMap (PowerSeries k) B) m.left
      (show _ ≫ d.p = m.left ≫ p.left from (Over.w m).symm)).symm
  · have he := d.branchSheet_snd τ m 1
    rw [inv_one, map_one, Aut.one_asIso, Iso.refl_hom, Over.id_left, Category.comp_id] at he
    exact he.trans (pullback.lift_snd _ _ (Over.w m).symm).symm

/-- If the inverse deck transformation moves the centre, the translated branch
misses the entire closed branch. -/
theorem branchSheet_outside [IsLocalRing B] [IsClosedImmersion (d.branchInclusion m)]
    {y : Z.left} (hy : IsClosed {y}) (hm : m.left (IsLocalRing.closedPoint B) = y)
    (g : G) (hg : (τ g⁻¹).asIso.hom.left y ≠ y) (w : Spec (.of B)) :
    d.branchSheet τ m g w ∉ Set.range (d.branchInclusion m) := by
  intro hw
  obtain ⟨z, hz⟩ := ((IsLocalRing.specializes_closedPoint w).map
    (d.branchSheet τ m g).continuous).mem_closed
      (d.branchInclusion m).isClosedEmbedding.isClosed_range hw
  let t := (τ g⁻¹).asIso.hom.left
  have hclosed : IsClosed {t y} := by
    simpa only [Set.image_singleton] using t.isClosedEmbedding.isClosedMap _ hy
  have he : m.left z = t y := by
    have h := congrArg (fun a => (pullback.snd d.p p.left) a) hz
    change ((d.branchInclusion m ≫ pullback.snd d.p p.left) z) =
      (d.branchSheet τ m g ≫ ((Over.pullback p.left).obj (Over.mk d.p)).hom)
        (IsLocalRing.closedPoint B) at h
    rw [branchInclusion, pullback.lift_snd, branchSheet_snd] at h
    exact h.trans (congrArg t hm)
  have hh : m.left (IsLocalRing.closedPoint B) = t y :=
    ((IsLocalRing.specializes_closedPoint z).map m.left.continuous).mem_closed hclosed he
  exact hg (hh.symm.trans hm)

local notation "A" => CommAlgCat.of (CommRingCat.of k) k
private theorem branch_loopPoint_section (a : rationalPoints (d.model J)) :
    d.loopPoint J (sectionLoop (d.model J) a) =
      d.toDisc ≫ baseChangeBasePointsEquiv d.p J.toGrp a := by
  apply Over.OverMorphism.ext
  change ((puncture A ≫ (discOverId (K := k)).hom ≫ a).left ≫ pullback.fst J.X.hom d.p) =
    (puncturedSpec A).hom ≫ (baseChangeBasePointsEquiv d.p J.toGrp a).left
  rw [Over.comp_left, Over.comp_left, baseChangeBasePointsEquiv_left]
  change ((puncture A).left ≫ 𝟙 _ ≫ a.left) ≫ _ = _
  rw [Category.id_comp, Category.assoc]
  exact congrArg (· ≫ a.left ≫ pullback.fst J.X.hom d.p)
    (show (puncture A).left = (puncturedSpec A).hom by
      have he := Over.w (puncture A ≫ (discOverId (K := k)).hom)
      change ((puncture A).left ≫ 𝟙 _) ≫ 𝟙 _ = _ at he
      simpa only [Category.comp_id] using he)

variable (E : UnitRestriction p.left J)
  {F : Type u} [Field F] [Algebra (LaurentSeries k) F] [Algebra (PowerSeries k) F]
  [IsScalarTower (PowerSeries k) (LaurentSeries k) F] [Algebra B F]
  [IsScalarTower (PowerSeries k) B F]

/-- Evaluate an integral section on a generic sheet by pulling back to the
translated integral branch and then mapping its value to the field. -/
theorem branch_section_value (a : rationalPoints (d.model J)) (g : G) :
    let t := E.points (Over.mk d.p) (baseChangeBasePointsEquiv d.p J.toGrp a)
    let z := (d.branchSheet τ m g).appTop t.val
    (d.loopValues E τ (d.branchRestriction (F := F) B ≫ m) d.genericPoint d.branchRing
      (sectionLoop (d.model J) a) g).val = algebraMap B F ((Scheme.ΓSpecIso (.of B)).hom z) := by
  intro t z
  rw [loopValues, branch_loopPoint_section]
  simp only [UnitRestriction.sheetValue, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, E.natural, Units.coe_map]
  change d.branchRing ((deckSheet τ (Over.w (d.branchRestriction (F := F) B ≫ m)) g ≫
    ((Over.pullback p.left).map d.genericPoint).left ≫
      ((Over.pullback p.left).map d.toDisc).left).appTop t.val) = _
  rw [generic_sheet]
  exact congrArg (fun k => k.hom z) (Scheme.ΓSpecIso_naturality
    (CommRingCat.ofHom (algebraMap B F)))

/-- A unit on the branch is realized by an integral section whose loop has
the given value at the identity and value one off the cyclic subgroup. -/
theorem branch_units [IsLocalRing B] [IsOpenImmersion (d.branchInclusion m)]
    [IsClosedImmersion (d.branchInclusion m)] {y : Z.left} (hy : IsClosed {y})
    (hm : m.left (IsLocalRing.closedPoint B) = y) (h : G)
    (hh : ∀ g, (τ g).asIso.hom.left y = y → g ∈ Subgroup.zpowers h) (a : Bˣ) :
    ∃ u : rationalPoints (d.model J),
      let v := d.loopValues E τ (d.branchRestriction (F := F) B ≫ m) d.genericPoint d.branchRing
        (sectionLoop (d.model J) u)
      (v 1).val = algebraMap B F a.val ∧ ∀ g, g ∉ Subgroup.zpowers h → v g = 1 := by
  let e := Scheme.ΓSpecIso (.of B)
  obtain ⟨b, hb, hb'⟩ := extend_clopen_unit (d.branchInclusion m)
    (Units.map e.inv.hom.toMonoidHom a)
  obtain ⟨x, hx⟩ := (E.points (Over.mk d.p)).surjective b
  obtain ⟨u, hu⟩ := (baseChangeBasePointsEquiv d.p J.toGrp).surjective x
  refine ⟨u, ?_, fun g hg => ?_⟩
  · rw [branch_section_value, hu, hx, branchSheet_one]
    have hval : (d.branchInclusion m).appTop b.val = e.inv a.val := congrArg Units.val hb
    apply congrArg (algebraMap B F)
    exact (congrArg (fun z => e.hom z) hval).trans
      (show e.hom (e.inv a.val) = a.val by rw [← ConcreteCategory.comp_apply, Iso.inv_hom_id]; rfl)
  · have hn : (τ g⁻¹).asIso.hom.left y ≠ y :=
      fun he => hg ((Subgroup.inv_mem_iff _).mp (hh _ he))
    have hval : (d.branchSheet τ m g).appTop b.val = 1 :=
      congrArg Units.val (hb' _ (d.branchSheet_outside τ m hy hm g hn))
    apply Units.ext
    rw [branch_section_value, hu, hx, hval, map_one, map_one]
    rfl

end Langlands.Ngo.Hitchin.NeutralKernel.Support.Disc
