import Langlands.Cohomology.DivisibleSystem.PowerReductionRefinement

/-! # Maps on the intermediate powers of a system of reductions -/

noncomputable section

namespace Langlands.Cohomology.PowerReductionRefinement

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w u' v' w'

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type w} [CommRing R] {C : Type u} [Category.{v} C] [Abelian C] [Linear R C]
variable (a : R) (L : ℕᵒᵖ ⥤ C)

instance refinedPowerProjection_epi (i : ℕᵒᵖ) : Epi ((refinedPowerProjection a L).app i) :=
  inferInstanceAs (Epi (cokernel.π (a ^ i.unop • 𝟙 (L.obj i))))

section Transport

variable {S : Type w'} [CommRing S] {D : Type u'} [Category.{v'} D] [Abelian D] [Linear S D]
variable (b : S) (F : C ⥤ D) [F.Additive] [PreservesColimitsOfShape WalkingParallelPair F]
variable (hF : ∀ (n : ℕ) (M : C), F.map (a ^ n • 𝟙 M) = b ^ n • 𝟙 (F.obj M))

private def refinedPowerStageWhiskerIso (i : ℕᵒᵖ) :
    F.obj ((refinedPowerSystem a L).obj i) ≅ (refinedPowerSystem b (L ⋙ F)).obj i :=
  PreservesCokernel.iso F (a ^ i.unop • 𝟙 (L.obj i)) ≪≫ cokernelIsoOfEq (hF i.unop (L.obj i))

@[reassoc]
private theorem map_projection_stageWhiskerIso_hom (i : ℕᵒᵖ) :
    F.map ((refinedPowerProjection a L).app i) ≫
        (refinedPowerStageWhiskerIso a L b F hF i).hom =
      (refinedPowerProjection b (L ⋙ F)).app i := by
  change F.map (cokernel.π (a ^ i.unop • 𝟙 (L.obj i))) ≫
      (PreservesCokernel.iso F (a ^ i.unop • 𝟙 (L.obj i))).hom ≫
      (cokernelIsoOfEq (hF i.unop (L.obj i))).hom = cokernel.π (b ^ i.unop • 𝟙 (F.obj (L.obj i)))
  rw [PreservesCokernel.π_iso_hom_assoc, π_comp_cokernelIsoOfEq_hom]

include hF in
private theorem map_projection_epi (i : ℕᵒᵖ) :
    Epi (F.map ((refinedPowerProjection a L).app i)) := by
  rw [← epi_comp_iff_of_isIso _ (refinedPowerStageWhiskerIso a L b F hF i).hom,
    map_projection_stageWhiskerIso_hom]
  infer_instance

/-- A functor preserving cokernels and the scalar powers commutes with filling
in the intermediate powers of the reductions. -/
def refinedPowerWhiskerIso :
    refinedPowerSystem a L ⋙ F ≅ refinedPowerSystem b (L ⋙ F) :=
  NatIso.ofComponents (refinedPowerStageWhiskerIso a L b F hF) (by
    intro i j f
    have := map_projection_epi a L b F hF i
    apply (cancel_epi (F.map ((refinedPowerProjection a L).app i))).mp
    change F.map _ ≫ F.map ((refinedPowerSystem a L).map f) ≫ _ = F.map _ ≫ _ ≫ _
    rw [← F.map_comp_assoc, ← (refinedPowerProjection a L).naturality,
      F.map_comp, Category.assoc, map_projection_stageWhiskerIso_hom,
      map_projection_stageWhiskerIso_hom_assoc]
    exact (refinedPowerProjection b (L ⋙ F)).naturality f)

@[reassoc]
theorem map_projection_refinedPowerWhiskerIso_hom (i : ℕᵒᵖ) :
    F.map ((refinedPowerProjection a L).app i) ≫ (refinedPowerWhiskerIso a L b F hF).hom.app i =
      (refinedPowerProjection b (L ⋙ F)).app i :=
  map_projection_stageWhiskerIso_hom a L b F hF i

@[reassoc]
theorem projection_refinedPowerWhiskerIso_inv (i : ℕᵒᵖ) :
    (refinedPowerProjection b (L ⋙ F)).app i ≫ (refinedPowerWhiskerIso a L b F hF).inv.app i =
      F.map ((refinedPowerProjection a L).app i) := by
  rw [← map_projection_refinedPowerWhiskerIso_hom a L b F hF i, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- The maps on intermediate powers are compatible with the cokernel comparison. -/
theorem refinedPowerWhiskerIso_naturality {M : ℕᵒᵖ ⥤ C} (α : L ⟶ M) :
    Functor.whiskerRight (refinedPowerMap a α) F ≫ (refinedPowerWhiskerIso a M b F hF).hom =
      (refinedPowerWhiskerIso a L b F hF).hom ≫ refinedPowerMap b (Functor.whiskerRight α F) := by
  apply NatTrans.ext
  funext i
  have := map_projection_epi a L b F hF i
  apply (cancel_epi (F.map ((refinedPowerProjection a L).app i))).mp
  simp only [NatTrans.comp_app, Functor.whiskerRight_app]
  rw [← F.map_comp_assoc, refinedPowerMap_app_projection, F.map_comp, Category.assoc,
    map_projection_refinedPowerWhiskerIso_hom, map_projection_refinedPowerWhiskerIso_hom_assoc,
    refinedPowerMap_app_projection, Functor.whiskerRight_app]

end Transport

section Limits

variable {r : ℕ → ℕ} (hm : Monotone r) (hr : ∀ n, n ≤ r n)
variable (hL : IsPowerCokernelSystem a L r)

@[reassoc]
theorem projection_refinedPowerReindexIso_hom (i : ℕᵒᵖ) :
    (refinedPowerProjection a L).app (hm.functor.op.obj i) ≫
        (refinedPowerReindexIso a L hr hL hm).hom.app i =
      L.map (homOfLE (hr i.unop)).op := by
  exact IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (a ^ r i.unop • 𝟙 (L.obj (op (r i.unop)))))
    (hL i.unop (r i.unop) (hr i.unop)).choose_spec.some WalkingParallelPair.one

/-- The limit comparison is induced by the projections to the intermediate
quotients, even after an arbitrary functor has been applied to the stages. -/
theorem refinedPowerLimitIso_hom_eq_limMap {D : Type u'} [Category.{v'} D] (F : C ⥤ D)
    [HasLimit (L ⋙ F)] [HasLimit (refinedPowerSystem a L ⋙ F)] :
    (refinedPowerLimitIso a L hm hr hL F).hom = limMap (Functor.whiskerRight (refinedPowerProjection a L) F) := by
  let e := refinedPowerLimitIso a L hm hr hL F
  have : hm.functor.op.Initial := initial_of_le_reindex hm hr
  apply (cancel_mono e.inv).mp
  rw [Iso.hom_inv_id]
  apply limit.hom_ext
  intro i
  have hi : e.inv ≫ limit.π (L ⋙ F) i =
      limit.π (refinedPowerSystem a L ⋙ F) (hm.functor.op.obj i) ≫
        F.map ((refinedPowerReindexIso a L hr hL hm).hom.app i) := by
    simp only [e, refinedPowerLimitIso, Iso.trans_inv, Functor.Initial.limitIso_inv,
      HasLimit.isoOfNatIso_inv_π, NatTrans.comp_app,
      Functor.associator_inv_app, Category.id_comp, Category.assoc, limit.pre_π_assoc]
    rfl
  rw [Category.id_comp, Category.assoc, hi, limMap_π_assoc, Functor.whiskerRight_app,
    ← F.map_comp, projection_refinedPowerReindexIso_hom]
  exact (limit.w (L ⋙ F) (homOfLE (hr i.unop)).op).symm

end Limits

end Langlands.Cohomology.PowerReductionRefinement
