import Langlands.Endoscopy.CoTempered.RationalCenterImages

/-! # The splitting, its projectors and the blocks of a full-group map -/

noncomputable section
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory
universe u r j

namespace Langlands.Endoscopy.CoTempered.DualImages
open Langlands.Endoscopy.Classification

private theorem eval_sum {H : Type u} [Group H] [TopologicalSpace H]
    {C : Type*} [Category C] [Preadditive C] (F : C ⥤ SmoothRep.{0,u,r} ℂ H) [F.Additive]
    {A : C} {Y : Type j} [Fintype Y] (f : Y → (A ⟶ A)) (v : F.obj A) :
    SmoothRep.hom (F.map (∑ i, f i)) v = ∑ i, SmoothRep.hom (F.map (f i)) v := by
  let ev : (A ⟶ A) →+ F.obj A :=
    { toFun := fun t => SmoothRep.hom (F.map t) v
      map_zero' := by rw [F.map_zero]; rfl
      map_add' := by intro a b; rw [F.map_add]; rfl }
  exact map_sum ev f Finset.univ

variable {G H : Type u} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {V W : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {σ : Representation ℂ G V} {ρ : Representation ℂ H W}
    {Y : Type j} [Fintype Y] {U U' : Y → Type r} [∀ i, AddCommGroup (U i)]
    [∀ i, Module ℂ (U i)] [∀ i, AddCommGroup (U' i)] [∀ i, Module ℂ (U' i)]
    {τ : ∀ i, Representation ℂ G (U i)} {π : ∀ i, Representation ℂ H (U' i)}
    {S : Summands σ τ} (P : DualImages S ρ π)

private abbrev whole : P.Q.FullSubcategory := ⟨SmoothRep.of σ P.smooth, P.mem⟩
private abbrev piece (i : Y) : P.Q.FullSubcategory :=
  ⟨SmoothRep.of _ (P.partSmooth i), P.partMem i⟩

private def enter (i : Y) : P.piece i ⟶ P.whole :=
  ObjectProperty.homMk (SmoothRep.ofHom {
    toLinearMap := (S.inc i).range.toSubmodule.subtype
    isIntertwining' _ := rfl })

private def leave (i : Y) : P.whole ⟶ P.piece i :=
  ObjectProperty.homMk (SmoothRep.ofHom ((rangeEquiv S i).toIntertwiningMap.comp (S.proj i)))

private theorem ext_hom {A B : P.Q.FullSubcategory} {f g : A ⟶ B}
    (h : ∀ x : A.obj, SmoothRep.hom f.hom x = SmoothRep.hom g.hom x) : f = g := by
  apply P.Q.hom_ext
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  exact DFunLike.ext _ _ h

/-- Inclusion of the dual label using the comparison on its actual range. -/
def inclusion (i : Y) : (π i).IntertwiningMap ρ :=
  P.total.toIntertwiningMap.comp
    ((SmoothRep.hom (P.F.map (P.enter i))).comp (P.part i).symm.toIntertwiningMap)

/-- Projection to the dual label with the same range comparison. -/
def projection (i : Y) : ρ.IntertwiningMap (π i) :=
  (P.part i).toIntertwiningMap.comp
    ((SmoothRep.hom (P.F.map (P.leave i))).comp P.total.symm.toIntertwiningMap)

private theorem projection_inclusion (i k : Y) (x : U' k) :
    P.projection i (P.inclusion k x) =
      P.part i (SmoothRep.hom (P.F.map (P.enter k ≫ P.leave i)) ((P.part k).symm x)) := by
  rw [Functor.map_comp, SmoothRep.hom_comp]
  simp only [projection, inclusion, Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.symm_apply_apply]

/-- The projection idempotent is the full transport of the corresponding idempotent. -/
theorem mapTotal_projector (i : Y) :
    P.mapTotal ((S.inc i).comp (S.proj i)) = (P.inclusion i).comp (P.projection i) := by
  ext x
  change P.total (SmoothRep.hom (P.F.map (P.leave i ≫ P.enter i)) (P.total.symm x)) =
    P.inclusion i (P.projection i x)
  rw [Functor.map_comp, SmoothRep.hom_comp]
  simp only [projection, inclusion, Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.symm_apply_apply]

/-- The induced splitting on the specified full dual representations. -/
def splitting : Summands ρ π where
  inc := P.inclusion
  proj := P.projection
  retract i x := by
    have h : P.enter i ≫ P.leave i = 𝟙 _ := by
      apply P.ext_hom
      intro y
      obtain ⟨v, rfl⟩ := (S.inc i).toLinearMap.surjective_rangeRestrict y
      exact Subtype.ext (congrArg (S.inc i) (S.retract i v))
    rw [P.projection_inclusion, h, P.F.map_id, SmoothRep.hom_id,
      Representation.IntertwiningMap.id_apply, Representation.Equiv.apply_symm_apply]
  orthogonal i k hik x := by
    have h : P.enter k ≫ P.leave i = 0 := by
      apply P.ext_hom
      intro y
      obtain ⟨v, rfl⟩ := (S.inc k).toLinearMap.surjective_rangeRestrict y
      apply Subtype.ext
      change S.inc i (S.proj i (S.inc k v)) = 0
      rw [S.orthogonal i k hik, map_zero]
    rw [P.projection_inclusion, h, Functor.map_zero]
    exact map_zero (P.part i)
  total x := by
    let f := fun i => P.leave i ≫ P.enter i
    have h : ∑ i, f i = 𝟙 P.whole := by
      apply P.ext_hom
      intro v
      exact (eval_sum P.Q.ι f v).trans (S.total v)
    simp only [← Representation.IntertwiningMap.comp_apply, ← P.mapTotal_projector]
    change ∑ i, P.total (SmoothRep.hom (P.F.map (f i)) (P.total.symm x)) = x
    rw [← map_sum, ← eval_sum, h, P.F.map_id, SmoothRep.hom_id,
      Representation.IntertwiningMap.id_apply, Representation.Equiv.apply_symm_apply]

/-- Apply the dual functor to an arbitrary map between individual summands. -/
def mapPart (i k : Y) (t : (τ i).IntertwiningMap (τ k)) : (π i).IntertwiningMap (π k) :=
  let f : P.piece i ⟶ P.piece k := ObjectProperty.homMk (SmoothRep.ofHom
    ((rangeEquiv S k).toIntertwiningMap.comp (t.comp (rangeEquiv S i).symm.toIntertwiningMap)))
  (P.part k).toIntertwiningMap.comp ((SmoothRep.hom (P.F.map f)).comp (P.part i).symm.toIntertwiningMap)

/-- Taking a matrix block commutes with the full comparison, including off-diagonal blocks. -/
theorem mapTotal_block (i k : Y) (t : σ.IntertwiningMap σ) :
    (P.splitting.proj k).comp ((P.mapTotal t).comp (P.splitting.inc i)) =
      P.mapPart i k ((S.proj k).comp (t.comp (S.inc i))) := by
  let g : P.whole ⟶ P.whole := ObjectProperty.homMk (SmoothRep.ofHom t)
  let f : P.piece i ⟶ P.piece k := ObjectProperty.homMk (SmoothRep.ofHom
    ((rangeEquiv S k).toIntertwiningMap.comp (((S.proj k).comp (t.comp (S.inc i))).comp
      (rangeEquiv S i).symm.toIntertwiningMap)))
  have hf : f = P.enter i ≫ g ≫ P.leave k := by
    apply P.ext_hom
    intro y
    obtain ⟨v, rfl⟩ := (rangeEquiv S i).surjective y
    change rangeEquiv S k (S.proj k (t (S.inc i ((rangeEquiv S i).symm (rangeEquiv S i v))))) = _
    rw [Representation.Equiv.symm_apply_apply]
    rfl
  ext x
  change P.projection k (P.mapTotal t (P.inclusion i x)) =
    P.part k (SmoothRep.hom (P.F.map f) ((P.part i).symm x))
  rw [hf, Functor.map_comp, Functor.map_comp, SmoothRep.hom_comp, SmoothRep.hom_comp]
  simp only [mapTotal, projection, inclusion, Representation.IntertwiningMap.comp_apply,
    Representation.Equiv.coe_toIntertwiningMap, Representation.Equiv.symm_apply_apply, g]

end Langlands.Endoscopy.CoTempered.DualImages
