import Langlands.Endoscopy.CoTempered.DualSplitting

/-! # Transport of summands through an additive functor -/

namespace Langlands.Endoscopy.CoTempered
open CategoryTheory Langlands.Endoscopy.Classification

universe g r z j u v w i o a l

variable {H : Type g} [Group H] [TopologicalSpace H] {J : Type j} [Fintype J]

section Transport
variable {C : Type*} [Category C] [Preadditive C] (F : C ⥤ SmoothRep.{0,g,r} ℂ H)
    [F.Additive] {A : C}

private theorem mapSumApply (f : J → (A ⟶ A)) (y : F.obj A) :
    SmoothRep.hom (F.map (∑ b, f b)) y = ∑ b, SmoothRep.hom (F.map (f b)) y := by
  let ev : (A ⟶ A) →+ F.obj A :=
    { toFun := fun t => SmoothRep.hom (F.map t) y
      map_zero' := by rw [F.map_zero]; rfl
      map_add' := by intro t s; rw [F.map_add]; rfl }
  exact map_sum ev f Finset.univ

private theorem transportSummands {B : J → C}
    {V' : Type r} [AddCommGroup V'] [Module ℂ V'] {ρ : Representation ℂ H V'}
    {U' : J → Type z} [∀ b, AddCommGroup (U' b)] [∀ b, Module ℂ (U' b)]
    {π : ∀ b, Representation ℂ H (U' b)}
    (e : (F.obj A).representation.Equiv ρ)
    (d : ∀ b, (F.obj (B b)).representation.Equiv (π b))
    (inc : ∀ b, B b ⟶ A) (proj : ∀ b, A ⟶ B b)
    (retract : ∀ b, inc b ≫ proj b = 𝟙 (B b))
    (orth : ∀ b c, b ≠ c → inc c ≫ proj b = 0)
    (total : ∑ b, proj b ≫ inc b = 𝟙 A) : Nonempty (Summands ρ π) := by
  refine ⟨{
    inc := fun b => e.toIntertwiningMap.comp
      ((SmoothRep.hom (F.map (inc b))).comp (d b).symm.toIntertwiningMap)
    proj := fun b => (d b).toIntertwiningMap.comp
      ((SmoothRep.hom (F.map (proj b))).comp e.symm.toIntertwiningMap)
    retract := ?_
    orthogonal := ?_
    total := ?_ }⟩
  · intro b y
    simp only [Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap,
      Representation.Equiv.symm_apply_apply]
    change d b (SmoothRep.hom (F.map (inc b) ≫ F.map (proj b)) ((d b).symm y)) = y
    rw [← F.map_comp, retract, F.map_id, SmoothRep.hom_id,
      Representation.IntertwiningMap.id_apply, Representation.Equiv.apply_symm_apply]
  · intro b c h y
    simp only [Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap,
      Representation.Equiv.symm_apply_apply]
    change d b (SmoothRep.hom (F.map (inc c) ≫ F.map (proj b)) ((d c).symm y)) = 0
    rw [← F.map_comp, orth b c h, F.map_zero]
    exact map_zero (d b)
  · intro y
    simp only [Representation.IntertwiningMap.comp_apply, Representation.Equiv.coe_toIntertwiningMap,
      Representation.Equiv.symm_apply_apply]
    rw [← map_sum]
    simp only [← Representation.IntertwiningMap.comp_apply, ← SmoothRep.hom_comp, ← F.map_comp]
    rw [← mapSumApply, total, F.map_id, SmoothRep.hom_id,
      Representation.IntertwiningMap.id_apply, Representation.Equiv.apply_symm_apply]

end Transport

variable {G : Type g} [Group G] [TopologicalSpace G]

private theorem fullHomExt {Q : ObjectProperty (SmoothRep.{0,g,r} ℂ G)}
    {A B : Q.FullSubcategory} {f g : A ⟶ B}
    (h : ∀ y : A.obj, SmoothRep.hom f.hom y = SmoothRep.hom g.hom y) : f = g := by
  apply Q.hom_ext
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  exact DFunLike.ext _ _ h

private theorem summandsOfImages
    {V V' : Type r} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    {σ : Representation ℂ G V} {U U' : J → Type z}
    [∀ b, AddCommGroup (U b)] [∀ b, Module ℂ (U b)]
    [∀ b, AddCommGroup (U' b)] [∀ b, Module ℂ (U' b)]
    {τ : ∀ b, Representation ℂ G (U b)} {S : Summands σ τ}
    {ρ : Representation ℂ H V'} {π : ∀ b, Representation ℂ H (U' b)}
    (D : DualImages S ρ π) : Nonempty (Summands ρ π) := by
  let A : D.Q.FullSubcategory := ⟨SmoothRep.of _ D.smooth, D.mem⟩
  let B : J → D.Q.FullSubcategory := fun b => ⟨SmoothRep.of _ (D.partSmooth b), D.partMem b⟩
  let inc : ∀ b, B b ⟶ A := fun b => ObjectProperty.homMk (SmoothRep.ofHom {
    toLinearMap := (S.inc b).range.toSubmodule.subtype
    isIntertwining' _ := rfl })
  let corestrict (b : J) : (τ b).IntertwiningMap (S.inc b).range.toRepresentation :=
    { toLinearMap := (S.inc b).toLinearMap.rangeRestrict
      isIntertwining' g := LinearMap.ext fun y =>
        Subtype.ext (Representation.IntertwiningMap.isIntertwining _ _ (S.inc b) g y) }
  let proj : ∀ b, A ⟶ B b := fun b =>
    ObjectProperty.homMk (SmoothRep.ofHom ((corestrict b).comp (S.proj b)))
  refine transportSummands D.F (A := A) (B := B) D.total D.part inc proj ?_ ?_ ?_
  · intro b
    apply fullHomExt
    intro y
    obtain ⟨v, rfl⟩ := (S.inc b).toLinearMap.surjective_rangeRestrict y
    exact Subtype.ext (congrArg (S.inc b) (S.retract b v))
  · intro b c h
    apply fullHomExt
    intro y
    obtain ⟨v, rfl⟩ := (S.inc c).toLinearMap.surjective_rangeRestrict y
    apply Subtype.ext
    change S.inc b (S.proj b (S.inc c v)) = 0
    rw [S.orthogonal b c h, map_zero]
  · apply fullHomExt
    intro y
    exact (mapSumApply D.Q.ι (fun b => proj b ≫ inc b) y).trans (S.total y)

/-- Transfer a finite splitting to the identified images and specialize it to every
residual occurrence of the original packet. -/
theorem dualSplitting : DualSplittingStatement.{g,r,z,j,u,v,w,i,o,a,l} := by
  constructor
  · intro G H _ _ _ _ V V' _ _ _ _ σ J _ U U' _ _ _ _ τ S ρ π D
    exact summandsOfImages D
  · intro W _ _ K B D F x X J p Y q R h e₀ Nt St images d
    obtain ⟨I⟩ := images d
    exact summandsOfImages I

end Langlands.Endoscopy.CoTempered
