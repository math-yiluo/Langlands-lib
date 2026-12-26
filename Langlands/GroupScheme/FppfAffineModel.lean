import Langlands.GroupScheme.RepresentedPresheafTorsor

/-! # Affine models of presheaf torsors with a section on an fppf cover -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfAffineModel

/-- A flat surjective morphism locally of finite presentation onto an affine
scheme is refined by one from an affine scheme. -/
theorem exists_affine_refinement {V Y : Scheme.{u}} [IsAffine V] (f : Y ⟶ V) [Flat f]
    [LocallyOfFinitePresentation f] [Surjective f] :
    ∃ (C : Scheme.{u}) (p : C ⟶ V) (g : C ⟶ Y), IsAffine C ∧ Flat p ∧
      LocallyOfFinitePresentation p ∧ Surjective p ∧ g ≫ f = p := by
  let 𝒰 := f.cover (P := @Flat ⊓ @LocallyOfFinitePresentation) ⟨‹_›, ‹_›⟩
  have : QuasiCompactCover 𝒰.toPreZeroHypercover :=
    QuasiCompactCover.of_isOpenMap fun j => by
      have : Flat (𝒰.f j) := (𝒰.map_prop j).1
      have : LocallyOfFinitePresentation (𝒰.f j) := (𝒰.map_prop j).2
      exact (𝒰.f j).isOpenMap
  obtain ⟨𝒱, r, hr, _⟩ := QuasiCompactCover.exists_hom.{u, u} 𝒰
  let C : Scheme.{u} := ∐ 𝒱.cover.X
  have : Finite 𝒱.cover.I₀ := hr
  have : ∀ j, IsAffine (𝒱.cover.X j) := fun _ => inferInstance
  refine ⟨C, Sigma.desc 𝒱.cover.f, Sigma.desc r.h₀, inferInstanceAs (IsAffine (∐ 𝒱.cover.X)),
    IsZariskiLocalAtSource.sigmaDesc fun j => (𝒱.cover.map_prop j).1,
    IsZariskiLocalAtSource.sigmaDesc fun j => (𝒱.cover.map_prop j).2, ?_, ?_⟩
  · constructor
    intro s
    obtain ⟨j, y, rfl⟩ := 𝒱.cover.exists_eq s
    refine ⟨Sigma.ι 𝒱.cover.X j y, ?_⟩
    rw [← Scheme.Hom.comp_apply, Sigma.ι_comp_desc]
  · apply Sigma.hom_ext
    intro j
    rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc]
    exact r.w₀ j

variable {S : Scheme.{u}} {G : GroupScheme S} {F : (Over S)ᵒᵖ ⥤ Type (u + 1)}

private theorem property_pullback_fst (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] {V W Z : Over S} (f : V ⟶ Z) (q : W ⟶ Z)
    (hq : P q.left) : P (pullback.fst f q).left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    ((IsPullback.of_hasPullback f q).map (Over.forget S)).flip hq

variable (A : PresheafTorsor.Action G F)
variable [IsAffine S] [IsAffineHom G.X.hom] {U : Over S}
    [IsAffine U.left] [Flat U.hom] [LocallyOfFinitePresentation U.hom] [Surjective U.hom]
    (x : F.obj (op U))

/-- The affine torsor of the difference cocycle of a section over the cover. -/
abbrev model : Over S := CocycleTorsor.torsor (A.cocycle x)

/-- The action on the affine model. -/
@[instance_reducible]
def modelAction : ModObj G.X (model A x) := CocycleTorsor.modObj (A.cocycle x)

local instance : ModObj G.X (model A x) := modelAction A x

private instance : LocallyOfFinitePresentation (CocycleTorsor.proj (A.cocycle x)).left :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation)
    (CocycleTorsor.quotient (A.cocycle x)).isPullback inferInstance

/-- The section over the trivial torsor over the cover. -/
def coverSection : F.obj (op (G.X ⊗ U)) :=
  A.act (fst G.X U) (F.map (snd G.X U).op x)

omit [IsAffine S] [IsAffineHom G.X.hom] [IsAffine U.left] [Flat U.hom]
    [LocallyOfFinitePresentation U.hom] [Surjective U.hom] in
theorem coverSection_map {Z : Over S} (a : Z ⟶ G.X ⊗ U) :
    F.map a.op (coverSection A x) =
      A.act (a ≫ fst G.X U) (F.map (a ≫ snd G.X U).op x) := by
  rw [coverSection, A.naturality]
  simp only [op_comp, F.map_comp, ConcreteCategory.comp_apply]

omit [LocallyOfFinitePresentation U.hom] in
theorem coverSection_matches {Z : Over S} (a b : Z ⟶ G.X ⊗ U)
    (h : a ≫ CocycleTorsor.proj (A.cocycle x) =
      b ≫ CocycleTorsor.proj (A.cocycle x)) :
    F.map a.op (coverSection A x) = F.map b.op (coverSection A x) := by
  have he := (CocycleTorsor.mk_eq_mk_iff (A.cocycle x)
    (a ≫ fst G.X U) (b ≫ fst G.X U) (a ≫ snd G.X U) (b ≫ snd G.X U)).mp
      (by simpa only [CocycleTorsor.mk, lift_comp_fst_snd] using h)
  rw [coverSection_map, coverSection_map, he, A.mul_act, A.cocycle_act]

variable
  (hF : ∀ {V W : Over S} (p : V ⟶ W) [Flat p.left] [LocallyOfFinitePresentation p.left]
    [Surjective p.left], Presieve.IsSheafFor F (.singleton p))

/-- The universal section descended from the affine cocycle presentation. -/
def universalSection : F.obj (op (model A x)) :=
  (Presieve.isSheafFor_singleton.mp (hF (CocycleTorsor.proj (A.cocycle x)))
    (coverSection A x) (fun a b h => coverSection_matches A x a b h)).exists.choose

theorem universalSection_map_proj :
    F.map (CocycleTorsor.proj (A.cocycle x)).op (universalSection A x hF) =
      coverSection A x :=
  (Presieve.isSheafFor_singleton.mp (hF (CocycleTorsor.proj (A.cocycle x)))
    (coverSection A x) (fun a b h => coverSection_matches A x a b h)).exists.choose_spec

/-- Evaluation of the descended universal section. -/
def eval {Z : Over S} (f : Z ⟶ model A x) : F.obj (op Z) :=
  F.map f.op (universalSection A x hF)

theorem eval_naturality {Z Z' : Over S} (t : Z' ⟶ Z) (f : Z ⟶ model A x) :
    eval A x hF (t ≫ f) = F.map t.op (eval A x hF f) := by
  simp only [eval, op_comp, F.map_comp, ConcreteCategory.comp_apply]

theorem eval_mk {Z : Over S} (g : Z ⟶ G.X) (a : Z ⟶ U) :
    eval A x hF (CocycleTorsor.mk (A.cocycle x) g a) = A.act g (F.map a.op x) := by
  rw [CocycleTorsor.mk, eval_naturality]
  change F.map (lift g a).op
    (F.map (CocycleTorsor.proj (A.cocycle x)).op (universalSection A x hF)) = _
  rw [universalSection_map_proj, coverSection_map, lift_fst, lift_snd]

/-- Evaluation commutes with the action of the cocycle torsor. -/
theorem eval_act {Z : Over S} (g : Z ⟶ G.X) (f : Z ⟶ model A x) :
    eval A x hF (g • f) = A.act g (eval A x hF f) := by
  let q := CocycleTorsor.proj (A.cocycle x)
  let p : pullback f q ⟶ Z := pullback.fst f q
  let a : pullback f q ⟶ G.X ⊗ U := pullback.snd f q
  let : Flat p.left := property_pullback_fst @Flat f q inferInstance
  let : LocallyOfFinitePresentation p.left :=
    property_pullback_fst @LocallyOfFinitePresentation f q inferInstance
  let : Surjective p.left := property_pullback_fst @Surjective f q inferInstance
  apply Presieve.isSeparatedFor_singleton.mp (hF p).isSeparatedFor
  rw [← eval_naturality, A.naturality, ← eval_naturality, ModObj.comp_smul]
  have hf : p ≫ f = a ≫ q := pullback.condition
  have hmk : a ≫ q = CocycleTorsor.mk (A.cocycle x)
      (a ≫ fst G.X U) (a ≫ snd G.X U) := by
    rw [CocycleTorsor.mk, lift_comp_fst_snd]
  rw [hf, hmk, CocycleTorsor.smul_mk, eval_mk, eval_mk, A.mul_act]

/-- Evaluation is injective on every test scheme. -/
theorem eval_injective (Z : Over S) : Function.Injective (eval A x hF (Z := Z)) := by
  intro f g hfg
  have hX := CocycleTorsor.isIso_leftSMul (A.cocycle x)
  let d := torsorDiff hX f g
  have hd : d • f = g := torsorDiff_smul hX f g
  have he : A.act d (eval A x hF f) = eval A x hF f := by
    rw [← eval_act, hd, hfg]
  have hd1 : d = 1 := (A.eq_diff he).trans (A.eq_diff (A.one_act _)).symm
  simpa only [hd1, one_smul] using hd

/-- Evaluation is surjective on every test scheme, by descent of a local
lift along the pullback of the original cover. -/
theorem eval_surjective (Z : Over S) : Function.Surjective (eval A x hF (Z := Z)) := by
  intro z
  let W : Over S := Z ⊗ U
  let p : W ⟶ Z := fst Z U
  let a : W ⟶ U := snd Z U
  have hpb : IsPullback p.left a.left Z.hom U.hom :=
    IsPullback.of_hasPullback Z.hom U.hom
  let : Flat p.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Flat) hpb.flip inferInstance
  let : LocallyOfFinitePresentation p.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @LocallyOfFinitePresentation)
      hpb.flip inferInstance
  let : Surjective p.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @Surjective) hpb.flip
      inferInstance
  let : QuasiCompact p.left :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @QuasiCompact) hpb.flip
      inferInstance
  let : EffectiveEpi p.left := inferInstance
  let d := A.diff (F.map a.op x) (F.map p.op z)
  let m : W ⟶ model A x := CocycleTorsor.mk (A.cocycle x) d a
  have hm : eval A x hF m = F.map p.op z := by
    rw [eval_mk]
    exact A.diff_act _ _
  obtain ⟨f, hf⟩ := CocycleTorsor.exists_desc p m (fun {V} b c hbc => by
    apply eval_injective A x hF V
    rw [eval_naturality, eval_naturality, hm]
    simpa only [op_comp, F.map_comp, ConcreteCategory.comp_apply] using
      congrArg (fun k => F.map k.op z) hbc)
  refine ⟨f, ?_⟩
  apply Presieve.isSeparatedFor_singleton.mp (hF p).isSeparatedFor
  rw [← eval_naturality, hf, hm]

/-- The affine cocycle torsor represents the presheaf. -/
def representation : F.RepresentableBy (model A x) where
  homEquiv := Equiv.ofBijective (eval A x hF) ⟨eval_injective A x hF _, eval_surjective A x hF _⟩
  homEquiv_comp := eval_naturality A x hF

/-- With a smooth group, the affine cocycle torsor is a smooth affine surjective
model of the presheaf. -/
def smoothAffineModel [Smooth G.X.hom] : PresheafTorsor.SmoothAffineModel F :=
  ⟨model A x, representation A x hF, inferInstance,
    CocycleTorsor.smooth_hom (A.cocycle x), CocycleTorsor.surjective_hom (A.cocycle x)⟩

end Langlands.GroupScheme.FppfAffineModel
