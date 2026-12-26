import Langlands.Ngo.Hitchin.MarkingSections
import Langlands.Ngo.Hitchin.FramingDescent
import Langlands.GroupScheme.AffineBaseChangeCoherence

/-! # Geometry of forgetting a frame -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin
namespace Framing

section
variable {Ω : Type u} [Field Ω] {G H : GroupScheme (Spec (.of Ω))}

/-- Equality with a constant after inclusion in the ambient group gives
equality with a constant in the kernel itself. -/
private theorem constant_lift (q : G ⟶ H) (V : Over (Spec (.of Ω))) (y : V ⟶ (kernel q).X)
    (c : Over.mk (𝟙 (Spec (.of Ω))) ⟶ G.X)
    (h : y ≫ (kernelι q).hom.hom = (Over.homMk V.hom : V ⟶ Over.mk (𝟙 _)) ≫ c) :
    ∃ d : Over.mk (𝟙 (Spec (.of Ω))) ⟶ (kernel q).X,
      y = (Over.homMk V.hom : V ⟶ Over.mk (𝟙 _)) ≫ d := by
  cases isEmpty_or_nonempty V.left with
  | inl hv =>
    exact ⟨1, Over.OverMorphism.ext ((isInitialOfIsEmpty (X := V.left)).hom_ext _ _)⟩
  | inr hv =>
    have : Surjective V.hom := ⟨fun z => ⟨Classical.choice hv, Subsingleton.elim _ _⟩⟩
    have : Epi V.hom := Flat.epi_of_flat_of_surjective _
    let b : V ⟶ Over.mk (𝟙 (Spec (.of Ω))) := Over.homMk V.hom
    have hc : c ≫ q.hom.hom = 1 := by
      apply Over.OverMorphism.ext
      apply (cancel_epi V.hom).mp
      have he : b ≫ c ≫ q.hom.hom = b ≫ (1 : Over.mk (𝟙 _) ⟶ H.X) := by
        rw [← Category.assoc, ← h, MonObj.comp_one]
        exact (kernelPointsEquiv q V y).property
      exact congrArg Over.Hom.left he
    let d := (kernelPointsEquiv q _).symm ⟨c,hc⟩
    have hd : d ≫ (kernelι q).hom.hom = c :=
      congrArg Subtype.val ((kernelPointsEquiv q _).apply_symm_apply ⟨c,hc⟩)
    refine ⟨d, (cancel_mono (kernelι q).hom.hom).mp ?_⟩
    rw [Category.assoc, hd, h]
end

section
variable {S U : Scheme.{u}} (b : U ⟶ S) {J K : CommGroupScheme S} (j : J ⟶ K)
  {T V : Over U}

private theorem underlying_iso [IsIso j] : IsIso (CommGroupScheme.groupHom j).hom.hom := by
  refine ⟨(CommGroupScheme.groupHom (inv j)).hom.hom, ?_, ?_⟩
  · exact congrArg (fun i => (CommGroupScheme.groupHom i).hom.hom) (IsIso.hom_inv_id j)
  · exact congrArg (fun i => (CommGroupScheme.groupHom i).hom.hom) (IsIso.inv_hom_id j)

private theorem change_point (g : T ⟶ ((CommGroupScheme.baseChange b).obj J).X) :
    baseChangePointsEquiv b K.toGrp T
        (g ≫ (CommGroupScheme.groupHom ((CommGroupScheme.baseChange b).map j)).hom.hom) =
      baseChangePointsEquiv b J.toGrp T g ≫ (CommGroupScheme.groupHom j).hom.hom := by
  apply Over.OverMorphism.ext
  rw [baseChangePointsEquiv_left, Over.comp_left, Over.comp_left, baseChangePointsEquiv_left,
    Category.assoc, Category.assoc]
  exact congrArg (g.left ≫ ·) (Limits.pullback.lift_fst _ _ _)

private theorem restrict_point (f : V ⟶ T) (g : T ⟶ ((CommGroupScheme.baseChange b).obj J).X) :
    baseChangePointsEquiv b J.toGrp V (f ≫ g) =
      (Over.map b).map f ≫ baseChangePointsEquiv b J.toGrp T g := by
  apply Over.OverMorphism.ext
  rw [baseChangePointsEquiv_left, Over.comp_left, Over.comp_left, baseChangePointsEquiv_left,
    Category.assoc]
  rfl
end

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J₀ : CommGroupScheme C.left} [Smooth J₀.X.hom] {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  {P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p)}
  {E : RigidifiedRepresentation X J₀ p x}

local notation "Y" => Over.mk (projection X (Over.mk t))

theorem Marks.constant {f : E.group.toGrp ⟶ P.group.toGrp}
    {q : (markedGroup X J₀ p x).toGrp ⟶ kernel f} (hq : Marks P E q)
    {K : CommGroupScheme (family X (Over.mk t)).left} (j : centralizer X J₀ p ⟶ K)
    (hj : IsIso ((CommGroupScheme.baseChange (mark X x)).map j))
    (hK : HasLocallyConstantSections Y K) :
    ReductionDescent.LocallyConstantPoints (kernel q).X := by
  intro T y U hu
  let g := y ≫ (kernelι q).hom.hom
  obtain ⟨c,hc⟩ := Marks.section_of_kernel P E hq g (kernelPointsEquiv q T y).property
  let m := (CommGroupScheme.groupHom ((CommGroupScheme.baseChange (mark X x)).map j)).hom.hom
  have : IsIso m := underlying_iso _
  let a := (CommGroupScheme.groupHom j).hom.hom
  have hg : baseChangePointsEquiv (mark X x) K.toGrp T (g ≫ m) =
      familyMark X x T ≫ c ≫ a := by
    rw [change_point (mark X x) j g, ← hc, Category.assoc]
  refine hK T (c ≫ a) U ?_
  intro V l d hd
  let B := Over.mk (𝟙 (Spec (.of Ω)))
  let b : V ⟶ B := Over.homMk V.hom
  let z := (baseChangePointsEquiv (mark X x) K.toGrp B).symm (familyMark X x B ≫ d)
  have he : l ≫ g ≫ m = b ≫ z := by
    apply (baseChangePointsEquiv (mark X x) K.toGrp V).injective
    rw [restrict_point (mark X x) (J := K) l, restrict_point (mark X x) (J := K) b,
      hg, show baseChangePointsEquiv (mark X x) K.toGrp B z = _ from
        (baseChangePointsEquiv (mark X x) K.toGrp B).apply_symm_apply _,
      ← Category.assoc, ← familyMark_natural, Category.assoc, hd,
      ← Category.assoc, familyMark_natural, Category.assoc]
  have h' : (l ≫ y) ≫ (kernelι q).hom.hom = b ≫ z ≫ inv m := by
    rw [Category.assoc, ← Category.assoc b, ← he, Category.assoc, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  obtain ⟨u,hu'⟩ := constant_lift q V (l ≫ y) (z ≫ inv m) h'
  exact hu V l u hu'

end Framing

theorem framingProjection : FramingProjectionStatement.{u} := by
  intro k Ω _ _ _ X C J₀ hJ ha t p x K j hj hK P E
  obtain ⟨f,hf⟩ := Framing.forget_hom P E
  obtain ⟨q,hq⟩ := Framing.marking_hom P E hf
  have hM : Smooth (markedGroup X J₀ p x).X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) _ (mark X x) (centralizer_smooth X J₀ p)
  have hA : IsAffineHom (markedGroup X J₀ p x).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ (mark X x)
      (MorphismProperty.pullback_snd (P := @IsAffineHom) _ p.left ha)
  obtain ⟨hf',hd,hq'⟩ := Framing.projection_geometry f q E.smooth P.smooth hM hA
    (Framing.Forgets.locallySurjective P E hf) (Framing.Marks.locallySurjective P E hf hq)
    (Framing.Marks.constant hq j hj hK)
  exact ⟨f,Framing.Forgets.compatible P E hf,hf',hd,q,hq'⟩

/-- A geometric point in the open of agreement can be used as the mark. -/
theorem framingProjection_of_mem {k Ω : Type u} [Field k] [Field Ω] [IsAlgClosed Ω]
    (X : Over (Spec (.of k))) {C : Over X.left}
    (J₀ : CommGroupScheme C.left) [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
    {t : Spec (.of Ω) ⟶ Spec (.of k)} (p : Parameter X C (Over.mk t))
    (x : Over.mk t ⟶ X) {K : CommGroupScheme (family X (Over.mk t)).left}
    (j : centralizer X J₀ p ⟶ K) (V : (family X (Over.mk t)).left.Opens)
    (hj : IsIso ((CommGroupScheme.baseChange V.ι).map j))
    (hx : mark X x (IsLocalRing.closedPoint Ω) ∈ V)
    (hK : HasLocallyConstantSections (Over.mk (projection X (Over.mk t))) K)
    (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J₀ p))
    (E : RigidifiedRepresentation X J₀ p x) : HasFramingProjection X J₀ p x P E := by
  have h : Set.range ⇑(mark X x) ⊆ Set.range ⇑V.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨y,rfl⟩
    have he : y = IsLocalRing.closedPoint Ω := Subsingleton.elim (α := ↥(Spec (.of Ω))) y _
    rwa [he]
  let b := IsOpenImmersion.lift V.ι (mark X x) h
  let e := CommGroupScheme.baseChangeCompAlong V.ι b (mark X x)
    (IsOpenImmersion.lift_fac V.ι (mark X x) h).symm
  exact framingProjection k Ω X J₀ p x K j
    ((NatIso.isIso_map_iff e j).mpr ((CommGroupScheme.baseChange b).map_isIso _)) hK P E

end Langlands.Ngo.Hitchin
