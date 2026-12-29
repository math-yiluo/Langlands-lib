import Langlands.GroupScheme.KernelPair
import Langlands.AlgebraicGeometry.SmoothEtaleLocalSections
import Langlands.Ngo.Hitchin.FramingProjectionProof
import Langlands.Ngo.Hitchin.FramingAction

/-! # Étale orbits of local lifts through a group homomorphism -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.Framing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {B : Scheme.{u}} {U V W : Over B}

private theorem fst_pullback (i : U ⟶ V) (Z : Over B) :
    IsPullback (fst U Z) (i ⊗ₘ 𝟙 Z) i (fst V Z) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun c => lift c.fst (c.snd ≫ snd V Z)) ?_ ?_ ?_⟩⟩
  · intro c
    exact lift_fst _ _
  · intro c
    apply CartesianMonoidalCategory.hom_ext
    · simpa only [Category.assoc, tensorHom_fst, lift_fst_assoc] using c.condition
    · simp
  · intro c m hm hn
    apply CartesianMonoidalCategory.hom_ext
    · simpa using hm
    · simpa using congrArg (· ≫ snd V Z) hn

private theorem snd_pullback (i : U ⟶ V) (Z : Over B) :
    IsPullback (snd Z U) (𝟙 Z ⊗ₘ i) i (snd Z V) := by
  refine ⟨⟨by simp⟩, ⟨Limits.PullbackCone.IsLimit.mk _
    (fun c => lift (c.snd ≫ fst Z V) c.fst) ?_ ?_ ?_⟩⟩
  · intro c
    exact lift_snd _ _
  · intro c
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simpa only [Category.assoc, tensorHom_snd, lift_snd_assoc] using c.condition
  · intro c m hm hn
    apply CartesianMonoidalCategory.hom_ext
    · simpa using congrArg (· ≫ fst Z V) hn
    · simpa using hm

variable {G H : GroupScheme B}

/-- Translate a family of points in a group by a family of group elements. -/
def orbitMap (i : U ⟶ G.X) (m : V ⟶ G.X) : U ⊗ V ⟶ G.X :=
  (fst U V ≫ i) * (snd U V ≫ m)

theorem orbitMap_apply (i : U ⟶ G.X) (m : V ⟶ G.X) (v : W ⟶ U ⊗ V) :
    v ≫ orbitMap (G := G) i m = (v ≫ fst U V ≫ i) * (v ≫ snd U V ≫ m) := by
  rw [orbitMap, MonObj.comp_mul]

/-- The orbit map is a composite of two base changes, one of the cover of
the kernel and one of the composite of the family with the projection. -/
theorem orbitMap_cover (f : G ⟶ H) (i : U ⟶ G.X) (q : V ⟶ (kernel f).X)
    (hi : Etale (i.left ≫ f.hom.hom.left)) (hsi : Surjective (i.left ≫ f.hom.hom.left))
    (hq : Etale q.left) (hsq : Surjective q.left) :
    Etale (orbitMap (G := G) i (q ≫ (kernelι f).hom.hom)).left ∧
      Surjective (orbitMap (G := G) i (q ≫ (kernelι f).hom.hom)).left := by
  let a := 𝟙 U ⊗ₘ q
  let b := (i ⊗ₘ 𝟙 (kernel f).X) ≫ KernelPair.action f
  have ha : IsPullback (snd U V).left a.left q.left (snd U (kernel f).X).left :=
    (snd_pullback q U).map (Over.forget B)
  have hb : IsPullback (fst U (kernel f).X).left b.left
      (i.left ≫ f.hom.hom.left) f.hom.hom.left :=
    ((fst_pullback i (kernel f).X).paste_vert (KernelPair.isPullback f)).map (Over.forget B)
  have hab : orbitMap (G := G) i (q ≫ (kernelι f).hom.hom) = a ≫ b := by
    simp only [orbitMap, a, b, KernelPair.action, MonObj.comp_mul, tensorHom_fst,
      tensorHom_snd_assoc, tensorHom_fst_assoc, Category.id_comp]
  rw [hab, Over.comp_left]
  have : Etale a.left := MorphismProperty.of_isPullback (P := @Etale) ha hq
  have : Etale b.left := MorphismProperty.of_isPullback (P := @Etale) hb hi
  have : Surjective a.left := MorphismProperty.of_isPullback (P := @Surjective) ha hsq
  have : Surjective b.left := MorphismProperty.of_isPullback (P := @Surjective) hb hsi
  exact ⟨inferInstance, inferInstance⟩

/-- A smooth surjective homomorphism and an étale surjective parameterization
of its kernel give a family whose translates form an étale cover. -/
theorem exists_orbitMap_cover (f : G ⟶ H) (q : V ⟶ (kernel f).X)
    [Smooth f.hom.hom.left] [Surjective f.hom.hom.left] [Etale q.left] [Surjective q.left] :
    ∃ (U : Over B) (i : U ⟶ G.X), Etale (orbitMap (G := G) i (q ≫ (kernelι f).hom.hom)).left ∧
      Surjective (orbitMap (G := G) i (q ≫ (kernelι f).hom.hom)).left := by
  obtain ⟨Z, e, s, he, hs, h⟩ := Langlands.AlgebraicGeometry.hasEtaleLocalSections_of_smooth
    f.hom.hom.left
  let U : Over B := Over.mk (s ≫ G.X.hom)
  let i : U ⟶ G.X := Over.homMk s rfl
  refine ⟨U, i, orbitMap_cover f i q ?_ ?_ inferInstance inferInstance⟩
  · change Etale (s ≫ _)
    rwa [h]
  · change Surjective (s ≫ _)
    rwa [h]

end Langlands.Ngo.Hitchin.Framing

namespace Langlands.Ngo.Hitchin.RigidifiedRepresentation

open Langlands.AlgebraicGeometry.AlgebraicSpace Framing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k Ω : Type u} [Field k] [Field Ω] {X : Over (Spec (.of k))} {C : Over X.left}
  {J : CommGroupScheme C.left} {t : Spec (.of Ω) ⟶ Spec (.of k)}
  {p : Parameter X C (Over.mk t)} {x : Over.mk t ⟶ X}
  (E : RigidifiedRepresentation X J p x) [Smooth J.X.hom]

local notation "M" => markedGroup X J p x

/-- The orbit of a family of framed classes under changes of frame. -/
def frameOrbit {U : Over (Spec (.of Ω))} (i : U ⟶ E.group.X) :
    U ⊗ (M).X ⟶ E.group.X :=
  orbitMap (G := E.group.toGrp) i E.markingMap

theorem frameOrbit_apply {U Z : Over (Spec (.of Ω))} (i : U ⟶ E.group.X)
    (v : Z ⟶ U ⊗ (M).X) :
    letI := E.framingAction
    v ≫ E.frameOrbit i = (v ≫ snd U (M).X) • (v ≫ fst U (M).X ≫ i) := by
  let := E.framingAction
  rw [frameOrbit, orbitMap_apply, E.framingAction_apply, Category.assoc, mul_comm]

theorem exists_frameOrbit_cover [IsAlgClosed Ω] [IsAffineHom J.X.hom]
    (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t))) (centralizer X J p))
    (h : HasLocallyConstantSections (Over.mk (projection X (Over.mk t))) (centralizer X J p)) :
    ∃ (U : Over (Spec (.of Ω))) (i : U ⟶ E.group.X),
      Etale (E.frameOrbit i).left ∧ Surjective (E.frameOrbit i).left := by
  obtain ⟨f, hf⟩ := forget_hom P E
  obtain ⟨q, hq⟩ := marking_hom P E hf
  have hM : Smooth (M).X.hom :=
    MorphismProperty.pullback_snd (P := @Smooth) _ (mark X x) (centralizer_smooth X J p)
  have hA : IsAffineHom (M).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) _ (mark X x)
      (MorphismProperty.pullback_snd (P := @IsAffineHom) _ p.left ‹IsAffineHom J.X.hom›)
  have sf := Forgets.locallySurjective P E hf
  have sq := Marks.locallySurjective P E hf hq
  obtain ⟨_, ⟨n, hn⟩, he⟩ := projection_geometry f q E.smooth P.smooth hM hA sf sq
    (Marks.constant hq (𝟙 _) (by infer_instance) h)
  have : Smooth f.hom.hom.left := SmoothOfRelativeDimension.smooth n _
  have : Surjective f.hom.hom.left := by
    apply ReductionDescent.of_kernel f sf @Surjective
    exact ⟨fun z => ⟨η[(kernel f).X].left z, Subsingleton.elim _ _⟩⟩
  have : Surjective q.hom.hom.left :=
    OpenSubfunctorImages.scheme_surjective_of_isLocallySurjective _ sq
  have eq : q.hom.hom ≫ (kernelι f).hom.hom = E.markingMap := by
    simpa only [Category.id_comp] using (hq _ (𝟙 _)).trans (E.markingMap_apply (𝟙 _)).symm
  obtain ⟨U, i, hi⟩ := exists_orbitMap_cover f q.hom.hom
  rw [eq] at hi
  exact ⟨U, i, hi⟩

end Langlands.Ngo.Hitchin.RigidifiedRepresentation
