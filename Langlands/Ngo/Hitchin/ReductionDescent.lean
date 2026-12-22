import Langlands.GroupScheme.KernelPair
import Langlands.AlgebraicGeometry.Morphisms.FppfLocalAtTarget
import Langlands.AlgebraicGeometry.Morphisms.FpqcFiniteDescent
import Langlands.AlgebraicGeometry.AlgebraicSpace.OpenSubfunctorImages
import Langlands.GroupScheme.Reductive.FiniteCenterOfNoCentralSubgroups
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent

/-! # Descent along the local lifts of a reduction -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Ngo.Hitchin.ReductionDescent

variable {k : Type u} [Field k] {G H : GroupScheme (Spec (.of k))}

/-- Descend a property from the kernel by using the local lifts of the map. -/
theorem of_kernel (r : G ⟶ H)
    (hr : CategoryTheory.Presheaf.IsLocallySurjective (Scheme.fppfTopology.over _)
      ((schemeYoneda _).map r.hom.hom)) (P : MorphismProperty Scheme.{u})
    [IsZariskiLocalAtTarget P] [P.IsStableUnderBaseChange]
    [P.DescendsAlong (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation)]
    (hK : P (kernel r).X.hom) : P r.hom.hom.left := by
  let J := CategoryTheory.Presheaf.imageSieve ((schemeYoneda _).map r.hom.hom)
    (⟨𝟙 H.X⟩ : ((schemeYoneda _).obj H.X).obj (op H.X))
  have hJ : J ∈ Scheme.fppfTopology.over _ H.X := hr.imageSieve_mem (U := H.X) (ULift.up (𝟙 _))
  apply Langlands.AlgebraicGeometry.FppfLocal.of_fppfTopology_sieve P r.hom.hom.left
    (Sieve.overEquiv _ J) ((GrothendieckTopology.mem_over_iff Scheme.fppfTopology J).1 hJ)
  intro U f hf
  obtain ⟨⟨p⟩, hp⟩ := (Sieve.overEquiv_iff J f).1 hf
  let U' : Over (Spec (.of k)) := Over.mk (f ≫ H.X.hom)
  have hpf : p ≫ r.hom.hom = (Over.homMk f : U' ⟶ H.X) := by
    change (ULift.up (p ≫ r.hom.hom) : ULift.{u+1} (U' ⟶ H.X)) =
      ULift.up ((Over.homMk f : U' ⟶ H.X) ≫ 𝟙 H.X) at hp
    simpa only [Category.comp_id] using congrArg ULift.down hp
  have hp' : p.left ≫ r.hom.hom.left = f := congrArg Over.Hom.left hpf
  let a := (CategoryTheory.CartesianMonoidalCategory.fst G.X (kernel r).X).left
  have ha : P a := MorphismProperty.pullback_fst (P := P) G.X.hom (kernel r).X.hom hK
  have hpb := (IsPullback.of_hasPullback a p.left).flip.paste_vert
    (KernelPair.isPullback_scheme r)
  rw [hp'] at hpb
  exact ⟨_,_,_,hpb.flip,P.pullback_snd _ _ ha⟩

/-- An fppf locally surjective homomorphism with finite étale kernel is
a finite étale cover. -/
theorem finite_etale (r : G ⟶ H)
    (hr : CategoryTheory.Presheaf.IsLocallySurjective (Scheme.fppfTopology.over _)
      ((schemeYoneda _).map r.hom.hom)) (hf : IsFinite (kernel r).X.hom)
    (he : Etale (kernel r).X.hom) :
    IsFinite r.hom.hom.left ∧ Etale r.hom.hom.left ∧ Surjective r.hom.hom.left := by
  have het : Etale r.hom.hom.left := of_kernel r hr @Etale he
  exact ⟨of_kernel r hr @IsFinite hf,het,
    OpenSubfunctorImages.scheme_surjective_of_isLocallySurjective _ hr⟩

/-- All families of points are locally pulled back from the ground field. -/
def LocallyConstantPoints (Z : Over (Spec (.of k))) : Prop :=
  ∀ (T : Over (Spec (.of k))) (x : T ⟶ Z) (U : Sieve T),
    (∀ (S : Over (Spec (.of k))) (f : S ⟶ T) (c : Over.mk (𝟙 (Spec (.of k))) ⟶ Z),
      f ≫ x = (Over.homMk S.hom : S ⟶ Over.mk (𝟙 _)) ≫ c → U f) →
    U ∈ Scheme.fppfTopology.over _ T

/-- Any map to a scheme with locally constant points is flat, by descent
from the base changes over rational points. -/
theorem LocallyConstantPoints.flat {Z : Over (Spec (.of k))} (h : LocallyConstantPoints Z)
    {V : Scheme.{u}} (p : V ⟶ Z.left) : Flat p := by
  let J : Sieve Z := {
    arrows := fun {S} f => ∃ c : Over.mk (𝟙 (Spec (.of k))) ⟶ Z, f.left = S.hom ≫ c.left
    downward_closed := by
      intro S S' f hf g
      obtain ⟨c,hc⟩ := hf
      refine ⟨c, ?_⟩
      change g.left ≫ f.left = _
      rw [hc, ← Category.assoc, Over.w] }
  have hJ : J ∈ Scheme.fppfTopology.over _ Z := by
    refine h Z (𝟙 _) J ?_
    intro S f c hc
    rw [Category.comp_id] at hc
    exact ⟨c,congrArg Over.Hom.left hc⟩
  have : IsZariskiLocalAtTarget @Flat := HasRingHomProperty.instIsZariskiLocalAtTarget _
  let := instDescendsAlongSchemeMinMorphismPropertySurjectiveFlatLocallyOfFinitePresentationOfQuasiCompactOfIsZariskiLocalAtTarget @Flat
  apply Langlands.AlgebraicGeometry.FppfLocal.of_fppfTopology_sieve @Flat p
    (Sieve.overEquiv _ J) ((GrothendieckTopology.mem_over_iff Scheme.fppfTopology J).1 hJ)
  intro U f hf
  obtain ⟨c,hc⟩ := (Sieve.overEquiv_iff J f).1 hf
  change f = (f ≫ Z.hom) ≫ c.left at hc
  have hb := (IsPullback.of_hasPullback (Limits.pullback.snd p c.left) (f ≫ Z.hom)).paste_horiz
    (IsPullback.of_hasPullback p c.left)
  rw [← hc] at hb
  have hfield : ∀ {A : Scheme.{u}} (a : A ⟶ Spec (.of k)), Flat a := by intros; infer_instance
  have hflat : Flat (Limits.pullback.snd p c.left) := hfield _
  exact ⟨_,_,_,hb,MorphismProperty.pullback_snd (P := @Flat) _ _ hflat⟩

theorem LocallyConstantPoints.selfProd {Z : Over (Spec (.of k))} (h : LocallyConstantPoints Z) :
    LocallyConstantPoints (Over.mk (Limits.pullback.fst Z.hom Z.hom ≫ Z.hom)) := by
  let W := Over.mk (Limits.pullback.fst Z.hom Z.hom ≫ Z.hom)
  let a : W ⟶ Z := Over.homMk (Limits.pullback.fst Z.hom Z.hom) rfl
  let b : W ⟶ Z := Over.homMk (Limits.pullback.snd Z.hom Z.hom) Limits.pullback.condition.symm
  intro T x U hu
  let J : Sieve T := {
    arrows := fun {S} f => ∃ c : Over.mk (𝟙 (Spec (.of k))) ⟶ Z,
      f ≫ x ≫ a = (Over.homMk S.hom : S ⟶ Over.mk (𝟙 _)) ≫ c
    downward_closed := by
      intro S S' f hf g
      obtain ⟨c,hc⟩ := hf
      refine ⟨c, ?_⟩
      rw [Category.assoc,hc,← Category.assoc]
      congr 1
      exact Over.OverMorphism.ext (Over.w g) }
  have hJ : J ∈ Scheme.fppfTopology.over _ T := h T (x ≫ a) J (fun _ _ c hc => ⟨c,hc⟩)
  refine (Scheme.fppfTopology.over _).transitive hJ U ?_
  intro S f hf
  obtain ⟨c,hc⟩ := hf
  refine h S (f ≫ x ≫ b) _ ?_
  intro V g d hd
  let e : Over.mk (𝟙 (Spec (.of k))) ⟶ W := Over.homMk
    (Limits.pullback.lift c.left d.left ((Over.w c).trans (Over.w d).symm)) (by
      change _ ≫ Limits.pullback.fst _ _ ≫ _ = _
      rw [Limits.pullback.lift_fst_assoc, Over.w])
  have he₁ : e.left ≫ Limits.pullback.fst Z.hom Z.hom = c.left := Limits.pullback.lift_fst _ _ _
  have he₂ : e.left ≫ Limits.pullback.snd Z.hom Z.hom = d.left := Limits.pullback.lift_snd _ _ _
  refine hu V (g ≫ f) e ?_
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · change ((g.left ≫ f.left) ≫ x.left) ≫ a.left = (V.hom ≫ _) ≫ _
    rw [Category.assoc, Category.assoc, Category.assoc, he₁]
    have hc' : f.left ≫ x.left ≫ a.left = S.hom ≫ c.left := congrArg Over.Hom.left hc
    rw [hc',← Category.assoc, Over.w]
  · change ((g.left ≫ f.left) ≫ x.left) ≫ b.left = (V.hom ≫ _) ≫ _
    rw [Category.assoc,Category.assoc,Category.assoc,he₂]
    exact congrArg Over.Hom.left hd

/-- Local constancy forces a finite étale group when the group is affine
of finite type over an algebraically closed field. -/
theorem LocallyConstantPoints.finiteEtale [IsAlgClosed k] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (h : LocallyConstantPoints G.X) :
    IsFinite G.X.hom ∧ Etale G.X.hom := by
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  let e : Spec (.of k) ⟶ G.X.left := (1 : Over.mk (𝟙 _) ⟶ G.X).left
  have he : e ≫ G.X.hom = 𝟙 _ := Over.w (1 : Over.mk (𝟙 _) ⟶ G.X)
  have : Mono e := mono_of_mono_fac he
  have : Flat e := h.flat e
  have : LocallyOfFiniteType (e ≫ G.X.hom) := by rw [he]; infer_instance
  have : LocallyOfFiniteType e := locallyOfFiniteType_of_comp e G.X.hom
  have : IsOpenImmersion e := IsOpenImmersion.of_flat_of_mono e
  have ho : IsOpen ({e (IsLocalRing.closedPoint k)} : Set G.X.left) := by
    have h : Set.range e = {e (IsLocalRing.closedPoint k)} :=
      Set.range_eq_singleton (fun t => congrArg e (Subsingleton.elim t _))
    rw [← h]
    exact e.isOpenMap.isOpen_range
  refine ⟨FiniteCenterOfNoCentralSubgroups.isFinite_of_open_singleton G _ ho, ?_⟩
  have : Flat (Limits.pullback.diagonal G.X.hom) := h.selfProd.flat _
  have : IsOpenImmersion (Limits.pullback.diagonal G.X.hom) := IsOpenImmersion.of_flat_of_mono _
  exact Etale.of_formallyUnramified_of_flat _

end Langlands.Ngo.Hitchin.ReductionDescent
