import Langlands.Global.AdelicSpreadModelMorphisms
import Langlands.Global.AdelicGenericFiberPoints
import Langlands.Global.AdelicSIntegersColimitProof
import Langlands.Global.AdelicSIntegersNoetherianProof
import Langlands.AlgebraicGeometry.SchemeLimitModelSpectrum
import Langlands.Global.AdelicSpreadProductProof

/-! # Simultaneous descent of finitely many model morphisms -/

noncomputable section

universe u v

set_option maxHeartbeats 800000
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits Opposite
open _root_.AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.PointTopology.SpreadModelMorphisms

variable {I : Type u} [Category.{u} I]
  (D : I ⥤ Scheme.{u}) {B : Scheme.{u}}
  (t : D ⟶ (Functor.const I).obj B) (c : Cone D) (p : c.pt ⟶ B)
  (hp : ∀ i, c.π.app i ≫ t.app i = p)

private lemma exists_modelMorphism_along {i j : I} (a : j ⟶ i)
    (X Z : Over B)
    (f : (Over.pullback p).obj X ⟶ (Over.pullback p).obj Z)
    (fi : (Over.pullback (t.app i)).obj X ⟶ (Over.pullback (t.app i)).obj Z)
    (hi : modelConeLeg D t c p hp X i ≫ fi.left =
      f.left ≫ modelConeLeg D t c p hp Z i) :
    ∃ fj : (Over.pullback (t.app j)).obj X ⟶ (Over.pullback (t.app j)).obj Z,
      modelConeLeg D t c p hp X j ≫ fj.left =
        f.left ≫ modelConeLeg D t c p hp Z j := by
  have ht : D.map a ≫ t.app i = t.app j := by simp
  let transition (W : Over B) :
      ((Over.pullback (t.app j)).obj W).left ⟶ ((Over.pullback (t.app i)).obj W).left :=
    pullback.lift (pullback.fst W.hom (t.app j))
      (pullback.snd W.hom (t.app j) ≫ D.map a) (by
        rw [Category.assoc, ht, pullback.condition])
  have hleg (W : Over B) :
      modelConeLeg D t c p hp W j ≫ transition W = modelConeLeg D t c p hp W i := by
    apply pullback.hom_ext
    · simp [transition]
    · simp [transition]
  have hfi : fi.left ≫ pullback.snd Z.hom (t.app i) = pullback.snd X.hom (t.app i) :=
    Over.w fi
  let g : ((Over.pullback (t.app j)).obj X).left ⟶ ((Over.pullback (t.app j)).obj Z).left :=
    pullback.lift (transition X ≫ fi.left ≫ pullback.fst Z.hom (t.app i))
      (pullback.snd X.hom (t.app j)) (by
        simp only [Category.assoc, pullback.condition, reassoc_of% hfi]
        rw [← Category.assoc, show transition X ≫ pullback.snd X.hom (t.app i) =
          pullback.snd X.hom (t.app j) ≫ D.map a by simp [transition], Category.assoc, ht])
  refine ⟨Over.homMk g (by simp [g]), ?_⟩
  have hf : f.left ≫ pullback.snd Z.hom p = pullback.snd X.hom p := Over.w f
  apply pullback.hom_ext
  · have hfst := congrArg (fun q => q ≫ pullback.fst Z.hom (t.app i)) hi
    simp only [Category.assoc, modelConeLeg_fst] at hfst
    simpa only [g, Category.assoc, Over.homMk_left, pullback.lift_fst, modelConeLeg_fst,
      reassoc_of% (hleg X)] using hfst
  · simp only [g, Category.assoc, Over.homMk_left, pullback.lift_snd, modelConeLeg_snd,
      reassoc_of% hf]

/-- Finitely many morphisms on the limit fibre descend to a common stage with
their prescribed comparison squares. The sources and targets may vary. -/
lemma exists_modelMorphisms [IsCofiltered I] [∀ i, IsAffine (D.obj i)]
    (hc : IsLimit c) {ι : Type v} [Finite ι] (X Z : ι → Over B)
    [∀ a, QuasiCompact (X a).hom] [∀ a, QuasiSeparated (X a).hom]
    [∀ a, LocallyOfFinitePresentation (Z a).hom]
    (f : ∀ a, (Over.pullback p).obj (X a) ⟶ (Over.pullback p).obj (Z a)) :
    ∃ (j : I) (fj : ∀ a, (Over.pullback (t.app j)).obj (X a) ⟶
        (Over.pullback (t.app j)).obj (Z a)),
      ∀ a, modelConeLeg D t c p hp (X a) j ≫ (fj a).left =
        (f a).left ≫ modelConeLeg D t c p hp (Z a) j := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  choose i fi hi using fun a => exists_modelMorphism D t c p hp (X a) hc (Z a) (f a)
  obtain ⟨j, hj⟩ := IsCofiltered.inf_objs_exists (Finset.univ.image i)
  choose fj hfj using fun a => exists_modelMorphism_along D t c p hp
    (hj (Finset.mem_image_of_mem i (Finset.mem_univ a))).some (X a) (Z a) (f a) (fi a) (hi a)
  exact ⟨j, fj, hfj⟩

end Langlands.AlgebraicGeometry.PointTopology.SpreadModelMorphisms

namespace Langlands.Global

open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointTopology.SpreadModelMorphisms
open Langlands.AlgebraicGeometry.SchemeLimitModel

variable (K : Type u) [Field K] [NumberField K] (S : Finset (FinitePlace K))

/-- The generic fibre of the base-changed model is canonically the original
generic fibre. -/
def numberFieldModelGenericFiberBaseChangeIso {T : Finset (FinitePlace K)}
    (hST : S ⊆ T) (X : Over (Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K)))) :
    numberFieldModelGenericFiber K T (numberFieldLevelModelBaseChange K hST X) ≅
      numberFieldModelGenericFiber K S X :=
  Langlands.Global.numberProductGenericFiberCompIso K S X hST

/-- Let finitely many source models over the ring of `S`-integers be quasi-compact
and locally of finite type, and the target models locally of finite type. Then a
finite family of morphisms between their generic fibres extends over one ring of
`T`-integers. The generic-fibre maps agree under the canonical iterated
base-change isomorphisms. -/
theorem exists_numberFieldLevelModelMorphisms {ι : Type v} [Finite ι]
    (X Z : ι → Over (Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K))))
    [∀ a, LocallyOfFiniteType (X a).hom] [∀ a, QuasiCompact (X a).hom]
    [∀ a, LocallyOfFiniteType (Z a).hom]
    (f : ∀ a, numberFieldModelGenericFiber K S (X a) ⟶
      numberFieldModelGenericFiber K S (Z a)) :
    ∃ (T : AdelicLevelIndexAbove S) (fT : ∀ a,
        numberFieldLevelModelBaseChange K T.property (X a) ⟶
          numberFieldLevelModelBaseChange K T.property (Z a)),
      ∀ a, (Over.pullback
          (Spec.map (CommRingCat.ofHom ((T.val : Set (FinitePlace K)).integer K).toSubring.subtype))).map
          (fT a) ≫ (numberFieldModelGenericFiberBaseChangeIso K S T.property (Z a)).hom =
        (numberFieldModelGenericFiberBaseChangeIso K S T.property (X a)).hom ≫ f a := by
  let R := (S : Set (FinitePlace K)).integer K
  let D := numberFieldSIntegersOverDiagram K S
  let c := numberFieldSIntegersOverCocone K S
  let : IsNoetherianRing R := (adelicSIntegersNoetherian.2 K S).1
  let : ∀ a : ι, IsLocallyNoetherian (X a).left :=
    fun a => LocallyOfFiniteType.isLocallyNoetherian (X a).hom
  obtain ⟨i, fi, hi⟩ := exists_modelMorphisms (spectrumDiagram R D) (spectrumStructure R D)
    (spectrumCone R D c) (spectrumBaseMap R D c) (spectrumCone_compat R D c)
    (spectrumConeIsLimit R D c (numberFieldSIntegersOverIsColimit K S)) X Z f
  exact ⟨i.unop, fi, fun a => modelConeLeg_naturality (spectrumDiagram R D) (spectrumStructure R D)
    (spectrumCone R D c) (spectrumBaseMap R D c) (spectrumCone_compat R D c) (X a) (Z a)
    i (f a) (fi a) (hi a)⟩

end Langlands.Global
