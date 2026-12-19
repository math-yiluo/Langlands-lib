import Langlands.GroupScheme.Reductive.RelativeDerivedInputs
import Langlands.GroupScheme.Absolute.CocharacterDescentGroup

/-! # Descent of homomorphisms along fppf covering families -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.Descent.FppfCoverHomDescent

variable {S : Scheme.{u}}
  (𝒰 : Scheme.Cover.{u} (Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation)) S)

/-- Pullbacks of the cover detect equality of scheme maps. -/
theorem schemeHom_ext {X Y : Scheme.{u}} (s : X ⟶ S) {a b : X ⟶ Y}
    (h : ∀ i, pullback.fst s (𝒰.f i) ≫ a = pullback.fst s (𝒰.f i) ≫ b) : a = b := by
  let 𝒱 := 𝒰.pullback₁ s
  haveI := RelativeDerived.effectiveEpiFamily_fppfCover 𝒱
  exact EffectiveEpiFamily.hom_ext 𝒱.X 𝒱.f a b h

/-- Restriction of schemes to all members of the cover. -/
abbrev restriction : Over S ⥤ ∀ i, Over (𝒰.X i) :=
  Functor.pi' (fun i => Over.pullback (𝒰.f i))

/-- The restriction functor is faithful. -/
theorem restrictionFaithful : (restriction 𝒰).Faithful where
  map_injective {X Y} {a b} h := by
    apply Over.OverMorphism.ext
    apply schemeHom_ext 𝒰 X.hom
    intro i
    have hi := congrArg (fun k => (k i).left ≫ pullback.fst Y.hom (𝒰.f i)) h
    simpa only [restriction, Functor.pi'_map, Over.pullback_map_left, pullback.lift_fst] using hi

variable {C D : GroupScheme S}
  (a : ∀ i, (baseChange (𝒰.f i)).obj C ⟶ (baseChange (𝒰.f i)).obj D)

/-- Local maps have the same value on every pair of points with equal original
source projection, including points lying over different cover members. -/
def Compatible : Prop :=
  ∀ {Z : Scheme.{u}} (i j : 𝒰.I₀)
    (x : Z ⟶ pullback C.X.hom (𝒰.f i)) (y : Z ⟶ pullback C.X.hom (𝒰.f j)),
    x ≫ pullback.fst C.X.hom (𝒰.f i) = y ≫ pullback.fst C.X.hom (𝒰.f j) →
    x ≫ (a i).hom.hom.left ≫ pullback.fst D.X.hom (𝒰.f i) =
      y ≫ (a j).hom.hom.left ≫ pullback.fst D.X.hom (𝒰.f j)

variable (ha : Compatible 𝒰 a)

/-- Descend the local underlying maps through the pulled-back covering family. -/
def underlying : C.X.left ⟶ D.X.left :=
  haveI := RelativeDerived.effectiveEpiFamily_fppfCover (𝒰.pullback₁ C.X.hom)
  EffectiveEpiFamily.desc (𝒰.pullback₁ C.X.hom).X (𝒰.pullback₁ C.X.hom).f
    (fun i => (a i).hom.hom.left ≫ pullback.fst D.X.hom (𝒰.f i)) ha

@[reassoc]
theorem underlying_fac (i : 𝒰.I₀) :
    pullback.fst C.X.hom (𝒰.f i) ≫ underlying 𝒰 a ha =
      (a i).hom.hom.left ≫ pullback.fst D.X.hom (𝒰.f i) := by
  haveI := RelativeDerived.effectiveEpiFamily_fppfCover (𝒰.pullback₁ C.X.hom)
  exact EffectiveEpiFamily.fac (𝒰.pullback₁ C.X.hom).X (𝒰.pullback₁ C.X.hom).f _ _ i

theorem underlying_over : underlying 𝒰 a ha ≫ D.X.hom = C.X.hom := by
  apply schemeHom_ext 𝒰 C.X.hom
  intro i
  rw [← Category.assoc, underlying_fac, Category.assoc, pullback.condition]
  have hw : (a i).hom.hom.left ≫ pullback.snd D.X.hom (𝒰.f i) =
      pullback.snd C.X.hom (𝒰.f i) := Over.w (a i).hom.hom
  simpa only [← Category.assoc, hw] using (pullback.condition (f := C.X.hom) (g := 𝒰.f i)).symm

/-- The actual descended map over the original base. -/
def overHom : C.X ⟶ D.X := Over.homMk (underlying 𝒰 a ha) (underlying_over 𝒰 a ha)

theorem pullback_overHom (i : 𝒰.I₀) :
    (Over.pullback (𝒰.f i)).map (overHom 𝒰 a ha) = (a i).hom.hom := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (pullback.lift_fst _ _ _).trans (underlying_fac 𝒰 a ha i)
  · exact (pullback.lift_snd _ _ _).trans (Over.w (a i).hom.hom).symm

open MonoidalCategory CartesianMonoidalCategory

local instance pointwiseCartesianMonoidalCategory :
    CartesianMonoidalCategory (∀ i, Over (𝒰.X i)) where
  toMonoidalCategory := Pi.monoidalCategory
  isTerminalTensorUnit := .ofUniqueHom (fun X i => toUnit (X i)) (by
    intro X m; funext i; exact toUnit_unique _ _)
  fst X Y i := SemiCartesianMonoidalCategory.fst (X i) (Y i)
  snd X Y i := SemiCartesianMonoidalCategory.snd (X i) (Y i)
  fst_def X Y := by funext i; exact fst_def (X i) (Y i)
  snd_def X Y := by funext i; exact snd_def (X i) (Y i)
  tensorProductIsBinaryProduct X Y := BinaryFan.IsLimit.mk _
    (fun f g i => lift (f i) (g i))
    (fun f g => funext (fun i => lift_fst (f i) (g i)))
    (fun f g => funext (fun i => lift_snd (f i) (g i)))
    (fun f g m hf hg => funext (fun i =>
      hom_ext _ _ (by simpa using congrFun hf i) (by simpa using congrFun hg i)))

/-- The local homomorphisms form a homomorphism between pointwise group objects. -/
def componentGroupHom : (restriction 𝒰).mapGrp.obj C ⟶ (restriction 𝒰).mapGrp.obj D :=
  Grp.homMk'' (fun i => (a i).hom.hom)
    (by funext i; exact IsMonHom.one_hom (a i).hom.hom)
    (by funext i; exact IsMonHom.mul_hom (a i).hom.hom)

/-- Faithful monoidal restriction reflects the homomorphism laws. -/
theorem overHom_isMonHom : IsMonHom (overHom 𝒰 a ha) := by
  letI := restrictionFaithful 𝒰
  have hm : (restriction 𝒰).map (overHom 𝒰 a ha) =
      (componentGroupHom 𝒰 a).hom.hom := funext (pullback_overHom 𝒰 a ha)
  haveI : IsMonHom ((restriction 𝒰).map (overHom 𝒰 a ha)) := by
    rw [hm]; infer_instance
  exact GaloisCocharacterDescent.isMonHom_of_faithfulMap (restriction 𝒰) _

/-- The actual descended group-scheme homomorphism. -/
def hom : C ⟶ D :=
  letI := overHom_isMonHom 𝒰 a ha
  Grp.homMk (overHom 𝒰 a ha)

@[simp]
theorem baseChange_hom (i : 𝒰.I₀) : (baseChange (𝒰.f i)).map (hom 𝒰 a ha) = a i := by
  apply Grp.hom_ext
  exact pullback_overHom 𝒰 a ha i

/-- Cover restrictions detect equality of actual group homomorphisms. -/
theorem groupHom_ext {b c : C ⟶ D}
    (h : ∀ i, (baseChange (𝒰.f i)).map b = (baseChange (𝒰.f i)).map c) : b = c := by
  apply Grp.hom_ext
  exact (restrictionFaithful 𝒰).map_injective (funext (fun i =>
    congrArg (fun k => k.hom.hom) (h i)))

/-- Exact recovery characterizes the descended homomorphism. -/
theorem unique (b : C ⟶ D) (hb : ∀ i, (baseChange (𝒰.f i)).map b = a i) :
    b = hom 𝒰 a ha :=
  groupHom_ext 𝒰 (fun i => (hb i).trans (baseChange_hom 𝒰 a ha i).symm)

end Langlands.GroupScheme.Descent.FppfCoverHomDescent
