import Langlands.Cohomology.ArtinComparison.ProperGAGAFrames
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! # Analytification of sheaves of modules on a complex scheme -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

/-- The continuous map taking a complex point to its scheme point. -/
def complexPointToScheme (R : Over (Spec (.of ℂ))) : complexPoints R ⟶ R.left.toTopCat :=
  TopCat.ofHom (X := complexPoints R) (Y := R.left.toTopCat)
    { toFun := fun x => ((rationalPointEquiv ℂ R).symm x).left (IsLocalRing.closedPoint ℂ)
      continuous_toFun := continuous_def.2 fun U hU => (complexZariskiOpen R ⟨U, hU⟩).isOpen }

@[simp]
theorem complexPointToScheme_preimage (R : Over (Spec (.of ℂ))) (U : R.left.Opens) :
    (Opens.map (complexPointToScheme R)).obj U = complexZariskiOpen R U := rfl

/-- Analytification of regular functions commutes with restriction. -/
theorem complexAnalytification_restrict {R : Over (Spec (.of ℂ))} {U W : R.left.Opens}
    (i : W ⟶ U) (a : Γ(R.left, U)) :
    complexAnalytification R W (R.left.presheaf.map i.op a) =
      complexHolomorphicRestrict ((Opens.map (complexPointToScheme R)).map i)
        (complexAnalytification R U a) := by
  apply Subtype.ext
  funext x
  exact complexLocalValue_res i.le a x.2

/-- The ringed-space map from the complex points with their scalar holomorphic sheaf
into the scheme. Its components on opens are evaluation of regular functions. -/
def complexAnalytificationMap (R : Over (Spec (.of ℂ))) :
    ({ carrier := complexPoints R, presheaf := (complexHolomorphicSheaf R).presheaf,
       IsSheaf := (complexHolomorphicSheaf R).property } : SheafedSpace CommRingCat) ⟶
      R.left.toLocallyRingedSpace.toSheafedSpace :=
  InducedCategory.homMk
    { base := complexPointToScheme R
      c :=
        { app := fun U => CommRingCat.ofHom (complexAnalytification R U.unop)
          naturality := fun U W i => by
            ext a
            exact complexAnalytification_restrict i.unop a } }

/-- The scalar holomorphic sheaf with its values in `RingCat`. -/
abbrev complexHolomorphicRings (R : Over (Spec (.of ℂ))) : (complexPoints R).Sheaf RingCat :=
  (sheafCompose _ (forget₂ CommRingCat RingCat)).obj (complexHolomorphicSheaf R)

/-- The map from the structure sheaf to the pushforward of the holomorphic scalar sheaf,
viewed as a morphism of sheaves of rings. -/
def complexAnalytificationRingMap (R : Over (Spec (.of ℂ))) :
    R.left.ringCatSheaf ⟶
      (TopCat.Sheaf.pushforward RingCat (complexPointToScheme R)).obj
        (complexHolomorphicRings R) where
  hom := Functor.whiskerRight (complexAnalytificationMap R).hom.c _

set_option backward.isDefEq.respectTransparency.types false in
/-- Analytification of modules is pullback of modules along the ringed-space map. -/
def complexModuleAnalytification (R : Over (Spec (.of ℂ))) :
    R.left.Modules ⥤ SheafOfModules.{0} (complexHolomorphicRings R) :=
  SheafOfModules.pullback (F := Opens.map (complexPointToScheme R))
    (J := Opens.grothendieckTopology R.left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints R)) (complexAnalytificationRingMap R)

/-- The sheaf of modules underlying an algebra over the scalar holomorphic sheaf. -/
def analyticAlgebraModule {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
    (s : complexHolomorphicSheaf R ⟶ A) : SheafOfModules.{0} (complexHolomorphicRings R) :=
  (SheafOfModules.restrictScalars
    ((sheafCompose _ (forget₂ CommRingCat RingCat)).map s)).obj
      (SheafOfModules.unit ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj A))

end Langlands.Cohomology.ArtinComparison
