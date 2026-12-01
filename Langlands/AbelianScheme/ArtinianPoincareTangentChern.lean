import Langlands.AbelianScheme.ArtinianPoincareTangentStructureH1
import Langlands.AlgebraicGeometry.AffineCechDeRhamTangentChern
import Langlands.AlgebraicGeometry.Picard.CubeRelativeTransport
import Langlands.AlgebraicGeometry.Picard.LineBundleIsoLemmas

/-! # First Chern tangent evaluation of the actual Poincaré bundle -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry.AffineCechDeRham

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening
open Langlands.Scheme Langlands.SchemeModule

/-- The chosen Poincaré bundle on the product in the slice over the base. -/
def poincareProductLineBundle {S : Scheme.{u}} (A : AbelianScheme S) (hA : HasDualScheme A) :
    LineBundle (A.X ⨯ dualScheme A hA).left :=
  (LineBundle.pullback (relativeSpaceProdIso A.X (dualScheme A hA)).inv).obj
    ((RigidifiedLineBundle.forget _).obj (poincareFamily A hA))

variable {k : Type u} [Field k] (A : AbelianScheme (Spec (CommRingCat.of k))) (hA : HasDualScheme A)

local notation "D" => dualScheme A hA
local notation "P" => A.X ⨯ D

/-- The actual dual-number point of the chosen dual determined by a tangent vector. -/
def dualTangentNumberPoint (t : tangentSpaceAtPoint D (dualOrigin A hA)) : dualNumberTest k ⟶ D :=
  rationalStalkDerivationPoint D (dualOrigin A hA)
    (tangentSpaceAtPointDerivationEquiv D (dualOrigin A hA) t)

/-- The actual product-valued map on the thickening of `A` given by a tangent
vector of the dual and the projection to `A`. -/
def dualTangentPoincareMap (t : tangentSpaceAtPoint D (dualOrigin A hA)) :
    thickening A.X.hom ⟶ (P).left :=
  (relativeSpaceSymmetry A.X.hom (dualNumberTest k)).inv ≫
    (relativeSpace A.X.hom).map (dualTangentNumberPoint A hA t) ≫ (relativeSpaceProdIso A.X D).hom

@[reassoc (attr := simp)]
lemma dualTangentPoincareMap_fst (t : tangentSpaceAtPoint D (dualOrigin A hA)) :
    dualTangentPoincareMap A hA t ≫ (prod.fst : P ⟶ A.X).left = projection A.X.hom := by
  simp only [dualTangentPoincareMap, Category.assoc, relativeSpaceProdIso_hom_fst,
    relativeSpace_map_snd, relativeSpaceSymmetry, pullbackSymmetry_inv_comp_snd]
  rfl

@[reassoc (attr := simp)]
lemma dualTangentPoincareMap_snd (t : tangentSpaceAtPoint D (dualOrigin A hA)) :
    dualTangentPoincareMap A hA t ≫ (prod.snd : P ⟶ D).left =
      structureMap A.X.hom ≫ (dualTangentNumberPoint A hA t).left := by
  simp only [dualTangentPoincareMap, Category.assoc, relativeSpaceProdIso_hom_snd,
    relativeProjection]
  have e := (relativeProjection A.X.hom).naturality (dualTangentNumberPoint A hA t)
  change (relativeSpace A.X.hom).map (dualTangentNumberPoint A hA t) ≫ pullback.fst _ _ =
    pullback.fst _ _ ≫ (dualTangentNumberPoint A hA t).left at e
  rw [e, relativeSpaceSymmetry, pullbackSymmetry_inv_comp_fst_assoc]
  rfl

lemma dualTangentPoincareMap_over (t : tangentSpaceAtPoint D (dualOrigin A hA)) :
    dualTangentPoincareMap A hA t ≫ (P).hom = projection A.X.hom ≫ A.X.hom := by
  rw [← Over.w (prod.fst : P ⟶ A.X), ← Category.assoc, dualTangentPoincareMap_fst]

/-- Pulling back the Poincaré bundle on the slice product gives the actual
line bundle in the tangent comparison. -/
def dualTangentPoincarePullbackIso (t : tangentSpaceAtPoint D (dualOrigin A hA)) :
    (LineBundle.pullback (dualTangentPoincareMap A hA t)).obj (poincareProductLineBundle A hA) ≅
      dualTangentPoincareBundle A hA t := by
  let b := (relativeSpaceSymmetry A.X.hom (dualNumberTest k)).inv
  let c := (relativeSpace A.X.hom).map (dualTangentNumberPoint A hA t)
  let e := relativeSpaceProdIso A.X D
  let L := (RigidifiedLineBundle.forget _).obj (poincareFamily A hA)
  have he : dualTangentPoincareMap A hA t ≫ e.inv = b ≫ c := by
    change (b ≫ c ≫ e.hom) ≫ e.inv = b ≫ c
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact LineBundle.pullbackCompEqIso _ e.inv he L ≪≫ ((LineBundle.pullbackComp b c).app L).symm

variable (preservation : Langlands.Scheme.Modules.pullbackTensorComparisonIsIsoStatement.{u})

/-- The tangent pullback has a trivialization along the zero section since
its deformation class belongs to the kernel of restriction. -/
def dualTangentPoincareReductionIso (t : tangentSpaceAtPoint D (dualOrigin A hA)) :
    (Scheme.Modules.pullback (closedPoint A.X.hom)).obj
      ((LineBundle.pullback (dualTangentPoincareMap A hA t)).obj (poincareProductLineBundle A hA)).obj ≅
    structureModule A.X.left := by
  have h := (dualTangentDeformationEquiv A hA preservation t).property
  change LineBundle.pullbackHom preservation (closedPoint A.X.hom)
    (dualTangentDeformationEquiv A hA preservation t).val = 1 at h
  rw [← isoClass_dualTangentPoincareBundle, LineBundle.pullbackHom_isoClass,
    ← LineBundle.isoClass_trivial] at h
  exact (LineBundle.forget A.X.left).mapIso
    ((LineBundle.pullback (closedPoint A.X.hom)).mapIso (dualTangentPoincarePullbackIso A hA t) ≪≫
      (LineBundle.isoClass_eq_iff.mp h).some)

variable (U : Scheme.AffineOpenCover.{u} A.X.left) [Finite U.I₀]
  (V : Scheme.AffineOpenCover.{u} (A.X ⨯ dualScheme A hA).left)
  (e : CoverTrivialization V (poincareProductLineBundle A hA))
  (t : tangentSpaceAtPoint (dualScheme A hA) (dualOrigin A hA)) (α : U.I₀ → V.I₀)
  (hα : ∀ i, projection A.X.hom ⁻¹ᵁ coverOpens U i ≤
    dualTangentPoincareMap A hA t ⁻¹ᵁ coverOpens V (α i))

/-- Evaluating the overlap component of the actual Poincaré first Chern cocycle
along a dual-number point gives the class of the corresponding tangent vector
in the first function cohomology of `A`. -/
theorem tangentOverlapClass_poincare :
    (structureBoundaries A.X.hom U).mkQ (tangentOverlapCocycle (dualTangentPoincareMap A hA t)
      (dualTangentPoincareMap_over A hA t) U V α hα
      ⟨firstChernCocycle (P).hom V (poincareProductLineBundle A hA) e,
        firstChernCocycle_mem_cocyclesTwo (P).hom V (poincareProductLineBundle A hA) e⟩ rfl) =
      dualTangentStructureH1Equiv A hA preservation U t := by
  let a := dualTangentPoincareMap A hA t
  let e₀ := dualTangentPoincareReductionIso A hA preservation t
  let s := tangentNormalizedFrames a U V α hα e e₀
  let z := tangentFrameCocycle a U V α hα e e₀
  have he := tangentOverlapCocycle_firstChern a (dualTangentPoincareMap_over A hA t) U V α hα e e₀
  have hnorm := normalizedFrameIso A.X.hom (coverOpens U) _ (e₀) (fun i => (s i).frame)
    (fun i => (s i).isFrameOn) (reducedCoefficient_tangentNormalizedFrames a U V α hα e e₀)
    U.openCover.iSup_opensRange
  have hiso := hnorm.symm ≪≫ (LineBundle.forget _).mapIso (dualTangentPoincarePullbackIso A hA t)
  exact (congrArg (structureBoundaries A.X.hom U).mkQ he).trans
    (dualTangentStructureH1Equiv_of_cocycle A hA preservation U t z hiso).symm

end Langlands.AbelianScheme
