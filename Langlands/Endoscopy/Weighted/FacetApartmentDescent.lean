import Langlands.Endoscopy.Weighted.FacetCocharacterDescent
import Langlands.Endoscopy.Weighted.FacetSplitTorusFactor
import Langlands.Endoscopy.Weighted.FacetWeightImageProof
import Langlands.Endoscopy.Weighted.FacetRadical
import Langlands.GroupScheme.Rational.GenericTorusCocharacter
import Langlands.GroupScheme.SplitExistence.LieWeights
import Langlands.GroupScheme.Torus.SplitCharacterPoint
import Langlands.LocalField.ValuativeInfinite

/-! # Integral invariant forms as rational apartment cocharacters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P) (w : D.X →ₗ[ℤ] ℤ)

local notation "K" => SeparableClosure F
local notation "GmF" => Gm (Spec (CommRingCat.of F))

/-- The cocharacter of the geometric torus dual to the labeled integral form. -/
def geometricDirection : cocharacterLattice C.p.toSplitPinning.torus :=
  (C.p.isSplitTorus.isPerfPair_latticePairing.bijective_right.surjective
    (w.comp C.L.weight.symm.toLinearMap)).choose

theorem pairing_geometricDirection (χ : D.X) :
    latticePairing _ (C.L.weight χ) (C.geometricDirection w) = w χ := by
  have h := (C.p.isSplitTorus.isPerfPair_latticePairing.bijective_right.surjective
    (w.comp C.L.weight.symm.toLinearMap)).choose_spec
  exact (LinearMap.congr_fun h (C.L.weight χ)).trans
    (congrArg w (C.L.weight.symm_apply_apply χ))

/-- Evaluation of the cocharacter in the split torus before its chart embedding. -/
def directionPoint (u : Kˣ) : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K :=
  (Gm.algebraPointsEquiv (R := CommRingCat.of K) K).symm u ≫
    (CommGroupScheme.groupHom (C.geometricDirection w)).hom.hom

theorem characterValue_directionPoint (u : Kˣ) (χ : D.X) :
    Lie.characterValue (C.L.weight χ) (C.directionPoint w u) = u ^ w χ := by
  rw [directionPoint, CoordinateWeights.characterValue_cocharacter, pairing_geometricDirection]
  exact congrArg (· ^ w χ)
    ((Gm.algebraPointsEquiv (R := CommRingCat.of K) K).apply_symm_apply u)

theorem value_direction (u : Kˣ) :
    CocharacterDescent.value
      (CommGroupScheme.groupHom (C.geometricDirection w) ≫ C.torusIncl) u =
      C.point (C.directionPoint w u) := by
  rw [CocharacterDescent.value, point_eq, directionPoint, Grp.comp_hom_hom, Category.assoc]

variable {C w} {t : Transport R k}

theorem Realizes.direction_equivariant (ht : C.Realizes t)
    (hw : ∀ τ χ, w (t.weight τ χ) = w χ) (σ : Gal(K/F)) (u : Kˣ) :
    C.G.affinePointAut σ (C.point (C.directionPoint w (Units.map σ.symm.toMonoidHom u))) =
      C.point (C.directionPoint w u) := by
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  obtain ⟨b, hb, he⟩ := ht.torus τ σ hτ (C.directionPoint w (Units.map σ.symm.toMonoidHom u))
  suffices b = C.directionPoint w u by rw [this] at hb; exact hb
  apply SplitCharacterPoint.ext_of_isSplitTorus (T := C.p.toSplitPinning.torus) C.p.isSplitTorus
  intro ψ
  obtain ⟨ξ, rfl⟩ := C.L.weight.surjective ψ
  obtain ⟨χ, rfl⟩ := (t.weight τ).surjective ξ
  change Lie.characterValue (C.L.weight (t.weight τ χ)) b =
    Lie.characterValue (C.L.weight (t.weight τ χ)) (C.directionPoint w u)
  apply Units.ext
  rw [← he, characterValue_directionPoint, characterValue_directionPoint, hw,
    Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, map_zpow₀]
  exact congrArg (· ^ w χ) (σ.apply_symm_apply (u : K))

/-- An integral form fixed by the character action gives a rational
cocharacter in the chart with precisely those character pairings. -/
theorem Realizes.exists_inApartment (ht : C.Realizes t) (w : D.X →ₗ[ℤ] ℤ)
    (hw : ∀ τ χ, w (t.weight τ χ) = w χ) :
    ∃ ψ : (GmF).toGrp ⟶ C.G, C.InApartment ψ w := by
  have : Infinite F := LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  obtain ⟨ψ, hψ⟩ := CocharacterDescent.exists_of_equivariant
    (CommGroupScheme.groupHom (C.geometricDirection w) ≫ C.torusIncl) (fun σ u => by
      rw [value_direction, value_direction]
      exact ht.direction_equivariant hw σ u)
  refine ⟨ψ, fun a => ?_⟩
  let e := Gm.algebraPointsEquiv (R := CommRingCat.of F) K
  refine ⟨C.directionPoint w (e a), ?_, fun χ => ?_⟩
  · have he := hψ (e a)
    rw [value_direction] at he
    exact (congrArg (· ≫ ψ.hom.hom) (e.symm_apply_apply a).symm).trans he
  · rw [characterValue_directionPoint,
      SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
    rfl

end Langlands.Endoscopy.Weighted.Facet.Chart
