import Langlands.Endoscopy.Weighted.FacetChartDirection
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.ArthurWeight
import Langlands.Geometry.Building.SplitTorusValuation

/-! # The height of a cocharacter of the chart at a uniformizer -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Chart

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj ValuativeRel

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))

variable {C : Chart R P} {w : D.X →ₗ[ℤ] ℤ}

/-- The exponent on a rational character is detected after passage to the chart torus. -/
theorem InApartment.eval_map {ψ : (GmF).toGrp ⟶ C.G} (hψ : C.InApartment ψ w) (χ : rationalCharacters C.G) (b : Fˣ) :
    rationalCharacterEval χ (rationalPoints.map ψ
      ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm b)) =
      b ^ w (LeviHeight.restrict C.p C.L χ) := by
  let φ := rationalCharacters.equivCharacterLattice (GmF) (characterRestrict ψ χ)
  have hφ : CommGroupScheme.groupHom φ = ψ ≫ χ.toMul := rfl
  have hexp : gmEndEquiv F φ = w (LeviHeight.restrict C.p C.L χ) := by
    let c : Kˣ := Units.map (algebraMap F K).toMonoidHom (ClassFieldTheory.Local.localUniformizer F)
    let u : Lie.AffinePoints (GmF).toGrp K :=
      (Gm.affinePointsEquiv ((algSpec (CommRingCat.of F)).obj
        (Opposite.op (CommAlgCat.of F K))).hom).symm c
    have hpow (n : ℤ) :
        Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n) u = c ^ n := by
      rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom]
      exact congrArg (· ^ n) (MulEquiv.apply_symm_apply _ c)
    obtain ⟨z, hu, hval⟩ := hψ u
    apply injective_zpow_iff_not_isOfFinOrder.mpr (not_isOfFinOrder_uniformizer (F := F))
    change c ^ gmEndEquiv F φ = c ^ w (LeviHeight.restrict C.p C.L χ)
    rw [← hpow, ← hpow, Gm.powerHom_gmEndEquiv, ← hval, C.character_point, ← hu]
    have hid : (CommGroupScheme.groupHom (𝟙 (GmF))).hom.hom = 𝟙 _ := rfl
    unfold Lie.characterValue
    rw [hφ, Grp.comp_hom_hom, hid, Category.comp_id, Category.assoc]
  rw [← rationalCharacterEval_characterRestrict, rationalCharacterEval_apply]
  change Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))
    ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm b ≫
      (CommGroupScheme.groupHom φ).hom.hom) = _
  conv_lhs => rw [← (gmEndEquiv F).symm_apply_apply φ]
  rw [gmEndEquiv_symm_comp, map_zpow, MulEquiv.apply_symm_apply, hexp]

/-- Height is the negative of the apartment pairing at a positive uniformizer. -/
theorem InApartment.valuationHeight_uniformizer {ψ : (GmF).toGrp ⟶ C.G} (hψ : C.InApartment ψ w)
    (χ : rationalCharacters C.G) :
    valuationHeight C.G (rationalPoints.map ψ
      ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))).symm
        (SplitTorusValuation.uniformizerUnit F))) χ =
      -(w (LeviHeight.restrict C.p C.L χ) : ℝ) := by
  simp only [valuationHeight, AddMonoidHom.neg_apply, AddMonoidHom.comp_apply,
    Plancherel.rationalCharacterValuation_apply, hψ.eval_map χ, map_zpow, toAdd_zpow,
    SplitTorusValuation.fieldOrderUnits_uniformizerUnit, smul_eq_mul, mul_one]
  rfl

end Langlands.Endoscopy.Weighted.Facet.Chart
