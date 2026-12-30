import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.FacetOriginModel
import Langlands.Endoscopy.Weighted.FacetRadicalProof
import Langlands.Endoscopy.Weighted.FacetMotion
import Langlands.Endoscopy.Weighted.LatticeStabilizerIntegral
import Langlands.GroupScheme.Rational.CoordinateCotangentWeights

/-! # The translation attached to a rational value of an apartment cocharacter -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F]
local notation "K" => SeparableClosure F
local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "gmUnit" => Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))

namespace ApartmentTranslation

/-- Passing to geometric points commutes with applying a rational group morphism. -/
theorem geometric_map {G H : GroupScheme (Spec (CommRingCat.of F))}
    (φ : G ⟶ H) (g : rationalPoints G) :
    geometricPoint H (rationalPoints.map φ g) = geometricPoint G g ≫ φ.hom.hom := by
  simp only [geometricPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    AffineWeil.sectionsCoeffEquiv_target]
  exact DFunLike.congr_fun (GroupScheme.affinePointsTarget_naturality _ φ
    (CommAlgCat.ofHom (Algebra.ofId F K))) (AffineWeil.sectionsCoeffEquiv F G g)

private theorem geometric_unit (s : rationalPoints (GmF).toGrp) :
    Lie.characterValue (𝟙 (GmF)) (geometricPoint (GmF).toGrp s) =
      Units.map (algebraMap F K).toMonoidHom (gmUnit s) := by
  have he : Lie.characterValue (𝟙 (GmF)) (AffineWeil.sectionsCoeffEquiv F (GmF).toGrp s) =
      gmUnit (s ≫ 𝟙 _) :=
    Units.ext (RationalLie.characterValue_sectionsCoeffEquiv (𝟙 (GmF)) s)
  rw [Category.comp_id] at he
  simp only [geometricPoint, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    CoordinateWeights.characterValue_affineMap, he]
  rfl

/-- Power characters on a geometric point from the base field are ordinary unit powers. -/
theorem geometric_power (s : rationalPoints (GmF).toGrp) (n : ℤ) :
    Lie.characterValue (Gm.powerHom (Spec (CommRingCat.of F)) n)
        (geometricPoint (GmF).toGrp s) =
      Units.map (algebraMap F K).toMonoidHom (gmUnit s ^ n) := by
  rw [SplitExistence.ChevalleyData.ChevGroup.characterValue_powerHom, map_zpow,
    ← geometric_unit]
  unfold Lie.characterValue
  have hi : (CommGroupScheme.groupHom (𝟙 (GmF))).hom.hom = 𝟙 _ := rfl
  rw [hi, Category.comp_id]
  rfl

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {w : D.X →ₗ[ℤ] ℤ}

attribute [local instance] affineBaseChange

private theorem order_power (s : rationalPoints (GmF).toGrp) (n : ℤ) :
    LocalField.algebraicExtensionAddValuation F K (algebraMap F K (gmUnit s ^ n : Fˣ).val) =
      (((n : ℝ) * (Plancherel.fieldOrderUnits F (gmUnit s)).toAdd : ℝ) : WithTop ℝ) := by
  rw [LocalField.algebraicExtensionAddValuation_base_unit, map_zpow, toAdd_zpow,
    zsmul_eq_mul, Int.cast_mul, Int.cast_id]

/-- Evaluation at a unit of order `r` translates the apartment by `-r w`.
Both the rational character identity and all geometric bounds hold at every point. -/
theorem carries {ν : (GmF).toGrp ⟶ C.G}
    (hν : C.InApartment ν w) (s : rationalPoints (GmF).toGrp)
    {l : ToralPoint D ℚ}
    (hl : ∀ χ, l χ = -((w χ : ℚ) * (Plancherel.fieldOrderUnits F (gmUnit s)).toAdd))
    (v : ToralPoint D ℚ) :
    C.Carries v (v + l) (rationalPoints.map ν s) := by
  obtain ⟨h, hp, hχ⟩ := hν (geometricPoint (GmF).toGrp s)
  have he (χ : D.X) : Lie.characterValue (C.L.weight χ) h =
      Units.map (algebraMap F K).toMonoidHom (gmUnit s ^ w χ) :=
    (hχ χ).trans (geometric_power s _)
  have hv (χ : D.X) :
      LocalField.algebraicExtensionAddValuation F K (Lie.characterValue (C.L.weight χ) h : K) =
        ((-(l χ : ℝ) : ℝ) : WithTop ℝ) := by
    rw [he, hl, Rat.cast_neg, neg_neg, Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast]
    exact order_power s _
  have hg : geometricPoint C.G (rationalPoints.map ν s) = C.point h :=
    (geometric_map ν s).trans hp
  constructor
  · intro χ
    have heval := hv (LeviHeight.restrict C.p C.L χ)
    rw [C.character_point, ← hg, ← geometric_map χ.toMul, geometric_unit] at heval
    change LocalField.algebraicExtensionAddValuation F K
      (algebraMap F K (rationalCharacterEval χ (rationalPoints.map ν s) : F)) = _ at heval
    rw [LocalField.algebraicExtensionAddValuation_base_unit, WithTop.coe_eq_coe] at heval
    rw [add_sub_cancel_left]
    change -((Plancherel.fieldOrderUnits F
      (rationalCharacterEval χ (rationalPoints.map ν s))).toAdd : ℝ) = _
    rw [heval, neg_neg]
  · intro d X
    obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
    change C.splitBound (v + l) d
      (adjoint C.G K (geometricPoint C.G (rationalPoints.map ν s)) (C.expand (H, z))) ↔ _
    rw [hg, C.adjoint_point_expand]
    simp only [Chart.splitBound, LinearEquiv.symm_apply_apply]
    refine and_congr Iff.rfl (forall_congr' fun a => ?_)
    have hd : rootDepth (v + l) d a = rootDepth v d a + -l (D.datum.root a) := by
      simp only [rootDepth, LinearMap.add_apply]
      ring
    rw [AddValuation.map_mul, hv, add_comm _ (LocalField.algebraicExtensionAddValuation F K (z a)),
      hd, Rat.cast_add, Rat.cast_neg, WithTop.coe_add]
    exact WithTop.add_le_add_iff_right WithTop.coe_ne_top

end ApartmentTranslation
end Langlands.Endoscopy.Weighted.Facet
