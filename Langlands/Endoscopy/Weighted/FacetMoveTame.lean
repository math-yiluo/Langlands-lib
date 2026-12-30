import Langlands.Endoscopy.Weighted.FacetMoveWeyl
import Langlands.Endoscopy.Weighted.FacetOriginMoveHeight
import Langlands.Endoscopy.Weighted.FacetOriginMatrices
import Langlands.Endoscopy.Weighted.FacetPositionDescentReduction
import Langlands.GroupScheme.Rational.PointTopology

/-! # Geometric character heights on a tame chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.OriginMove

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme GaloisPointComparison LocalGalois.Separable
open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

attribute [local instance] originAffineExtension originFiniteExtension

private theorem eval_coeff {L : Type u} [Field L] (G : GroupScheme (Spec (CommRingCat.of L)))
    (χ : rationalCharacters G) (z : Lie.AffinePoints G L) :
    rationalCharacterEval χ ((AffineWeil.sectionsCoeffEquiv L G).symm z) =
      Gm.affineUnitsEquiv (CommRingCat.of L) (CommAlgCat.of L L) (z ≫ χ.toMul.hom.hom) := by
  rw [rationalCharacterEval_eq_affineUnitsEquiv]
  have he : rationalPointEquiv L G.X ((AffineWeil.sectionsCoeffEquiv L G).symm z) = z := by
    apply Over.OverMorphism.ext
    rw [rationalPointEquiv_left, AffineWeil.sectionsCoeffEquiv_symm_left]
  rw [he]
  rfl

theorem eval_chart (C : Chart R P) (χ : rationalCharacters (extG C.G))
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    rationalCharacterEval χ (sectionsEquiv C.G (C.point h)) =
      Lie.characterValue (torusCharacterRestrict C.p.toSplitPinning.inclusion χ) h := by
  rw [Chart.point, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
    mul_comm (rationalCharacterEval χ (sectionsEquiv C.G C.g)), mul_assoc, mul_inv_cancel, mul_one]
  rw [sectionsEquiv, MulEquiv.trans_apply, MulEquiv.symm_apply_apply, eval_coeff, Category.assoc]
  rfl

theorem val_power (χ : rationalCharacters (extG C.G))
    {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K} (hh : C.PowerShift v h) :
    ν (rationalCharacterEval χ (sectionsEquiv C.G (C.point h)) : K) =
      ((v (C.L.weight.symm (torusCharacterRestrict C.p.toSplitPinning.inclusion χ)) : ℝ) :
        WithTop ℝ) := by
  obtain ⟨he, hh'⟩ := hh (C.L.weight.symm (torusCharacterRestrict C.p.toSplitPinning.inclusion χ))
  rw [LinearEquiv.apply_symm_apply] at hh'
  rw [eval_chart, hh', B.addValuation_power]

private theorem eval_galois (C : Chart R P) (χ : rationalCharacters (extG C.G))
    (σ : Gal(K/F)) (x : GeometricLie.Points K C.G) :
    (rationalCharacterEval χ (sectionsEquiv C.G (σ • x)) : K) =
      σ (rationalCharacterEval (rationalCharacters.galoisRepresentation F K C.G σ⁻¹ χ)
        (sectionsEquiv C.G x) : K) := by
  have he : sectionsEquiv C.G (σ • x) = rationalConjugate F K C.G σ (sectionsEquiv C.G x) := by
    apply (baseChangeCoeffEquiv F K C.G).injective
    rw [coeff_sections, baseChangeCoeffEquiv_rationalConjugate, coeff_sections]
    rfl
  rw [he, rationalCharacterEval_rationalConjugate]
  rfl

/-- The action on the torus detects the action on all geometric characters. -/
private theorem wild_char (ht : C.Realizes t) (χ : rationalCharacters (extG C.G))
    (σ : Gal(K/F)) (hσ : σ ∈ B.tameField.fixingSubgroup) :
    rationalCharacters.galoisRepresentation F K C.G σ⁻¹ χ = χ := by
  obtain ⟨τ, hτ⟩ := WeightImage.exists_realizedBy B σ
  have h1 : τ.RealizedBy B 1 := by
    obtain ⟨ρ, hρ, e⟩ := hτ
    exact ⟨ρ, hρ, fun x => ((IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ
      x.val x.property).symm.trans (e x)⟩
  have hw : t.weight τ = 1 := by
    have he := WeightImage.weight_mul ht h1 h1 (τ₃ := τ) (by rwa [one_mul])
    exact (mul_left_cancel (he.symm.trans (mul_one _).symm))
  apply torus_injective C.p.toSplitPinning
  apply Chart.character_ext C.p.isSplitTorus
  intro h
  apply Units.ext
  apply σ.injective
  rw [← eval_chart, ← eval_galois]
  obtain ⟨z, hz, he⟩ := ht.torus τ σ hτ h
  rw [hz, eval_chart]
  have e := he (C.L.weight.symm (torusCharacterRestrict C.p.toSplitPinning.inclusion χ))
  have hw' (x : D.X) : t.weight τ x = x := by rw [hw]; rfl
  rw [hw', LinearEquiv.apply_symm_apply] at e
  exact e.symm

/-- Valuations of geometric characters at a point over the tame field. -/
theorem tame_val (ht : C.Realizes t) {x : GeometricLie.Points K C.G}
    (hx : ∀ σ ∈ B.tameField.fixingSubgroup, σ • x = x) :
    ∃ f : rationalCharacters (extG C.G) →+ ℚ, (∀ χ, ¬ ringChar k ∣ (f χ).den) ∧
      ∀ χ, ν (rationalCharacterEval χ (sectionsEquiv C.G x) : K) = ((f χ : ℝ) : WithTop ℝ) := by
  have hmem (χ : rationalCharacters (extG C.G)) :
      (rationalCharacterEval χ (sectionsEquiv C.G x) : K) ∈ B.tameField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField]
    apply (IntermediateField.mem_fixedField_iff _ _).mpr
    intro σ hσ
    have he := eval_galois C χ σ x
    rw [hx σ hσ, wild_char ht χ σ hσ] at he
    exact he.symm
  choose f hf he using fun χ => PositionDescent.val_tame (hmem χ) (Units.ne_zero _)
  have hadd (χ ψ) : f (χ + ψ) = f χ + f ψ := by
    have e := he (χ + ψ)
    rw [rationalCharacterEval_add, Units.val_mul, AddValuation.map_mul, he, he,
      ← WithTop.coe_add] at e
    exact_mod_cast (WithTop.coe_injective e.symm)
  exact ⟨AddMonoidHom.mk' f hadd, hf, he⟩

end Langlands.Endoscopy.Weighted.Facet.OriginMove
