import Langlands.Endoscopy.Weighted.FacetOriginMove
import Langlands.Endoscopy.Weighted.FacetShiftProof
import Langlands.Endoscopy.Weighted.FacetCharacter

/-! # Character heights of rational moves between shifted origin models -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme GaloisPointComparison LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {S : SplitChart R k} {M : C.OriginModel S}
  {v w w₀ : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

/-- A torus shift using the chosen powers on the entire weight lattice. -/
def Chart.PowerShift (C : Chart R P) (v : ToralPoint D ℚ)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : Prop :=
  ∀ χ : D.X, ∃ ht : ¬ ringChar k ∣ (v χ).den,
    (Lie.characterValue (C.L.weight χ) h : K) = B.power _ ht

private theorem power_eq_of_eq {s t : ℚ} {hs : ¬ ringChar k ∣ s.den}
    {ht : ¬ ringChar k ∣ t.den} (e : s = t) : B.power s hs = B.power t ht := by
  subst t
  rfl

theorem Chart.exists_powerShift (C : Chart R P) (hv : TamePoint (ringChar k) v) :
    ∃ h, C.PowerShift v h := by
  let f : D.X →+ Additive Kˣ := AddMonoidHom.mk'
    (fun χ => Additive.ofMul (Units.mk0 (B.power (v χ) (hv χ)) (B.power_ne_zero _ _)))
    fun χ ψ => by
      apply Additive.toMul.injective
      apply Units.ext
      exact (power_eq_of_eq (B := B) (hs := hv (χ + ψ)) (map_add v χ ψ)).trans
        (B.power_add (hv χ) (hv ψ))
  obtain ⟨h, hh⟩ := EquivariantCharacterValueDescent.exists_characterValue_eq C.p.isSplitTorus
    (f.comp C.L.weight.symm.toLinearMap.toAddMonoidHom)
  refine ⟨h, fun χ => ⟨hv χ, ?_⟩⟩
  refine (congrArg Units.val (hh (C.L.weight χ))).trans ?_
  change ((f (C.L.weight.symm (C.L.weight χ))).toMul : K) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem Chart.PowerShift.shift {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.PowerShift v h) : C.Shift v h :=
  fun a => hh (D.datum.root a)

theorem Chart.PowerShift.shift_of_root_eq {j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hj : C.PowerShift w₀ j)
    (hw : ∀ a : R, w₀ (D.datum.root a) = w (D.datum.root a)) : C.Shift w j := by
  intro a
  rw [← hw a]
  exact hj _

namespace OriginMove

/-- The generic point of a section in coefficient coordinates. -/
theorem coeff_sections (C : Chart R P) (g : GeometricLie.Points K C.G) :
    baseChangeCoeffEquiv F K C.G (sectionsEquiv C.G g) = g := by
  have e (z : rationalPoints (extG C.G)) :
      (sectionsEquiv C.G).symm z = baseChangeCoeffEquiv F K C.G z := by
    apply Over.OverMorphism.ext
    change (Lie.affineBaseChangeEquiv F K C.G K
      (AffineWeil.sectionsCoeffEquiv K (extG C.G) z)).left =
      (baseChangeCoeffEquiv F K C.G z).left
    rw [Lie.affineBaseChangeEquiv_left, AffineWeil.sectionsCoeffEquiv_left,
      baseChangeCoeffEquiv_left]
  rw [← e, MulEquiv.symm_apply_apply]

theorem eval_base (C : Chart R P) (χ : rationalCharacters C.G) (g : GeometricLie.Points K C.G) :
    rationalCharacterEval (rationalCharacters.baseChange (baseMap F K) χ)
        (sectionsEquiv C.G g) =
      Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F K) (g ≫ χ.toMul.hom.hom) := by
  rw [rationalCharacterEval_baseChange, coeff_sections C]
  rfl

theorem val_shift {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.PowerShift v h) (χ : rationalCharacters C.G) :
    ν (rationalCharacterEval (rationalCharacters.baseChange (baseMap F K) χ)
        (sectionsEquiv C.G (C.point h)) : K) =
      ((v (LeviHeight.restrict C.p C.L χ) : ℝ) : WithTop ℝ) := by
  obtain ⟨ht, he⟩ := hh (LeviHeight.restrict C.p C.L χ)
  rw [C.character_point, Lie.characterValue,
    show (CommGroupScheme.groupHom (𝟙 (Gm (Spec (CommRingCat.of F))))).hom.hom =
      𝟙 _ from rfl, Category.comp_id] at he
  rw [eval_base C, ← B.addValuation_power _ ht, ← he]
  rfl

/-- Both a section and its inverse have integral character values. -/
theorem val_section (s : M.model.integralSections) (χ : rationalCharacters (extG C.G)) :
    ν (rationalCharacterEval χ (M.model.integralPointMap s) : K) = 0 := by
  have hn (x : M.model.integralSections) :
      0 ≤ ν (rationalCharacterEval χ (M.model.integralPointMap x) : K) :=
    (mem_sepClosureIntegers_iff_addValuation _).mp
      (((M.mem_integralPoints (M.model.integralPointMap x)).mp ⟨x, rfl⟩).1 χ)
  have hs := hn s⁻¹
  have e : ν (rationalCharacterEval χ (M.model.integralPointMap s) : K) +
      ν (rationalCharacterEval χ (M.model.integralPointMap s⁻¹) : K) = 0 := by
    rw [← AddValuation.map_mul, ← Units.val_mul, ← map_mul, ← map_mul, mul_inv_cancel,
      map_one, map_one, Units.val_one, AddValuation.map_one]
  exact le_antisymm ((le_add_of_nonneg_right hs).trans e.le) (hn s)

private theorem balance {a : WithTop ℝ} {b c d : ℝ}
    (he : (↑b : WithTop ℝ) + -a + ↑c + -↑d = 0) : a + ↑(-c) = ↑(b - d) := by
  cases a with
  | top => simp at he
  | coe a =>
    change (↑b : WithTop ℝ) + ↑(-a) + ↑c + ↑(-d) = ↑(0 : ℝ) at he
    simp only [← WithTop.coe_add, WithTop.coe_eq_coe] at he ⊢
    linarith

/-- A central correction of the second shift is allowed as long as it does
not change the values on the rational characters. -/
theorem carriesTo {h j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.PowerShift v h) (hj : C.PowerShift w₀ j)
    (hw : ∀ a : R, w₀ (D.datum.root a) = w (D.datum.root a))
    (hc : ∀ χ, w₀ (LeviHeight.restrict C.p C.L χ) = w (LeviHeight.restrict C.p C.L χ))
    {g : GeometricLie.Points K C.G} {n : rationalPoints C.G}
    {s : M.model.integralSections}
    (hs : M.model.integralPointMap s = sectionsEquiv C.G
      (C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹)) : C.CarriesTo g v w n where
  height χ := by
    have he := val_section (M := M) s (rationalCharacters.baseChange (baseMap F K) χ)
    rw [hs] at he
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      AddValuation.map_mul, AddValuation.map_inv] at he
    rw [val_shift hj, val_shift hh, hc, sectionsEquiv_geometricPoint,
      rationalCharacterEval_extend, eval_base C χ g] at he
    change _ + ν (algebraMap F K (rationalCharacterEval χ n : F)) + _ = _ at he
    rw [LocalField.algebraicExtensionAddValuation_base_unit] at he
    rw [LinearMap.sub_apply, Rat.cast_sub]
    exact balance he
  bounds := by
    apply (bounds_iff hh.shift (hj.shift_of_root_eq hw) g n).mpr
    have hb := ((M.mem_integralPoints (M.model.integralPointMap s)).mp ⟨s, rfl⟩).2
    rw [hs] at hb
    rwa [MulEquiv.symm_apply_apply] at hb

end OriginMove
end Langlands.Endoscopy.Weighted.Facet
