import Langlands.Endoscopy.Weighted.FacetMoveTame
import Langlands.Endoscopy.Weighted.FacetMoveCentral

/-! # Correcting the central component of a target shift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.OriginMove

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme LocalGalois.Separable
open scoped CategoryTheory.MonObj GeometricLie RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {t : Transport R k} {v w : ToralPoint D ℚ} {N : ℕ}

local notation "K" => SeparableClosure F
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "ν" => LocalField.algebraicExtensionAddValuation F K

attribute [local instance] originAffineExtension originFiniteExtension

/-- Modify the target on the central subspace so that the shifted geometric
 point has valuation zero under all geometric characters. -/
theorem adjust (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w)
    {x : GeometricLie.Points K C.G} (hx : ∀ σ ∈ B.tameField.fixingSubgroup, σ • x = x) :
    ∃ w₀ : ToralPoint D ℚ, TamePoint (ringChar k) w₀ ∧
      (∀ a : R, w₀ (D.datum.root a) = w (D.datum.root a)) ∧
      ∀ {h j}, C.PowerShift v h → C.PowerShift w₀ j → ∀ χ : rationalCharacters (extG C.G),
        ν (rationalCharacterEval χ (sectionsEquiv C.G (C.point j * x * (C.point h)⁻¹)) : K) = 0 := by
  let := Ngo.finite_weylGroup D.datum
  have hn : ¬ ringChar k ∣ Nat.card D.datum.weylGroup :=
    not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
      ((RootPairing.Equiv.weightHom D.datum).comp D.datum.weylGroup.subtype)
      ((RootPairing.Equiv.weightHom_injective D.datum).comp Subtype.val_injective)
  have hn' : ¬ ringChar k ∣ Nat.card C.p.toSplitPinning.rootDatum.weylGroup :=
    fun e => hn (dvd_trans e C.L.weyl_dvd)
  obtain ⟨f, hf, he⟩ := tame_val ht hx
  let r := C.L.weight.symm.toLinearMap.toAddMonoidHom.comp
    (torusCharacterRestrict C.p.toSplitPinning.inclusion)
  let b := (v - w).toAddMonoidHom.comp r - f
  have hb (χ) : ¬ ringChar k ∣ (b χ).den :=
    primeDen_sub hp.1 (primeDen_sub hp.1 (hv (r χ)) (hw (r χ))) (hf χ)
  obtain ⟨u, hu, hroot, hchar⟩ := central_extension C.p.toSplitPinning hp.1 hn' b hb
  let w₀ := w + u.comp C.L.weight.toLinearMap
  refine ⟨w₀, fun y => primeDen_add hp.1 (hw y) (hu (C.L.weight y)), ?_, ?_⟩
  · intro a
    obtain ⟨i, rfl⟩ := C.L.index.surjective a
    change w _ + u (C.L.weight _) = _
    rw [C.L.root, hroot, add_zero]
  · intro h j hh hj χ
    have hc : w₀ (r χ) = v (r χ) - f χ := by
      change w (r χ) + u (C.L.weight (C.L.weight.symm
        (torusCharacterRestrict C.p.toSplitPinning.inclusion χ))) = _
      rw [LinearEquiv.apply_symm_apply, hchar]
      change w (r χ) + (v (r χ) - w (r χ) - f χ) = _
      abel
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      AddValuation.map_mul, AddValuation.map_inv, val_power χ hj, val_power χ hh, he]
    change ((w₀ (r χ) : ℝ) : WithTop ℝ) + ↑(f χ : ℝ) + -↑(v (r χ) : ℝ) = 0
    rw [hc, Rat.cast_sub, ← WithTop.coe_add, sub_add_cancel]
    change ((v (r χ) : ℝ) : WithTop ℝ) + ↑(-(v (r χ) : ℝ)) = 0
    rw [← WithTop.coe_add, add_neg_cancel, WithTop.coe_zero]

/-- A witness for the first move gives a single section and a tame target
 representing the original position on roots and rational characters. -/
theorem exists_section (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N)
    (ht : C.Realizes t) (hv : TamePoint (ringChar k) v) (hw : TamePoint (ringChar k) w)
    {g : GeometricLie.Points K C.G} (hg : ∀ σ ∈ B.tameField.fixingSubgroup, σ • g = g)
    {n : rationalPoints C.G} (hn : C.CarriesTo g v w n)
    {S : SplitChart R k} (M : C.OriginModel S) {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.PowerShift v h) :
    ∃ (w₀ : ToralPoint D ℚ) (j : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
      (s : M.model.integralSections), TamePoint (ringChar k) w₀ ∧ C.PowerShift w₀ j ∧
      (∀ a : R, w₀ (D.datum.root a) = w (D.datum.root a)) ∧
      (∀ χ, w₀ (LeviHeight.restrict C.p C.L χ) = w (LeviHeight.restrict C.p C.L χ)) ∧
      M.model.integralPointMap s = sectionsEquiv C.G
        (C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹) := by
  have hx : ∀ σ ∈ B.tameField.fixingSubgroup,
      σ • (g⁻¹ * geometricPoint C.G n) = g⁻¹ * geometricPoint C.G n := by
    intro σ hσ
    rw [smul_mul', smul_inv', hg σ hσ]
    exact congrArg (g⁻¹ * ·) (PositionDescent.smul_rational C.G n σ)
  obtain ⟨w₀, hw₀, ha, hc⟩ := adjust hp hr ht hv hw hx
  obtain ⟨j, hj⟩ := C.exists_powerShift hw₀
  have hi : sectionsEquiv C.G (C.point j * g⁻¹ * geometricPoint C.G n * (C.point h)⁻¹) ∈
      M.model.integralPoints := by
    apply (M.mem_integralPoints _).mpr
    constructor
    · intro χ
      apply (mem_sepClosureIntegers_iff_addValuation _).mpr
      rw [mul_assoc (C.point j), hc hh hj]
    · rw [MulEquiv.symm_apply_apply]
      exact (bounds_iff hh.shift (hj.shift_of_root_eq ha) g n).mp hn.bounds
  obtain ⟨s, hs⟩ := hi
  refine ⟨w₀, j, s, hw₀, hj, ha, ?_, hs⟩
  have hn₀ : C.CarriesTo g v w₀ n := carriesTo (M := M) hh hj (fun _ => rfl) (fun _ => rfl) hs
  intro χ
  have he := (hn₀.height χ).symm.trans (hn.height χ)
  have he' : (w₀ - v) (LeviHeight.restrict C.p C.L χ) = (w - v) (LeviHeight.restrict C.p C.L χ) := by
    exact_mod_cast (WithTop.coe_injective he)
  exact sub_left_inj.mp he'

end Langlands.Endoscopy.Weighted.Facet.OriginMove
