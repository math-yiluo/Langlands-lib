import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.Endoscopy.Weighted.FacetShiftProof

/-! # Torus shifts specified by valuations at arbitrary rational positions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.EquivariantCharacterValueDescent
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

namespace OriginCoords

/-- In positive characteristic, a separable equation suffices to divide a
negative value even by a multiple of the characteristic. -/
private theorem exists_pow_value (a : K) (ha : ν a < 0) {n : ℕ} (hn : 0 < n) :
    ∃ x : K, ν (x ^ n) = ν a := by
  by_cases h : (n : K) = 0
  · have hn' : 2 ≤ n := by
      have : n ≠ 1 := fun e => by simp [e] at h
      omega
    obtain ⟨x, hx⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
      (1 : K) 1 (-a) h hn' one_ne_zero
    rw [one_mul, one_mul, ← sub_eq_add_neg, sub_eq_zero] at hx
    have hneg : ν x < 0 := by
      by_contra! hge
      have he := (ν).map_add (x ^ n) x
      rw [hx, AddValuation.map_pow] at he
      exact ha.not_ge ((le_min (nsmul_nonneg hge n) hge).trans he)
    obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (hneg.trans_le le_top))
    have hlt : ν (x ^ n) < ν x := by
      rw [AddValuation.map_pow, ← ht, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul]
      rw [← ht, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
      have hnR : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
      nlinarith
    exact ⟨x, ((ν).map_add_eq_of_lt_left hlt).symm.trans (congrArg (ν) hx)⟩
  · let : NeZero (n : K) := ⟨h⟩
    obtain ⟨x, hx⟩ := IsSepClosed.exists_pow_nat_eq a n
    exact ⟨x, congrArg (ν) hx⟩

/-- Every rational number occurs as a normalized valuation in the separable
closure, without a restriction on its denominator. -/
theorem exists_value (B : TameFrame A) (d : ℚ) :
    ∃ x : Kˣ, ν (x : K) = ((d : ℝ) : WithTop ℝ) := by
  have ht : ¬ ringChar k ∣ (-1 : ℚ).den := by
    simpa using (CharP.char_ne_one (R := k) (p := ringChar k))
  have ha : ν (B.power (-1) ht) = ((-1 : ℝ) : WithTop ℝ) := by
    rw [B.addValuation_power]
    norm_num
  obtain ⟨x, hx⟩ := exists_pow_value (B.power (-1) ht)
    (by rw [ha, ← WithTop.coe_zero, WithTop.coe_lt_coe]; norm_num) d.den_pos
  rw [ha] at hx
  have hfin : ν x ≠ ⊤ := by
    apply ((ν).ne_top_iff).mpr
    rintro rfl
    rw [zero_pow d.den_pos.ne', AddValuation.map_zero] at hx
    exact WithTop.top_ne_coe hx
  obtain ⟨t, ht'⟩ := WithTop.ne_top_iff_exists.mp hfin
  rw [AddValuation.map_pow, ← ht', ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at hx
  refine ⟨Units.mk0 (x ^ (-d.num)) (zpow_ne_zero _ ((ν).ne_top_iff.mp hfin)), ?_⟩
  rw [Units.val_mk0, addValuation_zpow ht'.symm, WithTop.coe_eq_coe, Rat.cast_def]
  have hden : (d.den : ℝ) ≠ 0 := by exact_mod_cast d.den_pos.ne'
  rw [Int.cast_neg, eq_div_iff hden]
  calc
    _ = -(d.num : ℝ) * (d.den * t) := by ring
    _ = _ := by rw [hx]; ring

end OriginCoords

namespace Chart

/-- A torus point with prescribed valuations on the roots. -/
def ValuationShift (C : Chart R P) (v : ToralPoint D ℚ)
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : Prop :=
  ∀ a : R, ν (Lie.characterValue (C.L.weight (D.datum.root a)) h : K) =
    ((v (D.datum.root a) : ℝ) : WithTop ℝ)

/-- Assign values on a basis of the character lattice and realize the
resulting homomorphism by a point of the split torus. -/
theorem exists_valuationShift (C : Chart R P) (v : ToralPoint D ℚ) :
    ∃ h, C.ValuationShift v h := by
  classical
  let b := Module.finBasis ℤ D.X
  choose c hc using fun j => OriginCoords.exists_value B (v (b j))
  let f : D.X →ₗ[ℤ] Additive Kˣ := b.constr ℤ (fun j => Additive.ofMul (c j))
  have hf (χ : D.X) : ν ((f χ).toMul : K) = ((v χ : ℝ) : WithTop ℝ) := by
    have hmem : χ ∈ Submodule.span ℤ (Set.range b) := by rw [b.span_eq]; exact Submodule.mem_top
    induction hmem using Submodule.span_induction with
    | mem χ hχ =>
      obtain ⟨j, rfl⟩ := hχ
      rw [show f (b j) = Additive.ofMul (c j) from b.constr_basis ℤ _ j]
      exact hc j
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, toMul_add, Units.val_mul, AddValuation.map_mul, hx, hy,
        map_add, Rat.cast_add, WithTop.coe_add]
    | smul n x _ hx =>
      rw [map_zsmul, toMul_zsmul, Units.val_zpow_eq_zpow_val, addValuation_zpow hx,
        map_zsmul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast]
  obtain ⟨h, hh⟩ := exists_characterValue_eq C.p.isSplitTorus
    (f.toAddMonoidHom.comp C.L.weight.symm.toLinearMap.toAddMonoidHom)
  refine ⟨h, fun a => ?_⟩
  rw [hh]
  change ν ((f (C.L.weight.symm (C.L.weight (D.datum.root a)))).toMul : K) = _
  rw [C.L.weight.symm_apply_apply, hf]

namespace ValuationShift

attribute [local instance] affineBaseChange

/-- Only valuations are needed to transport the bounds. -/
theorem splitBound_iff {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.ValuationShift v h) (d : ℚ)
    (X : Additive (lieKernel C.G K)) :
    C.splitBound 0 d (adjoint C.G K (C.point h) X) ↔ C.splitBound v d X := by
  obtain ⟨⟨H, z⟩, rfl⟩ := C.expand.surjective X
  simp only [C.adjoint_point_expand, Chart.splitBound, LinearEquiv.symm_apply_apply]
  refine and_congr Iff.rfl (forall_congr' fun a => ?_)
  have hd : rootDepth (0 : ToralPoint D ℚ) d a = rootDepth v d a + v (D.datum.root a) := by
    simp [rootDepth]
  rw [AddValuation.map_mul, hh a, add_comm _ (ν (z a)), hd, Rat.cast_add, WithTop.coe_add]
  exact WithTop.add_le_add_iff_right WithTop.coe_ne_top

/-- The whole fixer embeds by conjugation into the integral points of the
origin model. -/
theorem fixer_le_integral {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.ValuationShift v h) {S : SplitChart R k} (M : C.OriginModel S) :
    C.fixer v ≤ M.integral h := by
  intro g hg
  change sectionsEquiv C.G (C.point h * geometricPoint C.G g * (C.point h)⁻¹) ∈
    M.model.integralPoints
  rw [M.mem_integralPoints, MulEquiv.symm_apply_apply]
  constructor
  · intro χ
    simp only [map_mul, map_inv, sectionsEquiv_geometricPoint]
    rw [mul_comm _ (rationalCharacterEval χ (rationalExtend F K C.G g)), mul_inv_cancel_right]
    exact Chart.fixer_character_integral hg χ
  · intro X
    have hf : ∀ Y, C.splitBound v 0 (adjoint C.G K (geometricPoint C.G g) Y) ↔
        C.splitBound v 0 Y := ((C.fixes_iff v g).mp hg).2 0
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply,
      hh.splitBound_iff, hf, ← hh.splitBound_iff 0 (adjoint C.G K (C.point h)⁻¹ X),
      ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

end ValuationShift
end Chart
end Langlands.Endoscopy.Weighted.Facet
