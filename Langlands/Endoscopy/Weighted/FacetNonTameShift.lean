import Langlands.Endoscopy.Weighted.FacetValuationShift
import Langlands.Endoscopy.Weighted.FacetSpecialTameProof
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Mathlib.FieldTheory.IsSepClosed

/-! # Moving a rational position to the origin over the separable closure -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open Langlands.GroupScheme Langlands.GroupScheme.EquivariantCharacterValueDescent
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}

local notation "K" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F (SeparableClosure F)

/-- Even in equal characteristic the valuation group of the separable closure
contains the reciprocal of every positive integer. -/
theorem exists_reciprocal (A : FieldFrame k F) (m : ℕ) (hm : 0 < m) :
    ∃ y : Kˣ, ν (y : K) = (((m : ℝ)⁻¹ : ℝ) : WithTop ℝ) := by
  let a : K := (algebraMap F K A.uniformizer)⁻¹
  have ha : ν a = ((-1 : ℝ) : WithTop ℝ) := by
    dsimp [a]
    rw [AddValuation.map_inv, A.addValuation_uniformizer, WithTop.coe_one]
  have hex : ∃ z : K, ν (z ^ m) = ((-1 : ℝ) : WithTop ℝ) := by
    by_cases h : (m : K) = 0
    · have hm2 : 2 ≤ m := by
        by_contra! hlt
        have : m = 1 := by omega
        simp [this] at h
      obtain ⟨z, hz⟩ := IsSepClosed.exists_root_C_mul_X_pow_add_C_mul_X_add_C
        (1 : K) 1 (-a) h hm2 one_ne_zero
      rw [one_mul, one_mul, ← sub_eq_add_neg, sub_eq_zero] at hz
      have hneg : ν z < 0 := by
        by_contra! hge
        have hp : 0 ≤ ν (z ^ m) := by
          rw [AddValuation.map_pow]
          exact nsmul_nonneg hge _
        have hb := le_trans (le_min hp hge) ((ν).map_add (z ^ m) z)
        rw [hz, ha, ← WithTop.coe_zero, WithTop.coe_le_coe] at hb
        norm_num at hb
      have hlt : ν (z ^ m) < ν z := by
        obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp (ne_top_of_lt hneg)
        rw [← ht, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
        rw [AddValuation.map_pow, ← ht, ← WithTop.coe_nsmul, WithTop.coe_lt_coe, nsmul_eq_mul]
        simpa only [one_mul] using mul_lt_mul_of_neg_right
          (show (1 : ℝ) < m by exact_mod_cast show 1 < m from hm2) hneg
      exact ⟨z, by rw [← AddValuation.map_add_eq_of_lt_left _ hlt, hz, ha]⟩
    · let : NeZero (m : K) := ⟨h⟩
      obtain ⟨z, hz⟩ := IsSepClosed.exists_pow_nat_eq a m
      exact ⟨z, by rw [hz, ha]⟩
  obtain ⟨z, hz⟩ := hex
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne', AddValuation.map_zero] at hz
    exact WithTop.coe_ne_top hz.symm
  obtain ⟨t, ht⟩ := WithTop.ne_top_iff_exists.mp ((ν).ne_top_iff.mpr hz0)
  rw [AddValuation.map_pow, ← ht, ← WithTop.coe_nsmul, WithTop.coe_eq_coe, nsmul_eq_mul] at hz
  refine ⟨(Units.mk0 z hz0)⁻¹, ?_⟩
  change ν z⁻¹ = _
  rw [AddValuation.map_inv, ← ht, ← WithTop.LinearOrderedAddCommGroup.coe_neg, WithTop.coe_eq_coe]
  exact eq_inv_of_mul_eq_one_right (by rw [mul_neg, hz, neg_neg])

/-- A scalar with a prescribed rational value. -/
theorem exists_value (A : FieldFrame k F) (q : ℚ) :
    ∃ z : K, ν z = ((q : ℝ) : WithTop ℝ) := by
  obtain ⟨y, hy⟩ := exists_reciprocal A q.den q.den_pos
  refine ⟨(y : K) ^ q.num, ?_⟩
  rw [addValuation_zpow hy, WithTop.coe_eq_coe, ← div_eq_mul_inv]
  rw [Rat.cast_def]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {B : TameFrame A} {P : TameGrading B}
  {C : Chart R P} {v : ToralPoint D ℚ}

attribute [local instance] affineBaseChange

/-- A single section of the integral model realizes the conjugated full fixer element. -/
theorem section_exists {h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    (hh : C.ValuationShift v h) {S : SplitChart R k} (M : C.OriginModel S)
    {g : rationalPoints C.G} (hg : C.Fixes v g) :
    ∃ s : M.model.integralSections, (sectionsEquiv C.G).symm (M.model.integralPointMap s) =
      C.point h * geometricPoint C.G g * (C.point h)⁻¹ := by
  have hi : sectionsEquiv C.G (C.point h * geometricPoint C.G g * (C.point h)⁻¹) ∈
      M.model.integralPoints := hh.fixer_le_integral M hg
  obtain ⟨s, hs⟩ := hi
  exact ⟨s, by rw [hs, MulEquiv.symm_apply_apply]⟩

end Langlands.Endoscopy.Weighted.Facet.Wild
