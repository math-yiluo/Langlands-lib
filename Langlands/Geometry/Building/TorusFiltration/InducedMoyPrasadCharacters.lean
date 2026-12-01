import Langlands.BruhatTits.IntegralModels.InducedPrincipalUnits
import Langlands.GroupScheme.Torus.ZeroDifferential
import Langlands.LocalField.AddValuationUnitFiltration

/-! # First-order calculations for torus characters -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.BruhatTits.IntegralModels Langlands.LocalField
open Langlands.LocalGalois.Separable
open scoped BigOperators CategoryTheory.MonObj NNReal

namespace Langlands.BruhatTits.IntegralModels.WeilCongruence

variable {C : Type*} [CommRing C] (J L : Ideal C)

/-- On principal units, a monomial differs from its linearization modulo the
ideal that contains the quadratic terms. -/
theorem prod_zpow_sub_one_sub_sum_mem {I : Type*} [Fintype I]
    (h : J * J ≤ L) (w : I → principalUnits J) (n : I → ℤ) :
    ((↑(∏ i, w i ^ n i) : Cˣ) : C) - 1 -
        ∑ i, n i • ((w i).val.val - 1) ∈ L := by
  classical
  let u : principalUnits J := ∏ i, w i ^ n i
  let a (v : principalUnits J) : J :=
    ⟨(v.val : C) - 1, (mem_principalUnits J v.val).mp v.property⟩
  let q := Submodule.comap (Submodule.subtype J) L
  let f := principalUnitDifference J L h
  have he : f u = ∏ i, f (w i) ^ n i := by
    simp only [u, map_prod, map_zpow]
  have ha := congrArg (Multiplicative.toAdd : Multiplicative (J ⧸ q) → J ⧸ q) he
  simp only [toAdd_prod, toAdd_zpow] at ha
  change q.mkQ (a u) = ∑ i, n i • q.mkQ (a (w i)) at ha
  have hs : q.mkQ (∑ i, n i • a (w i)) = ∑ i, n i • q.mkQ (a (w i)) := by
    rw [map_sum]
    simp only [map_zsmul]
  have hq : (Submodule.Quotient.mk (a u) : J ⧸ q) =
      Submodule.Quotient.mk (∑ i, n i • a (w i)) := ha.trans hs.symm
  rw [Submodule.Quotient.eq] at hq
  change ((↑(a u - ∑ i, n i • a (w i)) : C) ∈ L) at hq
  have hsum : ((∑ i, n i • a (w i) : J) : C) = ∑ i, n i • ((w i).val.val - 1) := by
    change (Submodule.subtype J) (∑ i, n i • a (w i)) = _
    rw [map_sum]
    simp only [map_zsmul]
    rfl
  simpa only [Submodule.coe_sub, hsum, a, u] using hq

end Langlands.BruhatTits.IntegralModels.WeilCongruence

namespace Langlands.GroupScheme.splitTorus

variable {C k : Type u} [CommRing C] [Field k]
  {I : Type u} [Fintype I]

local notation "S" => Spec (CommRingCat.of k)

/-- The point value of a split character minus one and the infinitesimal
value of that character differ by the image of the deeper coefficient ideal. -/
theorem characterValue_sub_one_sub_infinitesimal
    (f : C →+* k) (J L : Ideal C) (h : J * J ≤ L)
    (w : I → WeilCongruence.principalUnits J)
    (x : Lie.AffinePoints (splitTorus S I) k)
    (hx : ∀ i, algebraPointsEquiv I k x i = Units.map f.toMonoidHom (w i).val)
    (v : I → k) (hv : ∀ i, v i = f ((w i).val.val - 1))
    (χ : characterLattice (commGroupScheme S I)) :
    ∃ z ∈ L, f z = (Lie.characterValue χ x : k) - 1 -
      (Lie.characterValue χ (infinitesimalPoint (R := CommRingCat.of k) I k v).val).val.snd := by
  classical
  let n := characterLatticeEquiv k I χ
  let p : WeilCongruence.principalUnits J := ∏ i, w i ^ n i
  let z : C := (p.val : C) - 1 - ∑ i, n i • ((w i).val.val - 1)
  refine ⟨z, WeilCongruence.prod_zpow_sub_one_sub_sum_mem J L h w n, ?_⟩
  have hp : Lie.characterValue χ x = Units.map f.toMonoidHom p.val := by
    have hχ : χ = (characterLatticeEquiv k I).symm n :=
      ((characterLatticeEquiv k I).symm_apply_apply χ).symm
    rw [hχ, characterValue_characterLatticeEquiv_symm]
    change (∏ i, (algebraPointsEquiv I k x i) ^ n i) =
      ((Units.map f.toMonoidHom).comp (WeilCongruence.principalUnits J).subtype) p
    simp only [hx, p, map_prod, map_zpow, MonoidHom.comp_apply, Subgroup.subtype_apply]
  have ht :
      (Lie.characterValue χ (infinitesimalPoint (R := CommRingCat.of k) I k v).val).val.snd =
        ∑ i, n i • v i := by
    rw [characterValue_infinitesimalPoint]
    simp only [infinitesimalUnit, TrivSqZeroExt.snd_mk, zsmul_eq_mul, n]
  rw [hp, ht]
  change f z = f (p.val : C) - 1 - ∑ i, n i • v i
  simp only [z, map_sub, map_one, map_sum, map_zsmul, hv]

end Langlands.GroupScheme.splitTorus

namespace Langlands.Geometry.Building

open Langlands.GroupScheme

set_option quotPrecheck false

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F
local notation "C" => sepClosureIntegers F
local notation "ν" => algebraicExtensionAddValuation F (SeparableClosure F)
local notation "S" => Spec (CommRingCat.of (SeparableClosure F))

private def separableClosureDepthIdeal (r : ℝ≥0) : Ideal C where
  carrier := {x | ((r : ℝ) : WithTop ℝ) ≤ ν (x : Ω)}
  zero_mem' := by simp
  add_mem' ha hb :=
    (le_min ha hb).trans (AddValuation.map_add ν _ _)
  smul_mem' a b hb := by
    change ((r : ℝ) : WithTop ℝ) ≤ ν ((a : Ω) * (b : Ω))
    rw [AddValuation.map_mul]
    have ha := (InducedTorusShallow.geometricValue_nonneg_iff F (a : Ω)).mpr a.property
    exact hb.trans (le_add_of_nonneg_left ha)

local notation "J" => separableClosureDepthIdeal F

private theorem separableClosureDepthIdeal_mul_le {r s : ℝ≥0} (hs : s ≤ 2 * r) :
    J r * J r ≤ J s := by
  apply Ideal.mul_le.mpr
  intro x hx y hy
  change ((s : ℝ) : WithTop ℝ) ≤ ν ((x : Ω) * (y : Ω))
  rw [AddValuation.map_mul]
  change ((r : ℝ) : WithTop ℝ) ≤ ν (x : Ω) at hx
  change ((r : ℝ) : WithTop ℝ) ≤ ν (y : Ω) at hy
  apply le_trans _ (add_le_add hx hy)
  rw [← WithTop.coe_add, WithTop.coe_le_coe]
  exact_mod_cast (show s ≤ r + r from by rwa [← two_mul])

private theorem exists_separableClosurePrincipalUnit {r : ℝ≥0} (hr : 0 < r)
    (u : Ωˣ) (hu : ((r : ℝ) : WithTop ℝ) ≤ ν ((u : Ω) - 1)) :
    ∃ w : WeilCongruence.principalUnits (J r),
      Units.map (algebraMap C Ω).toMonoidHom w.val = u := by
  have hν : ν (u : Ω) = 0 := ((mem_addValuationUnitFiltration_of_pos ν hr u).mpr hu).1
  have hv : sepClosureValuation F (u : Ω) = 1 := by
    have he : ν (u : Ω) = ν 1 := hν.trans (AddValuation.map_one ν).symm
    have hle := (logAdditiveValuation_le_iff (sepClosureValuation F) (localLogScale F)
      (localLogScale_pos F) 1 (u : Ω)).mp he.ge
    have hge := (logAdditiveValuation_le_iff (sepClosureValuation F) (localLogScale F)
      (localLogScale_pos F) (u : Ω) 1).mp he.le
    simpa only [map_one] using le_antisymm hle hge
  let a : C := ⟨(u : Ω), hv.le⟩
  have ha : IsUnit a :=
    ((Valuation.integer.integers (sepClosureValuation F)).isUnit_iff_valuation_eq_one).mpr hv
  refine ⟨⟨ha.unit, (WeilCongruence.mem_principalUnits _ _).mpr ?_⟩, ?_⟩
  · change ((r : ℝ) : WithTop ℝ) ≤ ν (((ha.unit : C) : Ω) - 1)
    rw [IsUnit.unit_spec ha]
    exact hu
  · apply Units.ext
    change ((ha.unit : C) : Ω) = (u : Ω)
    rw [IsUnit.unit_spec ha]

/-- On a split torus with depth-`r` point coordinates, the infinitesimal
coefficients obtained by subtracting one give the first-order character
values modulo depth `s`. -/
theorem splitCharacter_difference_depth {I : Type u} [Fintype I] {r s : ℝ≥0}
    (hr : 0 < r) (hs : s ≤ 2 * r)
    (x : Lie.AffinePoints (splitTorus S I) Ω)
    (hx : ∀ i, ((r : ℝ) : WithTop ℝ) ≤ ν ((splitTorus.algebraPointsEquiv I Ω x i : Ω) - 1))
    (v : I → Ω) (hv : ∀ i, v i = (splitTorus.algebraPointsEquiv I Ω x i : Ω) - 1)
    (χ : characterLattice (splitTorus.commGroupScheme S I)) :
    ((s : ℝ) : WithTop ℝ) ≤ ν ((Lie.characterValue χ x : Ω) - 1 -
      (Lie.characterValue χ (splitTorus.infinitesimalPoint I Ω v).val).val.snd) := by
  classical
  choose w hw using fun i =>
    exists_separableClosurePrincipalUnit F hr (splitTorus.algebraPointsEquiv I Ω x i) (hx i)
  have hcoeff (i : I) : v i = algebraMap C Ω ((w i).val.val - 1) := by
    rw [hv i, map_sub, map_one]
    exact congrArg (fun u : Ωˣ => (u : Ω) - 1) (hw i).symm
  obtain ⟨z, hz, he⟩ := splitTorus.characterValue_sub_one_sub_infinitesimal
    (algebraMap C Ω) (J r) (J s) (separableClosureDepthIdeal_mul_le F hs) w x
    (fun i => (hw i).symm) v hcoeff χ
  rw [← he]
  exact hz

end Langlands.Geometry.Building
