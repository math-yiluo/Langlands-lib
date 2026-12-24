import Langlands.Endoscopy.GenericIntertwining.FullStart

/-! # Strict root inequalities on the integral points of an unramified line -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped TensorProduct
open scoped CategoryTheory.MonObj Topology NNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.GenericIntertwining.RationalWeyl

open Plancherel Plancherel.UnramifiedOperatorFamily

universe u v w

section General

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {H : GroupScheme (Spec (CommRingCat.of F))} [TopologicalSpace (rationalPoints H)]
    {hp : Continuous (rationalValuationImageProjection H)}

set_option quotPrecheck false
local notation "𝕏" => unramifiedCharacters (fun ψ => (rationalNormCharacters H ψ).toMul)

namespace TorusLine

/-- Common parameter filter for the integral points of all the lines. -/
def naturals : Filter ℂ := map (fun n : ℕ => (n : ℂ)) atTop

instance : naturals.NeBot := by unfold naturals; infer_instance

variable (Y : TorusLine hp) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (hT : IsSplitTorus T.toGrp) (j : T.toGrp ⟶ H)

/-- Multiplicative increment when the parameter increases by one. -/
def increment : 𝕏 :=
  rationalImageUnramifiedEquiv H hp (rationalImageComplexCharacter H Y.direction)

theorem point_add_one (z : ℂ) : Y.point (z + 1) = Y.point z * Y.increment := by
  simp only [point, increment, add_smul, one_smul, rationalImageComplexCharacter_add,
    map_mul, mul_assoc]

/-- The normalized real part of the increment restricted to the split torus. -/
def slope : RealTorusSpace.Vstar T :=
  SplitTorus.normalizedRealPart hT (Y.increment.val.toMonoidHom.comp (rationalPoints.map j))

/-- Normalized real parts on the line, after restriction to the split torus. -/
def realPoint (z : ℂ) : RealTorusSpace.Vstar T :=
  SplitTorus.normalizedRealPart hT ((Y.point z).val.toMonoidHom.comp (rationalPoints.map j))

theorem realPoint_add_one (z : ℂ) :
    Y.realPoint hT j (z + 1) = Y.realPoint hT j z + Y.slope hT j := by
  unfold realPoint slope
  rw [point_add_one, ← SplitTorus.normalizedRealPart_mul]
  rfl

theorem realPoint_natCast (n : ℕ) :
    Y.realPoint hT j n = Y.realPoint hT j 0 + (n : ℝ) • Y.slope hT j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, realPoint_add_one, ih, Nat.cast_succ, add_smul,
      one_smul, add_assoc]

/-- A strictly positive slope eventually meets every fixed threshold on
any finite collection of roots, for an arbitrary starting character. -/
theorem eventually_threshold (B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar T))
    {roots : Set (characterLattice T)} (hf : roots.Finite)
    (hpos : Y.slope hT j ∈ rootThresholdRegion B roots 0) (R : ℝ) :
    ∀ᶠ z in naturals, Y.realPoint hT j z ∈ rootThresholdRegion B roots R := by
  rw [naturals, eventually_map]
  change ∀ᶠ n : ℕ in atTop, ∀ α ∈ roots,
    R < B (Y.realPoint hT j n) ((1 : ℝ) ⊗ₜ[ℤ] α)
  apply (eventually_all_finite hf).mpr
  intro α hα
  let a := (1 : ℝ) ⊗ₜ[ℤ] α
  obtain ⟨N, hN⟩ := exists_nat_gt ((R - B (Y.realPoint hT j 0) a) / B (Y.slope hT j) a)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [realPoint_natCast, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul, add_comm, ← sub_lt_iff_lt_add, ← div_lt_iff₀ (hpos α hα)]
  exact hN.trans_le (Nat.cast_le.mpr hn)

/-- Starting at any character, prescribe the real slope on a split torus
whose valuation image injects into the ambient one. -/
theorem exists_with_slope (hp : Continuous (rationalValuationImageProjection H))
    (hH : IsConnectedReductive H) (hj : Function.Injective (rationalValuationImageMap j))
    (x : 𝕏) (d : RealTorusSpace.Vstar T) :
    ∃ Z : TorusLine hp, Z.point 0 = x ∧ Z.slope hT j = d := by
  obtain ⟨rho, hrho⟩ := normalizedRealPart_imageCharacterPullback_surjective_of_injective hT j hj d
  refine ⟨⟨x, rationalImageComplexLift H hH rho⟩, point_zero _, ?_⟩
  simp only [slope, increment, rationalImageComplexCharacter_lift]
  exact hrho

/-- Realize a line strictly positive on the roots selected by a cocharacter. -/
theorem exists_positive (hp : Continuous (rationalValuationImageProjection H))
    (hH : IsConnectedReductive H) (hj : Function.Injective (rationalValuationImageMap j))
    (x : 𝕏) (B : LinearMap.BilinForm ℝ (RealTorusSpace.Vstar T)) (hB : B.Nondegenerate)
    (roots : Set (characterLattice T)) (ν : cocharacterLattice T)
    (hν : ∀ α ∈ roots, 0 < latticePairing T α ν) :
    ∃ Z : TorusLine hp, Z.point 0 = x ∧ Z.slope hT j ∈ rootThresholdRegion B roots 0 := by
  obtain ⟨d, hd⟩ := rootThresholdRegion_nonempty_of_positivePairing hT B hB roots ν hν 0
  obtain ⟨Z, hZ, hZd⟩ := exists_with_slope hT j hp hH hj x d
  exact ⟨Z, hZ, hZd.symm ▸ hd⟩

end TorusLine
end General
end Langlands.Endoscopy.GenericIntertwining.RationalWeyl
