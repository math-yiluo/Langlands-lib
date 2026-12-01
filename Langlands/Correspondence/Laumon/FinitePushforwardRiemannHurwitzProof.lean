import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FinitePushforwardConductorReduction
import Langlands.Correspondence.Laumon.CompactEulerCharacteristicConstantField
import Langlands.Correspondence.Laumon.CurveRiemannHurwitzEulerCharacteristic

/-!
# The Riemann–Hurwitz clause of the finite-pushforward conductor formulas

This file proves `Langlands.Henniart.Laumon.FinitePushforwardRiemannHurwitzStatement`
(`finitePushforwardRiemannHurwitz`): let `k` be a finite field and `ℓ` a prime different from
the characteristic of `k`. For a finite morphism `f : Y → X` of smooth integral curves over `k`,
with `X` proper and `κ(Y)/κ(X)` separable of degree `n`, the different
exponents `δ_y` vanish at all but finitely many closed points and
`χ_c(Y_k̄, ℚ̄_ℓ) = n χ_c(X_k̄, ℚ̄_ℓ) - Σ_y deg y · δ_y`.

Neither curve is assumed geometrically connected. The proof passes to the constant field
`κ = Γ(X, 𝒪_X)` of `X`, over which `X` is geometrically connected
(`Langlands.AlgebraicGeometry.exists_constantField`), and regards `Y` as a `κ`-curve through
`f`. Over `κ` the coherent Riemann–Hurwitz formula
`-2 χ(Y, 𝒪_Y) = n (-2 χ(X, 𝒪_X)) + Σ_y δ_y [κ(y) : κ]` holds
(`exists_relativeDifferentials_iso_different`,
`neg_two_mul_eulerChar_eq_of_relativeDifferentials_iso`). Multiplying by `[κ : k]` turns the
`κ`-invariants into `k`-invariants (`Langlands.AlgebraicGeometry.eulerChar_eq_finrank_mul`,
`Langlands.AlgebraicGeometry.degreeOver_comp_specMap`), and
`χ_c(Z_k̄, ℚ̄_ℓ) = 2 χ(Z, 𝒪_Z)` for `Z = X, Y`
(`compactEulerCharacteristic_unit_eq_two_mul_eulerChar`) gives the formula.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

set_option synthInstance.maxHeartbeats 400000 in
/-- Proof of `FinitePushforwardRiemannHurwitzStatement`. -/
theorem finitePushforwardRiemannHurwitz : FinitePushforwardRiemannHurwitzStatement.{u} := by
  intro k _ _ ℓ _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ hgen hsep n hXp
  have hfw : f.left ≫ X.hom = Y.hom := Over.w f
  have hYp : IsProper Y.hom := by rw [← hfw]; infer_instance
  -- The constant field `κ = Γ(X, 𝒪_X)`.
  obtain ⟨κ, _, _, q, _, _, hq, _, _, _, hbij⟩ :=
    Langlands.AlgebraicGeometry.exists_constantField k X.left X.hom 1
  have : Finite κ := Module.finite_of_finite k
  let κX : X.left.Over (Spec (.of κ)) := ⟨q⟩
  let κY : Y.left.Over (Spec (.of κ)) := ⟨f.left ≫ q⟩
  have : f.left.IsOver (Spec (.of κ)) := ⟨rfl⟩
  have hqY : (f.left ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ)) = Y.hom := by
    rw [Category.assoc, hq, hfw]
  have : SmoothOfRelativeDimension 1
      ((f.left ≫ q) ≫ Spec.map (CommRingCat.ofHom (algebraMap k κ))) := by
    rw [hqY]; infer_instance
  have : SmoothOfRelativeDimension 1 (Y.left ↘ Spec (.of κ)) :=
    Langlands.AlgebraicGeometry.smoothOfRelativeDimension_of_comp_specMap (k := k) (f.left ≫ q) 1
  have : SmoothOfRelativeDimension 1 (X.left ↘ Spec (.of κ)) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 q)
  have : IsProper (X.left ↘ Spec (.of κ)) := inferInstanceAs (IsProper q)
  have : IsProper (Y.left ↘ Spec (.of κ)) := inferInstanceAs (IsProper (f.left ≫ q))
  have : Scheme.GlobalSectionsBijective κ X.left := ⟨hbij⟩
  -- The coherent Riemann–Hurwitz formula over `κ`.
  obtain ⟨D, hD, ⟨e⟩⟩ := exists_relativeDifferentials_iso_different κ f.left hgen hsep
  have hA := neg_two_mul_eulerChar_eq_of_relativeDifferentials_iso κ X.left Y.left f.left hgen D e
  -- Passing from `κ` to `k`.
  have hY1 := Langlands.AlgebraicGeometry.eulerChar_eq_finrank_mul (k := k) (κ := κ)
    (Z := Y.left) hqY (SheafOfModules.unit Y.left.ringCatSheaf)
  have hX1 := Langlands.AlgebraicGeometry.eulerChar_eq_finrank_mul (k := k) (κ := κ)
    (Z := X.left) hq (SheafOfModules.unit X.left.ringCatSheaf)
  have hdeg (y : Y.left) : Y.hom.degreeOver y = Module.finrank k κ * (f.left ≫ q).degreeOver y := by
    rw [← hqY, Langlands.AlgebraicGeometry.degreeOver_comp_specMap]
  -- Closed points and points with finite residue field.
  have hpts : Y.left.finitePoints = closedPoints Y.left := Y.hom.finitePoints_eq_closedPoints
  let E : Y.left.finitePoints ≃ closedPoints Y.left := Set.equivOfEq hpts
  have hδ (y : Y.left.finitePoints) : curveDifferentExponent f.left y.1 = D (E y) := (hD (E y)).symm
  refine ⟨?_, ?_⟩
  · refine (D.support.finite_toSet.preimage E.injective.injOn).subset fun y hy ↦ ?_
    simpa [hδ] using hy
  · have hsum : ∑ᶠ y : Y.left.finitePoints,
        (Y.hom.degreeOver y.1 : ℤ) * (curveDifferentExponent f.left y.1 : ℤ) =
        Module.finrank k κ * D.sum fun y d ↦ (d : ℤ) * (Y.left ↘ Spec (.of κ)).degreeOver y.1 := by
      have h1 : ∑ᶠ y : Y.left.finitePoints,
          (Y.hom.degreeOver y.1 : ℤ) * (curveDifferentExponent f.left y.1 : ℤ) =
          ∑ᶠ y : closedPoints Y.left, (Y.hom.degreeOver y.1 : ℤ) * (D y : ℤ) := by
        rw [← finsum_comp_equiv E]
        exact finsum_congr fun y ↦ by rw [hδ]; rfl
      rw [h1, finsum_eq_sum_of_support_subset _ (s := D.support) fun y hy ↦ by
        simp only [Function.mem_support, ne_eq, mul_eq_zero, Nat.cast_eq_zero, not_or] at hy
        simpa using hy.2, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hdeg, show Y.left ↘ Spec (.of κ) = f.left ≫ q from rfl]
      push_cast
      ring
    have hBX := compactEulerCharacteristic_unit_eq_two_mul_eulerChar k ℓ X
    have hBY := compactEulerCharacteristic_unit_eq_two_mul_eulerChar k ℓ Y
    rw [hBY, hBX, hsum]
    change 2 * Scheme.Modules.eulerChar (X := Y.left) k (SheafOfModules.unit Y.left.ringCatSheaf) =
      (n : ℤ) * (2 * Scheme.Modules.eulerChar (X := X.left) k
        (SheafOfModules.unit X.left.ringCatSheaf)) - _
    rw [hY1, hX1]
    linear_combination (-(Module.finrank k κ : ℤ)) * hA

end Langlands.Henniart.Laumon
