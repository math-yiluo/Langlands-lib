/-
The proof of `Langlands.Henniart.Laumon.degree_relativeDifferentials_eq_neg_two_mul_eulerChar` is
adapted from the proof of `AlgebraicGeometry.Scheme.degree_relativeDifferentials` in
weil-conjectures (https://github.com/formal-arithmetic-geometry/weil-conjectures) at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/AlgebraicGeometry/Curve/RiemannRoch.lean`,
Copyright (c) 2026 Claude, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 30 November 2026: drop the hypothesis that `k → Γ(X, 𝒪_X)` is
bijective and state the result as `deg Ω¹ = -2 χ(X, 𝒪_X)` instead of `2 p_a - 2`.
-/
import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CurveDifferentialsDifferent
import Langlands.Correspondence.Laumon.CurveRiemannHurwitzOfDifferentials

/-!
# The Riemann–Hurwitz formula in terms of `χ(𝒪)`, without geometric connectedness of the cover

Let `f : Y ⟶ X` be a finite morphism of smooth proper integral curves over a perfect field `κ`,
mapping the generic point to the generic point, with `κ(Y)/κ(X)` separable of degree `n`, and
assume `H⁰(X, 𝒪_X) = κ`. The curve `Y` need not be geometrically connected over `κ`. Then
`-2 χ(Y, 𝒪_Y) = n (-2 χ(X, 𝒪_X)) + ∑_y δ_y [κ(y) : κ]`, where `δ_y` is the different exponent
(`curveDifferentExponent`) and `y` runs over the closed points of `Y`. The formula is the
combination of `exists_relativeDifferentials_iso_different` and
`neg_two_mul_eulerChar_eq_of_relativeDifferentials_iso`.

This is the Riemann–Hurwitz formula `2g(Y) - 2 = n (2g(X) - 2) + deg D_f` written with
`2g - 2 = -2 χ(𝒪)`, the form that holds when `H⁰(Y, 𝒪_Y)` is a proper extension of `κ`.
The ingredients:

* `degree_relativeDifferentials_eq_neg_two_mul_eulerChar`: `deg Ω¹_{Y/κ} = -2 χ(Y, 𝒪_Y)` for
  every smooth proper curve, by Serre duality `h⁰(Ω¹) = h¹(𝒪)` and `h¹(Ω¹) = h⁰(𝒪)`;
* `exists_relativeDifferentials_iso_different`: `Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)` for an
  effective divisor `D` with coefficients `δ_y`, from the zero scheme of
  `f^*Ω¹_{X/κ} ⟶ Ω¹_{Y/κ}` (Serre, *Local Fields*, III §7, Prop. 14);
* `neg_two_mul_eulerChar_eq_of_relativeDifferentials_iso`: taking degrees in that isomorphism,
  with `deg f^*Ω¹_{X/κ} = n deg Ω¹_{X/κ}`, which uses `H⁰(X, 𝒪_X) = κ`.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory

open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Henniart.Laumon

/-- **The degree of the canonical module.** On a smooth proper curve `X` over a field `k`,
`deg Ω¹_{X/k} = -2 χ(X, 𝒪_X)`, where `deg ℒ = χ(ℒ) - χ(𝒪_X)`. Serre duality gives
`h⁰(Ω¹) = h¹(𝒪_X)` and `h¹(Ω¹) = h⁰(𝒪_X)`. No hypothesis `H⁰(X, 𝒪_X) = k` is needed; under it
this is `deg Ω¹_{X/k} = 2g - 2`. -/
theorem degree_relativeDifferentials_eq_neg_two_mul_eulerChar {k : Type u} [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))]
    [IsProper (X ↘ Spec (.of k))] :
    (X ↘ Spec (.of k)).relativeDifferentials.degree k =
      -2 * Scheme.Modules.eulerChar (X := X) k (SheafOfModules.unit X.ringCatSheaf) := by
  -- Serre duality for `ℱ = 𝒪_X` and `q = 0`, with `𝒪_Xᵛ ⊗ Ω¹ ≅ Ω¹`.
  obtain ⟨e⟩ := Scheme.serreDuality (k := k) (X := X) 1 0 rfl
  obtain ⟨d⟩ := Scheme.Modules.nonempty_dual_unit_iso (X := X)
  have : (SheafOfModules.unit X.ringCatSheaf).IsInvertible :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u}
  let 𝒪 : (SheafOfModules.isFiniteLocallyFree X.ringCatSheaf).FullSubcategory :=
    ⟨SheafOfModules.unit X.ringCatSheaf,
      SheafOfModules.IsInvertible.isFiniteLocallyFree.{u, u, u} _⟩
  have h : Module.finrank k
      (Module.Dual k (Scheme.Modules.H (X := X) (show X.Modules from 𝒪.obj) 0)) =
      Scheme.Modules.finrankH k (𝒪.objᵛ ⊗ (X ↘ Spec (.of k)).relativeDifferentials) 1 :=
    (e.app (Opposite.op 𝒪)).toLinearEquiv.finrank_eq
  rw [Subspace.dual_finrank_eq] at h
  have h1 : Scheme.Modules.finrankH k (X ↘ Spec (.of k)).relativeDifferentials 1 =
      Scheme.Modules.finrankH (X := X) k (SheafOfModules.unit X.ringCatSheaf) 0 := by
    rw [← Scheme.Modules.finrankH_congr k (whiskerRightIso d _ ≪≫ λ_ _) 1, ← h]
    rfl
  have := Scheme.Hom.isInvertible_relativeDifferentials (X ↘ Spec (.of k))
  have := Scheme.Modules.IsInvertible.of_sheafOfModules (X ↘ Spec (.of k)).relativeDifferentials
  have : SheafOfModules.IsQuasicoherent (R := X.ringCatSheaf)
      (X ↘ Spec (.of k)).relativeDifferentials :=
    Scheme.Modules.IsInvertible.isQuasicoherent _
  have := SheafOfModules.isQuasicoherent_unit (R := X.ringCatSheaf)
  have hΩ := Scheme.Modules.eulerChar_eq_finrankH_zero_sub_finrankH_one (k := k)
    (X ↘ Spec (.of k)).relativeDifferentials
  have hO := Scheme.Modules.eulerChar_eq_finrankH_zero_sub_finrankH_one (k := k)
    (SheafOfModules.unit X.ringCatSheaf)
  have h0 := Scheme.finrankH_relativeDifferentials_zero_eq_arithmeticGenus (k := k) (X := X)
  rw [Scheme.Modules.degree, hΩ, hO, h0, h1]
  unfold Scheme.arithmeticGenus
  ring

section Different

variable (κ : Type u) [Field κ] [PerfectField κ] {X Y : Scheme.{u}} [X.Over (Spec (.of κ))]
  [SmoothOfRelativeDimension 1 (X ↘ Spec (.of κ))] [IsIntegral X] [IsIntegral Y]
  [Y.Over (Spec (.of κ))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of κ))]
  [QuasiCompact (Y ↘ Spec (.of κ))]
  (f : Y ⟶ X) [f.IsOver (Spec (.of κ))] [IsFinite f] (hgen : f (genericPoint Y) = genericPoint X)
  (hsep : letI := (f.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable X.functionField Y.functionField)

include hsep in
/-- **Differentials and the different, without properness or geometric connectedness.** Let
`κ` be a perfect field, `X` and `Y` integral curves smooth over `κ` with `Y` quasi-compact, and
`f : Y ⟶ X` a finite morphism over `κ` mapping the generic point to the generic point, with
`κ(Y)/κ(X)` separable. There is an effective divisor `D` on `Y` whose coefficient at each closed
point `y` is the different exponent `δ_y` (`curveDifferentExponent`), with
`Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`, where `𝒪_Y(D)` is the dual of the ideal sheaf of `D`. -/
theorem exists_relativeDifferentials_iso_different :
    haveI : Smooth (Y ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth 1 _
    haveI : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of κ))
    ∃ D : closedPoints Y →₀ ℕ, (∀ P : closedPoints Y, D P = curveDifferentExponent f P.1) ∧
      Nonempty ((Y ↘ Spec (.of κ)).relativeDifferentials ≅
        (Scheme.Modules.pullback f).obj (X ↘ Spec (.of κ)).relativeDifferentials ⊗
          (Scheme.Divisor.idealSheaf D).toModulesᵛ) := by
  have : Smooth (Y ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth 1 _
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of κ))
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace (Y ↘ Spec (.of κ))
  have : IsNoetherian Y := {}
  have : SmoothOfRelativeDimension 1 (f ≫ X ↘ Spec (.of κ)) := by
    rw [comp_over]; infer_instance
  have := (X ↘ Spec (.of κ)).isInvertible_relativeDifferentials
  have := (f ≫ X ↘ Spec (.of κ)).isInvertible_relativeDifferentials
  have : SheafOfModules.IsInvertible.{u, u, u}
      ((Scheme.Modules.pullback f).obj (X ↘ Spec (.of κ)).relativeDifferentials) :=
    .pullback inferInstance
  obtain ⟨y₀, -, hy₀⟩ := isClosed_univ.exists_closed_singleton (X := Y) Set.univ_nonempty
  have hφ := (ordAt_zeroLocus_differentialsPullbackHom κ f hgen hsep y₀ hy₀).2
  have hinv := Scheme.Modules.Hom.isInvertible_zeroLocus hφ
  obtain ⟨D, hD⟩ := hinv.exists_eq_idealSheaf (Y ↘ Spec (.of κ))
  have hDy (P : closedPoints Y) : D P = curveDifferentExponent f P.1 := by
    have h := (ordAt_zeroLocus_differentialsPullbackHom κ f hgen hsep P.1 P.2).1
    rw [hD, Scheme.Divisor.ordAt_idealSheaf (Y ↘ Spec (.of κ)) D P] at h
    exact_mod_cast h
  obtain ⟨e⟩ := Scheme.Modules.Hom.nonempty_iso_dual_toModules_tensorObj
    (differentialsPullbackHom (X ↘ Spec (.of κ)) f) hinv
  exact ⟨D, hDy, ⟨eqToIso (by rw [comp_over]) ≪≫ e ≪≫ eqToIso (by rw [hD]) ≪≫ β_ _ _⟩⟩

end Different

/-- **Degrees in `Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`.** Let `X` and `Y` be smooth proper integral
curves over a field `κ` with `H⁰(X, 𝒪_X) = κ`, `f : Y ⟶ X` a finite morphism over `κ` mapping
the generic point to the generic point, and `D = ∑_y d_y [y]` an effective divisor on `Y` with
`Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`. Then
`-2 χ(Y, 𝒪_Y) = [κ(Y) : κ(X)] (-2 χ(X, 𝒪_X)) + ∑_y d_y [κ(y) : κ]`. -/
theorem neg_two_mul_eulerChar_eq_of_relativeDifferentials_iso (κ : Type u) [Field κ]
    (X Y : Scheme.{u}) [X.Over (Spec (.of κ))] [Y.Over (Spec (.of κ))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of κ))] [IsProper (X ↘ Spec (.of κ))]
    [Scheme.GlobalSectionsBijective κ X] [IsIntegral X]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of κ))] [IsProper (Y ↘ Spec (.of κ))] [IsIntegral Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of κ))] [IsFinite f]
    (hgen : f (genericPoint Y) = genericPoint X) (D : closedPoints Y →₀ ℕ)
    (e : (Y ↘ Spec (.of κ)).relativeDifferentials ≅
      (Scheme.Modules.pullback f).obj (X ↘ Spec (.of κ)).relativeDifferentials ⊗
        (Scheme.Divisor.idealSheaf D).toModulesᵛ) :
    letI := (f.functionFieldMap hgen).hom.toAlgebra;
    -2 * Scheme.Modules.eulerChar (X := Y) κ (SheafOfModules.unit Y.ringCatSheaf) =
      (Module.finrank X.functionField Y.functionField : ℤ) *
          (-2 * Scheme.Modules.eulerChar (X := X) κ (SheafOfModules.unit X.ringCatSheaf)) +
        D.sum fun y d ↦ (d : ℤ) * (Y ↘ Spec (.of κ)).degreeOver y.1 := by
  let := (f.functionFieldMap hgen).hom.toAlgebra
  have : Smooth (X ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (Y ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth 1 _
  have := Scheme.Hom.isInvertible_relativeDifferentials (X ↘ Spec (.of κ))
  have := Scheme.Modules.IsInvertible.of_sheafOfModules (X ↘ Spec (.of κ)).relativeDifferentials
  have := Scheme.Hom.isInvertible_relativeDifferentials (Y ↘ Spec (.of κ))
  have := Scheme.Modules.IsInvertible.of_sheafOfModules (Y ↘ Spec (.of κ)).relativeDifferentials
  have := (Scheme.Divisor.isInvertible_idealSheaf (Y ↘ Spec (.of κ)) D).isInvertible_dual_toModules
  have hY := degree_relativeDifferentials_eq_neg_two_mul_eulerChar (k := κ) (X := Y)
  have hX := degree_relativeDifferentials_eq_neg_two_mul_eulerChar (k := κ) (X := X)
  have hT : ((Scheme.Modules.pullback f).obj (X ↘ Spec (.of κ)).relativeDifferentials ⊗
      (Scheme.Divisor.idealSheaf D).toModulesᵛ).degree κ =
      ((Scheme.Modules.pullback f).obj (X ↘ Spec (.of κ)).relativeDifferentials).degree κ +
        (Scheme.Divisor.idealSheaf D).toModulesᵛ.degree κ :=
    Scheme.Modules.degree_tensorObj _ _
  have hP :=
    Langlands.AlgebraicGeometry.Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree
      κ f hgen (X ↘ Spec (.of κ)).relativeDifferentials
  have hD := Scheme.Divisor.degree_dual_toModules_idealSheaf (k := κ) D
  rw [Scheme.Modules.degree_congr κ e, hT, hP, hD, hX] at hY
  rw [← hY]

end Langlands.Henniart.Laumon
