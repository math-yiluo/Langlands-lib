import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CurveRiemannHurwitz
import Langlands.AlgebraicGeometry.CurveFinitePullbackDegree

/-!
# The Riemann–Hurwitz formula from the comparison of canonical modules

For a finite morphism `f : Y ⟶ X` of smooth proper geometrically connected curves over a field
`κ` mapping the generic point to the generic point, an isomorphism
`Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)` with an effective divisor `D = ∑_y d_y [y]` gives, on taking
degrees, `2g(Y) - 2 = n (2g(X) - 2) + ∑_y d_y [κ(y) : κ]` with `n = [κ(Y) : κ(X)]`
(`two_mul_genus_sub_two_eq_of_relativeDifferentials_iso`). Applied to the different divisor, this
derives `CurveRiemannHurwitzDifferentStatement` from `CurveDifferentialsDifferentStatement` and
`TameCurveDifferentStatement`
(`curveRiemannHurwitzDifferentStatement_of_curveDifferentialsDifferentStatement`). This is the
Hurwitz formula used in Raynaud, Séminaire Bourbaki 286, §4, proof of Lemme 1, pp. 133–134, with
the sign of its different term corrected.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory MonoidalCategory

open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.Henniart.Laumon

/-- **Degrees in `Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`.** Let `X` and `Y` be smooth proper
geometrically connected integral curves over a field `κ`, `f : Y ⟶ X` a finite morphism over `κ`
mapping the generic point to the generic point, and `D = ∑_y d_y [y]` an effective divisor on `Y`
with `Ω¹_{Y/κ} ≅ f^*Ω¹_{X/κ} ⊗ 𝒪_Y(D)`, where `𝒪_Y(D)` is the dual of
`AlgebraicGeometry.Scheme.Divisor.idealSheaf D`. Then
`2g(Y) - 2 = [κ(Y) : κ(X)] (2g(X) - 2) + ∑_y d_y [κ(y) : κ]`.

The degrees are `deg Ω¹ = 2g - 2` (`AlgebraicGeometry.Scheme.degree_relativeDifferentials` and
`AlgebraicGeometry.Scheme.genus_eq_arithmeticGenus`), the degree of a tensor product of invertible
modules is the sum of the degrees, `deg f^*Ω¹_{X/κ} = [κ(Y) : κ(X)] deg Ω¹_{X/κ}`
(`Langlands.AlgebraicGeometry.Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree`)
and `deg 𝒪_Y(D) = ∑_y d_y [κ(y) : κ]`
(`AlgebraicGeometry.Scheme.Divisor.degree_dual_toModules_idealSheaf`). -/
theorem two_mul_genus_sub_two_eq_of_relativeDifferentials_iso (κ : Type u) [Field κ]
    (X Y : Scheme.{u}) [X.Over (Spec (.of κ))] [Y.Over (Spec (.of κ))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of κ))] [IsProper (X ↘ Spec (.of κ))]
    [GeometricallyConnected (X ↘ Spec (.of κ))] [IsIntegral X]
    [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of κ))] [IsProper (Y ↘ Spec (.of κ))]
    [GeometricallyConnected (Y ↘ Spec (.of κ))] [IsIntegral Y]
    (f : Y ⟶ X) [f.IsOver (Spec (.of κ))] [IsFinite f]
    (hgen : f (genericPoint Y) = genericPoint X) (D : closedPoints Y →₀ ℕ)
    (e : (Y ↘ Spec (.of κ)).relativeDifferentials ≅
      (Scheme.Modules.pullback f).obj (X ↘ Spec (.of κ)).relativeDifferentials ⊗
        (Scheme.Divisor.idealSheaf D).toModulesᵛ) :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    2 * ((Y ↘ Spec (.of κ)).genus : ℤ) - 2 =
      (Module.finrank X.functionField Y.functionField : ℤ) *
          (2 * ((X ↘ Spec (.of κ)).genus : ℤ) - 2) +
        D.sum fun y d ↦ (d : ℤ) * (Y ↘ Spec (.of κ)).degreeOver y.1 := by
  let := (f.functionFieldMap hgen).hom.toAlgebra
  have : Smooth (X ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (Y ↘ Spec (.of κ)) := SmoothOfRelativeDimension.smooth 1 _
  have := Scheme.Hom.isInvertible_relativeDifferentials (X ↘ Spec (.of κ))
  have := Scheme.Modules.IsInvertible.of_sheafOfModules (X ↘ Spec (.of κ)).relativeDifferentials
  have := Scheme.Hom.isInvertible_relativeDifferentials (Y ↘ Spec (.of κ))
  have := Scheme.Modules.IsInvertible.of_sheafOfModules (Y ↘ Spec (.of κ)).relativeDifferentials
  have := (Scheme.Divisor.isInvertible_idealSheaf (Y ↘ Spec (.of κ)) D).isInvertible_dual_toModules
  have hY := Scheme.degree_relativeDifferentials (k := κ) (X := Y)
  have hX := Scheme.degree_relativeDifferentials (k := κ) (X := X)
  have hT : ((Scheme.Modules.pullback f).obj (X ↘ Spec (.of κ)).relativeDifferentials ⊗
      (Scheme.Divisor.idealSheaf D).toModulesᵛ).degree κ =
      ((Scheme.Modules.pullback f).obj (X ↘ Spec (.of κ)).relativeDifferentials).degree κ +
        (Scheme.Divisor.idealSheaf D).toModulesᵛ.degree κ :=
    Scheme.Modules.degree_tensorObj _ _
  have hP := Langlands.AlgebraicGeometry.Scheme.Modules.degree_pullback_eq_finrank_functionField_mul_degree
    κ f hgen (X ↘ Spec (.of κ)).relativeDifferentials
  have hD := Scheme.Divisor.degree_dual_toModules_idealSheaf (k := κ) D
  rw [Scheme.Modules.degree_congr κ e, hT, hP, hD] at hY
  rw [Scheme.genus_eq_arithmeticGenus, Scheme.genus_eq_arithmeticGenus, ← hX, ← hY]

/-- **The Riemann–Hurwitz formula from the different** (Raynaud, Séminaire Bourbaki 286, §4,
proof of Lemme 1, pp. 133–134, sign corrected, and Serre, *Local Fields*, III §6, Prop. 13, p. 58
for the tame case).
`CurveDifferentialsDifferentStatement` and `TameCurveDifferentStatement` imply
`CurveRiemannHurwitzDifferentStatement`. Item 1 is
`two_mul_genus_sub_two_eq_of_relativeDifferentials_iso` for the isomorphism of conjunct 5 of
`CurveDifferentialsDifferentStatement`. Item 2 rewrites its sum as the degree of the divisor
because residue degrees are one over an algebraically closed field. Item 3 replaces each
coefficient of the different divisor by `e_y - 1`, by conjunct 4 and
`TameCurveDifferentStatement`. -/
theorem curveRiemannHurwitzDifferentStatement_of_curveDifferentialsDifferentStatement
    (hdiff : CurveDifferentialsDifferentStatement.{u})
    (htame : TameCurveDifferentStatement.{u}) :
    CurveRiemannHurwitzDifferentStatement.{u} := by
  intro κ _ _ X Y _ _ _ _ _ _ _ _ _ _ f _ _ hgen hsep
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of κ))
  obtain ⟨-, -, -, h4, ⟨e⟩⟩ := hdiff κ X Y f hgen hsep
  have h1 := two_mul_genus_sub_two_eq_of_relativeDifferentials_iso κ X Y f hgen
    (curveDifferent f) e
  refine ⟨h1, fun _ ↦ ?_, fun htm ↦ ?_⟩
  · rw [h1, ← Scheme.Divisor.degree_dual_toModules_idealSheaf (k := κ),
      Scheme.Divisor.degree_dual_toModules_idealSheaf_eq_degree]
  · rw [h1]
    congr 1
    have hpt (y : closedPoints Y) :
        (f.ramificationIndex y.1 - 1) * ((Y ↘ Spec (.of κ)).degreeOver y.1 : ℤ) =
          ((curveDifferent f y : ℕ) : ℤ) * (Y ↘ Spec (.of κ)).degreeOver y.1 := by
      rw [h4 y, htame κ X Y f hgen hsep y (htm y)]
    rw [finsum_congr hpt, finsum_eq_sum_of_support_subset _ (s := (curveDifferent f).support)]
    · rfl
    · intro y hy
      rw [Function.mem_support] at hy
      rw [Finset.mem_coe, Finsupp.mem_support_iff]
      exact_mod_cast left_ne_zero_of_mul hy

end Langlands.Henniart.Laumon
