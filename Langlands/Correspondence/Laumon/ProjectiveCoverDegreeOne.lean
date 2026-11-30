import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.CurveRiemannHurwitzProof
import WeilConjectures.AlgebraicGeometry.ProjectiveLineGenusZero
import WeilConjectures.AlgebraicGeometry.NormalizationCover

/-!
# Covers of the projective line with ramification index one have degree one

Over an algebraically closed field, a finite generically separable morphism from a smooth proper
geometrically connected integral curve to the projective line whose ramification indices at the
closed points are all `1` has degree one. This follows from the Riemann–Hurwitz formula
`curveRiemannHurwitzDifferent` and the vanishing of the genus of the projective line.
-/

noncomputable section

universe u

open AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- **A cover of `ℙ¹` with all ramification indices `1` has degree one.** Over an algebraically
closed field `κ`, a finite generically separable morphism `f : Y ⟶ ℙ¹_κ` from a smooth proper
geometrically connected integral curve with ramification index `1` at every closed point has
`[κ(Y) : κ(ℙ¹)] = 1`: the Riemann–Hurwitz formula `curveRiemannHurwitzDifferent` gives
`2 g(Y) - 2 = -2 [κ(Y) : κ(ℙ¹)]`, as `ℙ¹` has genus `0`, and `g(Y) ≥ 0`. -/
theorem finrank_eq_one_of_forall_ramificationIndex_eq_one (κ : Type u) [Field κ] [IsAlgClosed κ]
    (Y : Scheme.{u}) [Y.Over (Spec (.of κ))] [SmoothOfRelativeDimension 1 (Y ↘ Spec (.of κ))]
    [IsProper (Y ↘ Spec (.of κ))] [GeometricallyConnected (Y ↘ Spec (.of κ))] [IsIntegral Y]
    (f : Y ⟶ ProjectiveLine (Spec (.of κ))) [f.IsOver (Spec (.of κ))] [IsFinite f]
    (hgen : f (genericPoint Y) = genericPoint (ProjectiveLine (Spec (.of κ))))
    (hsep : letI := (f.functionFieldMap hgen).hom.toAlgebra
      Algebra.IsSeparable (ProjectiveLine (Spec (.of κ))).functionField Y.functionField)
    (he : haveI : IsLocallyNoetherian Y :=
        LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of κ))
      ∀ y : closedPoints Y, f.ramificationIndex y.1 = 1) :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    Module.finrank (ProjectiveLine (Spec (.of κ))).functionField Y.functionField = 1 := by
  obtain ⟨-, -, hproper, hgenus, -⟩ := ProjectiveSpace.isConnectedCurve_smooth_proper_genus_zero κ
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of κ))
  let := (f.functionFieldMap hgen).hom.toAlgebra
  have h3 := (curveRiemannHurwitzDifferent.{u} κ (ProjectiveLine (Spec (.of κ))) Y f hgen
    hsep).2.2 (fun y ↦ by
      rw [he y]
      simp)
  have hsum : (∑ᶠ y : closedPoints Y, (f.ramificationIndex y.1 - 1) *
      ((Y ↘ Spec (.of κ)).degreeOver y.1 : ℤ)) = 0 := by
    rw [← finsum_zero (α := closedPoints Y) (M := ℤ)]
    exact finsum_congr fun y ↦ by rw [he y, sub_self, zero_mul]
  rw [hsum, add_zero] at h3
  have : FiniteDimensional (ProjectiveLine (Spec (.of κ))).functionField Y.functionField :=
    f.finiteDimensional_functionField hgen
  have hpos : 0 < Module.finrank (ProjectiveLine (Spec (.of κ))).functionField Y.functionField :=
    Module.finrank_pos
  have hgX : ((ProjectiveLine (Spec (.of κ)) ↘ Spec (.of κ)).genus : ℤ) = 0 := by
    exact_mod_cast hgenus
  rw [hgX] at h3
  have hgY : (0 : ℤ) ≤ (Y ↘ Spec (.of κ)).genus := by positivity
  omega

end Langlands.Henniart.Laumon
