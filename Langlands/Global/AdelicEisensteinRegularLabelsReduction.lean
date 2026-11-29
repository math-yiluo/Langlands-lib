import Langlands.Global.AdelicEisensteinConstantTermExponentLabelsStatement
import Langlands.Global.AdelicEisensteinRegularLabelsOneFamily
import Langlands.Global.AdelicStandardTargetConjugacy
import Langlands.Global.AdelicConstantTermOrbitConjugation
import Langlands.Global.AdelicModulusParameterIsomorphism

/-! # Affine exponent labels in every standard target family -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

/-- The inducing exponent decomposition and square-integrable sign criterion
imply the regular-parameter label theorem in every standard target family. -/
def EisensteinRegularLabelsReductionStatement : Prop :=
  AutomorphicExponentDecompositionStatement.{0} →
  SquareIntegrableInducedExponentSignsStatement →
  EisensteinConstantTermExponentLabelsStatement

set_option maxHeartbeats 3800000 in
theorem eisensteinRegularLabelsReduction : EisensteinRegularLabelsReductionStatement := by
  intro hDecomp hSign F _ _ G P M U A _ _ _ _ _ _ p _ iU l a r _ _ _ hA hT hG hU K hK N d
    rho hsmooth hcalc φ hKmax hrho hφ
  obtain ⟨fam, b, n, R₀, hContinuous, hLabels⟩ :=
    eisensteinRegularLabelsOneFamily hDecomp hSign F G P M U A p iU l a r hA hT hG hU K hK
      rho hsmooth hcalc φ hKmax hrho hφ
  refine ⟨b, n, fun target Q => ?_⟩
  obtain ⟨J, g, j, a', hj, ha, hU', hDom⟩ := fam.standardTargetConjugacy target Q
  obtain ⟨R, k, L, c, hk, hSub, hOrbit⟩ := hLabels J
  let L' (i : Fin k) := (parameterRestrict j.hom).comp (L i)
  let c' (i : Fin k) := parameterRestrict j.hom (c i)
  refine ⟨max R₀ R, k, L', c', hk, ?_, ?_⟩
  · intro i x s hs
    obtain ⟨t, ht, hPoint⟩ := hDom s hs
    have hHalf := (modulusParameterIsomorphism j).2
    simp only [L', c', LinearMap.comp_apply, ← map_add, StandardParabolicFamily.halfModulus,
      ← hHalf, parameterPower_pullback, hPoint]
    exact hSub i x t ht
  · intro lam hlam
    have hlam₀ : r.IsRegularParameter hA hT R₀ lam := fun α hα =>
      (le_max_left _ _).trans_lt (hlam α hα)
    have hlam₁ : r.IsRegularParameter hA hT R lam := fun α hα =>
      (le_max_right _ _).trans_lt (hlam α hα)
    obtain ⟨f, hf, hExp⟩ := hOrbit lam hlam₁
    let terms (i : Fin k) (y : AdelicGroupPoints F G) := f i (innerAdelicPoint F G g * y)
    refine ⟨terms, ?_, ?_⟩
    · intro i
      simpa only [L', c', LinearMap.comp_apply, map_add] using
        fam.polynomialOrbitConjugation target J Q g j.hom a' hj ha (L i lam + c i) n (f i) (hf i)
    · have hInv := eisensteinSeries_leftRationalInvariant hK hφ.1.1 hU r.isCompatible.levi lam
      let E : ContinuousRationalFunctions F G :=
        ⟨⟨hK.eisensteinSeries φ lam, fun q x => hInv _ ⟨q, rfl⟩ x⟩, hContinuous lam hlam₀⟩
      funext y
      have hCT := fam.constantTerm_eq_of_radicalConjugation target J Q g hU' E y
      change target.constantTerm Q (hK.eisensteinSeries φ lam) y =
        fam.constantTerm J (hK.eisensteinSeries φ lam) (innerAdelicPoint F G g * y) at hCT
      rw [hCT, hExp, Finset.sum_apply, Finset.sum_apply]

end Langlands.Global
