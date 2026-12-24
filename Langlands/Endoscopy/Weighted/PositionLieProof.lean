import Langlands.Endoscopy.Weighted.PositionLie
import Langlands.Endoscopy.Weighted.PositionIntegralProof

/-! # Weighted Lie localization from compact open localization -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory MeasureTheory.Measure QuotientIntegration MulAction ActionOrbital

universe s u v l b a w t

/-- Weighted Lie localization follows from compact open localization applied
to the hull volume times the orbit test. -/
theorem positionLie_of_positionIntegral (hP : PositionIntegralStatement.{u, v, t}) :
    PositionLieStatement.{s, u, v, l, b, a, w, t} := by
  intro F _ _ _ _ G _ _ _ _ _ _ _ _ H _ _ _ _ _ _ _ _ L _ _ _ B _ _ _ I _ V _ _ _ _ _
    j hjc dg _ _ dh _ K hKo hKc x y hTc hj _ _ _ _ ds _ _ dt _ _ hmap _ _ _ _ dS dT hS hT
    dv _ Y f P _ n f' c hc hdisj hsupp htest hmeas hint
  set Φ := arthurIntegrand dv Y (orbitFunction G x f) with hΦ
  have hsupp' : ∀ g, Φ (leftQuotientMap (stabilizer G x) g) ≠ 0 →
      ∃ i, g ∈ positionPiece j.toMonoidHom K (n i) := by
    intro g hg
    refine hsupp g fun h0 => hg ?_
    change (arthurWeight dv (Y (leftQuotientMap _ g)) : ℂ) * f (g⁻¹ • x) = 0
    rw [h0, mul_zero]
  obtain ⟨hloc, hsum⟩ :=
    hP j hjc dg dh K hKo hKc hTc hj ds dt hmap dS dT hS hT n hdisj Φ hmeas hint hsupp'
  have hagree : ∀ i, ∀ k ∈ K, ∀ q, Φ (positionMap j hj (n i) (q, k)) =
      (arthurWeight dv (Y (positionMap j hj (n i) (q, k))) : ℂ) *
        orbitFunction H y (f' i) q := by
    intro i k hk q
    induction q using Quotient.inductionOn with
    | h h =>
      simp only [Φ, arthurIntegrand]
      congr 1
      change f ((j h * (n i * k))⁻¹ • x) = f' i (h⁻¹ • y)
      rw [← mul_assoc]
      exact htest i h k hk
  have hK : MeasurableSet (K : Set G) := hKo.measurableSet
  refine ⟨fun i => ?_, ?_⟩
  · refine (hloc i).2.congr ?_
    filter_upwards [quasiMeasurePreserving_snd.ae (ae_restrict_mem hK)] with p hp
    exact hagree i p.2 hp p.1
  · change (lieDiscriminantFactor F x : ℂ) * ∫ q, Φ q ∂dS = _
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hint_eq : (∫ k in (K : Set G), ∫ q, Φ (positionMap j hj (n i) (q, k)) ∂dT ∂dg) =
        ∫ k in (K : Set G), arthurIntegral dT dv (fun q => Y (positionMap j hj (n i) (q, k)))
          (orbitFunction H y (f' i)) ∂dg := by
      refine setIntegral_congr_fun hK fun k hk => ?_
      exact integral_congr_ae (Filter.Eventually.of_forall fun q => hagree i k hk q)
    rw [hint_eq, positionLieIntegral, hc]
    simp only [Complex.real_smul]
    push_cast
    ring

/-- Weighted Lie localization over compact open positions: the proof of
`PositionLieStatement`. -/
theorem positionLie : PositionLieStatement.{s, u, v, l, b, a, w, t} :=
  positionLie_of_positionIntegral positionIntegral

end Langlands.Endoscopy.Weighted
