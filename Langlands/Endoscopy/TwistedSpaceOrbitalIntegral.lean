import Langlands.Endoscopy.TwistedSpaceStatement

/-! # Orbital integrals in a left chart of a twisted space -/

namespace Langlands.Endoscopy.TwistedSpace

open MeasureTheory QuotientIntegration TraceFormula

attribute [local instance high] quotientMeasurableSpace
attribute [local instance] quotientBorelSpace

/-- Pass from intrinsic conjugation to twisted conjugation, transporting both
measures over the identity of the ambient group. -/
theorem orbitalIntegral_chart : OrbitalIntegralStatement := by
  intro G X _ _ _ _ _ _ B h δ a c θ H K
  have hconj (x : G) : B.conj x (c a) = c (x⁻¹ * a * θ x) := by
    have hx : B.right δ x = B.left (θ x) δ :=
      ((B.chart δ).apply_symm_apply (B.right δ x)).symm
    change B.right (B.left x⁻¹ (B.left a δ)) x = B.left (x⁻¹ * a * θ x) δ
    rw [← B.mul_left, B.commute, hx, B.mul_left (x⁻¹ * a)]
  have hHK : H = K := by
    ext x
    change B.conj x (c a) = c a ↔ x⁻¹ * a * θ x = a
    rw [hconj, c.injective.eq_iff]
  have identify (P Q : Subgroup G) (e : P = Q) :
      ∃ (i : P ≃ₜ* Q) (j : LeftQuotient P ≃ₜ LeftQuotient Q),
        (∀ z : P, (i z : G) = z.val) ∧
        (∀ x : G, j (Quotient.mk _ x) = Quotient.mk _ x) := by
    subst Q
    exact ⟨ContinuousMulEquiv.refl _, Homeomorph.refl _, fun _ => rfl, fun _ => rfl⟩
  obtain ⟨i, j, hi, hj⟩ := identify H K hHK
  have horbit (f : X → ℂ) (q : LeftQuotient H) :
      B.orbitFunction (c a) f q = twistedOrbitFunction θ a (f ∘ c) (j q) := by
    induction q using Quotient.inductionOn with
    | h x =>
      rw [hj, twistedOrbitFunction_mk]
      exact congrArg f (hconj x)
  refine ⟨hHK, i, j, hi, hj, horbit, ?_⟩
  intro μ m hm ν hc
  let := isMulRightInvariant_map i m
  constructor
  · have hmap := isCompatible_map_equiv (ContinuousMulEquiv.refl G) H K i hi j hj μ m ν hc
    rw [ContinuousMulEquiv.coe_refl, Measure.map_id] at hmap
    exact hmap
  intro f
  have heq : B.orbitFunction (c a) f = twistedOrbitFunction θ a (f ∘ c) ∘ j :=
    funext (horbit f)
  unfold orbitalIntegral twistedOrbitalIntegral
  rw [heq]
  exact ⟨(integrable_map_equiv j.toMeasurableEquiv _).symm,
    (integral_map_equiv j.toMeasurableEquiv _).symm⟩

end Langlands.Endoscopy.TwistedSpace
