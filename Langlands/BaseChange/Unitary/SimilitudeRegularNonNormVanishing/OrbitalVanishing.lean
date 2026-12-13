import Langlands.BaseChange.Unitary.SimilitudeEllipticNormCriterionProof
import Langlands.BaseChange.Unitary.SimilitudeRegularNonNormVanishing.SatakeTwist

/-! # Vanishing of regular elliptic stable sums off the norms -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Shimura Langlands.Shimura.KottwitzLocal
  Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Stable conjugacy preserves both cocentre coordinates. -/
theorem cocentreProjection_eq_of_isStablyConjugate {γ x : C.G}
    (h : C.IsStablyConjugate γ x) : C.cocentreProjection γ = C.cocentreProjection x := by
  obtain ⟨hν, b, hb⟩ := h
  apply Subtype.ext
  refine Prod.ext ?_ hν
  let d : C.H →* C.Mˣ := GeneralLinear.determinant.comp
    (Units.map C.unitary.matrixCoordinates.symm.toMonoidHom)
  have hd := congrArg d hb
  change d (b * C.matrixUnit γ * b⁻¹) = d (C.matrixUnit x) at hd
  change d (C.matrixUnit γ) = d (C.matrixUnit x)
  rw [map_mul, map_mul, map_inv, mul_comm (d b) (d (C.matrixUnit γ)), mul_assoc,
    mul_inv_cancel, mul_one] at hd
  exact hd

end SimilitudeModel

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

/-- The off-norm vanishing implication of the elliptic norm criterion and the
singleton instance of product Satake injectivity. -/
theorem unramifiedSimilitudeRegularNonNormVanishing_of_productSatakeInjectivity
    (hSatake : ProductSatakeInjectivity D.singletonSatakeChart) :
    UnramifiedSimilitudeRegularNonNormVanishing D := by
  refine ⟨fun χ hχ p hp => hχ p (D.isCocentreNorm_of_integral hp), ?_⟩
  intro f φ hfφ
  have hfix := D.normTrivialCharacter_mul_of_isNormPair hSatake hfφ
  refine ⟨hfix, ?_⟩
  intro γ hγ hell hN
  have hp : ¬ D.IsCocentreNorm (D.base.cocentreProjection γ) :=
    fun h => hN ((unramifiedSimilitudeEllipticNormCriterion D γ hγ hell).mpr h)
  obtain ⟨χ, hχ, hχγ⟩ := D.exists_normTrivialCharacter_ne_one hp
  refine ⟨⟨χ, hχ, hχγ⟩, ?_⟩
  intro r μ hμ h o ho
  have hvanish (x : D.base.G) (hx : D.base.cocentreProjection x = D.base.cocentreProjection γ) :
      f x = 0 := by
    have he := hfix χ hχ x
    rw [hx, ← sub_eq_zero, ← sub_one_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (fun hn => hχγ (Units.ext (sub_eq_zero.mp hn)))
  have hOrb (i : Fin r.count) :
      twistedOrbitFunction (MonoidHom.id D.base.G) (r.rep i : D.base.G) (f : D.base.G → ℂ) = 0 := by
    funext q
    refine Quotient.inductionOn q (fun g => ?_)
    simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, Pi.zero_apply]
    apply hvanish
    have hs := D.base.cocentreProjection_eq_of_isStablyConjugate (r.rep i).property
    rw [map_mul, map_mul, map_inv, ← hs]
    rw [mul_comm (D.base.cocentreProjection g)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
  constructor
  · intro i
    rw [hOrb i]
    exact integrable_zero _ _ _
  · unfold ConjugacyRepresentatives.signedOrbitalIntegral twistedOrbitalIntegral
    simp only [hOrb, Pi.zero_apply, integral_zero, mul_zero, Finset.sum_const_zero]

end Langlands.BaseChange.Unitary
