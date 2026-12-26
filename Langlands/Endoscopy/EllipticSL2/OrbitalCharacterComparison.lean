import Langlands.Endoscopy.EllipticSL2.CharacterOrbits
import Langlands.Endoscopy.EllipticSL2.RealTateIntegral
import Langlands.Endoscopy.EllipticSL2.TateIntegral

/-! # Character products of the two orbital transfers -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.LocalField Langlands.Correspondence

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
  torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact sl2_secondCountable
attribute [local instance high] torusTopology

open Cover Cover.EndoscopicSL2

set_option maxHeartbeats 1200000

section Comparison

variable {F : Type} [NontriviallyNormedField F] [ProperSpace F] [CharZero F]
  {d : F} [Fact (¬ IsSquare d)] (hl : LocalClasses d)
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d))
  {u : Fˣ} (m : RegularMeasures d u) (f : SL(2, F) → ℂ)
  (v : AbsoluteValue F ℝ) (L : ℂ) (t : Fˣ) (ρ : (Extension d)ˣ →ₜ* ℂˣ)
  (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : Fˣ)
  (D : ∀ z : Torus d, z.val.val.im ≠ 0 → ℂ) (g : Torus d → ℂ)

/-- The orbital equations, their common character product over a regular point,
and the three integrals for the same torus measure. `D` is the κ-orbital integral. -/
def OrbitalCharacterComparison (φ : genuineSpace d) (A : auxiliarySpace ρ.toMonoidHom) : Prop :=
  Transfers f v L t m g ∧ TransfersRoot f v L t m φ ∧
  TransfersAuxiliary f v L t ρ.toMonoidHom χ θ s m A ∧
  ∀ ξ : GenuineCharacter (coverExtension hl).inl,
    (∀ (z : Torus d) (hz : z.val.val.im ≠ 0) (p : auxiliaryPullback d),
      rootProjection d p.val.2 = z →
      auxiliaryCharacterProduct ρ A (characterComparison hl ρ ξ) (QuotientGroup.mk p.val.1) =
        φ.val p.val.2 * (ξ.val p.val.2 : ℂ) ∧
      φ.val p.val.2 * (ξ.val p.val.2 : ℂ) =
        normWeight d (t : F) * (baseFactor v L z * D z hz) * (ξ.val (rootSection d z) : ℂ)) ∧
    ∀ [MeasurableSpace (rootCover d)] [BorelSpace (rootCover d)]
      [MeasurableSpace (auxiliaryQuotient d)] [BorelSpace (auxiliaryQuotient d)],
      Integrable (auxiliaryCharacterProduct ρ A (characterComparison hl ρ ξ))
        (auxiliaryQuotientMeasure dt) ∧
      Integrable (fun p => φ.val p * (ξ.val p : ℂ)) (rootCoverMeasure dt hl) ∧
      (∫ q, auxiliaryCharacterProduct ρ A (characterComparison hl ρ ξ) q
        ∂auxiliaryQuotientMeasure dt) =
        (∫ p, φ.val p * (ξ.val p : ℂ) ∂rootCoverMeasure dt hl) ∧
      (∫ p, φ.val p * (ξ.val p : ℂ) ∂rootCoverMeasure dt hl) =
        characterIntegral dt g ((genuineCharacterEquiv hl).symm ξ)

theorem orbitalCharacterComparison_of_transfers [dt.IsHaarMeasure] (hL : L ^ 2 = normWeight d (-1))
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1)
    (hg : Continuous g) (ht : Transfers f v L t m g)
    (hD : ∀ (z : Torus d) (hz : z.val.val.im ≠ 0),
      g z = normWeight d (t : F) * (baseFactor v L z * D z hz)) :
    OrbitalCharacterComparison hl dt m f v L t ρ χ θ s D g (genuineEquiv hl g)
      (auxiliaryLift ρ.toMonoidHom g) := by
  have hr := (transfersRoot_iff f v L t hl m hL g).mpr ht
  rw [← auxiliaryComparison_lift hl]
  refine ⟨ht, hr, (transfersAuxiliary_iff _ _ _ _ _ _ _ _ _ _ hχ hθ _).mpr hr, ?_⟩
  intro ξ
  constructor
  · intro z hz p hp
    refine ⟨comparison_product hl ρ ξ _ p, ?_⟩
    rw [genuineCharacterProduct_section hl _ ξ, hp, genuineEquiv_apply, rootProjection_section,
      liftSign_section, Units.val_one, mul_one, hD z hz]
  · intro _ _ _ _
    have hc := (genuineEquiv_continuous_iff hl g).mpr hg
    have hA := (auxiliaryComparison_continuous_iff (ρ := ρ.toMonoidHom) hl ρ.continuous _).mpr hc
    refine ⟨integrable_auxiliaryCharacter ρ dt _ _ hA, integrable_genuineCharacter hl dt _ ξ hc,
      integral_characterComparison hl ρ dt _ ξ hc, ?_⟩
    obtain ⟨η, rfl⟩ := (genuineCharacterEquiv hl).surjective ξ
    rw [Equiv.symm_apply_apply]
    exact integral_genuineEquiv hl dt η hg

end Comparison

section Real

open RealSheets

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (a : ℝˣ)
  (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (t : ℝˣ) {u : ℝˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))

include h in
theorem realTransfer_orbitalCharacterComparison (τ : Extension d →ₐ[ℝ] ℂ) (f : groupTests)
    (ρ : (Extension d)ˣ →ₜ* ℂˣ) (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : ℝˣ)
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    OrbitalCharacterComparison (localStatement.2.1 d).1 dt m f.val AbsoluteValue.abs
      (realLambda a) t ρ χ θ s (fun z hz => Geometric.realTateIntegral τ (m z hz) f.val hz hu)
      (realTransfer a μ dt t f).val (realGenuineTransfer a μ dt t f).val
      (realAuxiliaryTransfer a μ dt t (auxiliaryCharacter_smooth ρ) f).val := by
  have ht := (transfers_iff_eq_realTransfer a μ dt t hu h f _).mpr rfl
  exact orbitalCharacterComparison_of_transfers _ _ _ _ _ _ _ _ _ _ _ _ _
    ((realLambda_sq a).trans (weight_neg_one d).symm) hχ hθ
    (test_continuous (coords_continuous d) (realTransfer a μ dt t f)) ht
    ((Geometric.transfers_iff_realTateIntegral τ hu _ _ _ _ _).mp ht)

end Real

section Padic

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p}

private local instance (K : PadicField.{0} p) : TopologicalSpace K.Carrier :=
  K.canonicalTopologicalData.topology
private local instance (K : PadicField.{0} p) : ValuativeRel K.Carrier :=
  K.canonicalTopologicalData.valuativeRel
private local instance (K : PadicField.{0} p) : IsNonarchimedeanLocalField K.Carrier :=
  K.canonicalTopologicalData.localField
private local instance (K : PadicField.{0} p) : CharZero K.Carrier :=
  Algebra.charZero_of_charZero (Padic p) K.Carrier

attribute [local instance] LocalGalois.localNormedField LocalFieldTopology.totallyDisconnectedSpace

private local instance (K : PadicField.{0} p) : ProperSpace K.Carrier :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace K.Carrier

variable [MeasurableSpace (SL(2, F.Carrier))] [BorelSpace (SL(2, F.Carrier))]
  (μ : Measure (SL(2, F.Carrier))) [μ.IsHaarMeasure] {d : F.Carrier} [Fact (¬ IsSquare d)]
  [MeasurableSpace (Torus d)] [BorelSpace (Torus d)] (dt : Measure (Torus d)) [dt.IsHaarMeasure]
  (ψ : NontrivialAdditiveCharacter F) (t : F.Carrierˣ)
  {u : F.Carrierˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))

include h in
theorem padicTransfer_orbitalCharacterComparison {K : Type} [Field K] [Algebra F.Carrier K]
    [IsSepClosure F.Carrier K] [IsAlgClosed K] (τ : Extension d →ₐ[F.Carrier] K)
    (f : SchwartzBruhat (SL(2, F.Carrier))) (ρ : (Extension d)ˣ →ₜ* ℂˣ)
    (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : F.Carrierˣ)
    (hχ : IsChi d χ) (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    OrbitalCharacterComparison (localStatement.1 F.Carrier d).1 dt m f
      (residueNormalizedAbsoluteValue F.Carrier) (padicLambda d ψ) t ρ χ θ s
      (fun z hz => Geometric.tateIntegral τ (m z hz) f hz hu)
      (padicTransfer d ψ μ dt t f) (padicGenuineTransfer μ dt ψ t f).val
      (padicAuxiliaryTransfer μ dt ψ t (ρ := ρ.toMonoidHom) ρ.continuous f).val := by
  have ht := (transfers_iff_eq_padicTransfer ψ μ dt t hu h f _).mpr rfl
  exact orbitalCharacterComparison_of_transfers _ _ _ _ _ _ _ _ _ _ _ _ _
    (padicLambda_sq d ψ) hχ hθ (padicTransfer d ψ μ dt t f).continuous ht
    ((Geometric.transfers_iff_tateIntegral τ hu _ _ _ _ _ _).mp ht)

end Padic

end Langlands.Endoscopy.EllipticSL2
