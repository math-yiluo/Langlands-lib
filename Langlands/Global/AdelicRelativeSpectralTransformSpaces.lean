import Langlands.Global.AdelicSpectralTransformSpaces
import Langlands.Global.AdelicParabolicSpectrum
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.AdelicCharacterParameterPullback

/-! # The Hilbert spaces of the spectral transform on `[G]`

Getz–Hahn §10.5 (10.22)–(10.24): the spaces of the spectral transform on
`[G] = A_G G(F) \ G(𝔸)`, whose parameters lie in `i(𝔞_M^G)^*` instead of Arthur's `i𝔞_P^*`.
Coordinates `eG` on `𝔞_G^* = X^*(G) ⊗ ℝ` in which the Haar measure of `A_G` is `κ` times
Lebesgue measure (`IsSplitCentreChart`); coordinates `er` on `(𝔞_M^G)^*` and `e` on `𝔞_P^*`
compatible with `eG` (`IsRelativeParameterChart`); the Hilbert space of families `(F_i)_i` of
square-integrable `H_{P i}`-valued functions on `i(𝔞_{M i}^G)^*` with the weighted norm
`∑ i, n_i⁻¹ ∫ ‖F_i(λ)‖² dλ`, `dλ = κ • spectralMeasure`; its subspace of families with
`F_{i'}(wλ) = M(w, λ) F_i(λ)`; and its smooth compactly supported families. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.AdelicGroupPoints

open Langlands.GroupScheme Langlands.Automorphic.GroupSchemeFunctions
  Langlands.Analysis.Meromorphic

section Charts

variable {F : Type} [Field F] [NumberField F] {G P : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- `κ` is the density of the Haar measure of `A_G` in the chart `eG` of
`𝔞_G^* = X^*(G) ⊗ ℝ`: the map `a ↦ y(a)`, sending `a ∈ A_G` to the coordinates of `H_G(a)` dual
to `eG`, carries the Haar measure `positiveCentreHaarMeasure` of `A_G` (the factor of Mathlib's
Haar measure on `G(𝔸)` in `G(F) \ G(𝔸) = A_G × [G]`) to `κ` times Lebesgue measure. Then
`κ⁻¹ • spectralMeasure` in the coordinates `eG` is the measure on `i𝔞_G^*` dual to the Haar
measure of `A_G`. For `nG ≥ 1` the chart can be rescaled to `κ = 1`; if `A_G` is trivial,
`κ` is the total mass of `positiveCentreHaarMeasure`. -/
def IsSplitCentreChart (hG : IsConnectedReductive G) {nG : ℕ}
    (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G) (κ : ℝ≥0) : Prop :=
  MeasurePreserving
    (fun a : RestrictionSplitCentre.canonicalSubgroup F G =>
      parameterCoordinates F G eG (characterLog F G a.val))
    (RestrictionSplitCentre.positiveCentreHaarMeasure F G hG) ((κ : ℝ≥0∞) • volume)

/-- The coordinates `er` of `(𝔞_M^G)^*` (`relativeParameterSpace p`) and `e` of
`𝔞_P^* = X^*(P) ⊗ ℝ` are adapted to the coordinates `eG` of `𝔞_G^*`: the map
`(y, z) ↦ e⁻¹ (er y + p^* (eG z))`, where `p^*` pulls characters of `G` back to `P`, preserves
Lebesgue measure. So `𝔞_P^* = (𝔞_M^G)^* ⊕ p^*(𝔞_G^*)`, and the measure `spectralMeasure` in the
coordinates `e` is the product of the measures `spectralMeasure` in the coordinates `er` and
`eG`. -/
def IsRelativeParameterChart (p : P ⟶ G) {nG m n : ℕ}
    (eG : (Fin nG → ℝ) ≃ₗ[ℝ] RealCharacterParameter F G)
    (er : (Fin m → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p)
    (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) : Prop :=
  MeasurePreserving
    (fun x : (Fin m → ℝ) × (Fin nG → ℝ) =>
      e.symm ((er x.1 : RealCharacterParameter F P) + realCharacterParameterPullback p (eG x.2)))
    volume volume

end Charts

/-- For a measure-preserving map `τ` of coordinate spaces and `c ≠ 0`, the preimage under `τ` of
a null set for `c • spectralMeasure m'` is null for `spectralMeasure m`. -/
theorem tendsto_ae_smul_spectralMeasure {m m' : ℕ} {τ : (Fin m → ℝ) → (Fin m' → ℝ)}
    (hτ : MeasurePreserving τ volume volume) {c : ℝ≥0∞} (hc : c ≠ 0) :
    Filter.Tendsto τ (ae (spectralMeasure m)) (ae (c • spectralMeasure m')) := by
  rw [ae_spectralMeasure_eq, ae_smul_spectralMeasure_eq _ hc]
  exact hτ.quasiMeasurePreserving.tendsto_ae

/-- The null sets of `spectralMeasure m` are those of `c • spectralMeasure m` for `c ≠ 0`. -/
theorem ae_spectralMeasure_le_smul (m : ℕ) {c : ℝ≥0∞} (hc : c ≠ 0) :
    ae (spectralMeasure m) ≤ ae (c • spectralMeasure m) := by
  rw [ae_spectralMeasure_eq, ae_smul_spectralMeasure_eq _ hc]

section Families

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {I : Type} [Fintype I] {P M U : I → GroupScheme (Spec (CommRingCat.of F))}
  [∀ i, IsAffine (P i).X.left] [∀ i, LocallyOfFiniteType (P i).X.hom]
  [∀ i, IsAffine (M i).X.left] [∀ i, LocallyOfFiniteType (M i).X.hom]
  [∀ i, IsAffine (U i).X.left]
  {p : ∀ i, P i ⟶ G} [∀ i, IsClosedImmersion (p i).hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)}

/-- The Hilbert space of families `(F_i)_{i ∈ I}` of square-integrable functions
`F_i : i(𝔞_{M i}^G)^* → H_{P i}`, in coordinates `ℝ^{m i}` of `(𝔞_{M i}^G)^*` with the measure
`dλ = κ • spectralMeasure (m i)`, and with the norm `‖F‖² = ∑ i, (nP i)⁻¹ ∫ ‖F_i(λ)‖² dλ`
(Getz–Hahn (10.22)). `H_{P i}` is `inducedHilbertSpace`, defined with the coordinates `e i`
of `𝔞_{P i}^*` and the weight `β i`. For `κ = 0` every measure is zero and the space is `0`.
In the intended use `κ`, a Haar density, is positive, `nP i` (a Weyl count containing the
identity) is positive, and the Weyl-compatible submodule takes `κ ≠ 0`. -/
abbrev relativeSpectralFamilySpace (hK : ∀ i, IsIwasawaCompact (p i) K) {N d : ℕ}
    (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : ∀ i, U i ⟶ P i)
    (l : ∀ i, M i ⟶ P i) (μM : ∀ i, Measure (AdelicGroupPoints F (M i))) (n : I → ℕ)
    (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i))
    (β : ∀ i, (Fin (n i) → ℝ) → ℝ) (m : I → ℕ) (nP : I → ℕ) (κ : ℝ≥0) :=
  PiLp 2 fun i =>
    Lp (inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i)
      (e i) (β i)) 2 ((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i))

variable (hK : ∀ i, IsIwasawaCompact (p i) K) {N d : ℕ}
  (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth) (iU : ∀ i, U i ⟶ P i)
  (l : ∀ i, M i ⟶ P i) (μM : ∀ i, Measure (AdelicGroupPoints F (M i))) (n : I → ℕ)
  (e : ∀ i, (Fin (n i) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (P i))
  (β : ∀ i, (Fin (n i) → ℝ) → ℝ) (m : I → ℕ) (nP : I → ℕ) (κ : ℝ≥0)

/-- `Φ` is a smooth compactly supported family on the relative parameters with values in a
finite-dimensional space of `K`-finite vectors: `Φ_i(y)` is the class of the restriction of
`F_i(y) = ∑ j, c i j y • v i j`, with `v i j ∈ A^2_{P i}` and `c i j` smooth and compactly
supported on `ℝ^{m i}`, for almost every `y` for the measure `((nP i)⁻¹ * κ) • spectralMeasure`
of the `i`-th factor (so the condition depends only on the class `Φ`). -/
def IsRelativeSmoothCompactFamily (k : I → ℕ) (v : ∀ i, Fin (k i) → AdelicGroupPoints F G → ℂ)
    (c : ∀ i, Fin (k i) → (Fin (m i) → ℝ) → ℂ)
    (Φ : relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) : Prop :=
  (∀ i j,
    IsSquareIntegrableInducedForm K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i)
      (v i j)) ∧
  (∀ i j, ContDiff ℝ (⊤ : ℕ∞) (c i j) ∧ HasCompactSupport (c i j)) ∧
  ∀ i, ∀ᵐ y ∂((((nP i : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞)) • spectralMeasure (m i)),
    ⇑(Φ i y : Lp ℂ 2 (inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)))
      =ᵐ[inducedL2Measure K (hK i).isCompact (l i) (μM i) (e i) (β i)]
      inducedRestriction K (p i) (l i) (fun g => ∑ j, c i j y * v i j g)

set_option synthInstance.maxHeartbeats 400000 in
/-- The Weyl-compatible families on the relative parameters (Getz–Hahn (10.22)): the families
`Φ` in `relativeSpectralFamilySpace` with `Φ_{i'}(τ i i' t y) = M(w, λ) Φ_i(y)` for almost every
`y` and every index `t` of `T i i'`. Here `λ = i er_i(y)` is read in the coordinates `e i` of
`𝔞_{P i}^*`, where the operators `Mop i i' t x` are given, and `τ i i' t` is the coordinate
form of `λ ↦ wλ` on the relative parameters, assumed to preserve Lebesgue measure, and
`κ ≠ 0`. -/
def relativeSymmetricFamilySpace (hκ : κ ≠ 0) (T : I → I → Type)
    (er : ∀ i, (Fin (m i) → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (p i))
    (τ : ∀ i i', T i i' → (Fin (m i) → ℝ) → (Fin (m i') → ℝ))
    (hτ : ∀ i i' t, MeasurePreserving (τ i i' t) volume volume)
    (Mop : ∀ i i', T i i' → (Fin (n i) → ℝ) →
      inducedHilbertSpace K (hK i).isCompact rho hsmooth hcalc (p i) (iU i) (l i) (μM i) (e i)
          (β i) →L[ℂ]
        inducedHilbertSpace K (hK i').isCompact rho hsmooth hcalc (p i') (iU i') (l i')
          (μM i') (e i') (β i')) :
    Submodule ℂ (relativeSpectralFamilySpace hK rho hsmooth hcalc iU l μM n e β m nP κ) where
  carrier := {Φ | ∀ i i' t, ∀ᵐ y ∂(spectralMeasure (m i)),
    Φ i' (τ i i' t y) =
      Mop i i' t ((e i).symm (er i y : RealCharacterParameter F (P i))) (Φ i y)}
  zero_mem' := by
    intro i i' t
    have hc : ∀ j, ((nP j : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞) ≠ 0 := fun j =>
      mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
        (ENNReal.coe_ne_zero.2 hκ)
    exact ae_intertwined_zero
      (A := fun y => Mop i i' t ((e i).symm (er i y : RealCharacterParameter F (P i))))
      (tendsto_ae_smul_spectralMeasure (hτ i i' t) (hc i'))
      (ae_spectralMeasure_le_smul (m i) (hc i))
  add_mem' := by
    intro Φ Ψ hΦ hΨ i i' t
    have hc : ∀ j, ((nP j : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞) ≠ 0 := fun j =>
      mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
        (ENNReal.coe_ne_zero.2 hκ)
    exact ae_intertwined_add (tendsto_ae_smul_spectralMeasure (hτ i i' t) (hc i'))
      (ae_spectralMeasure_le_smul (m i) (hc i)) (Φ i) (Ψ i) (Φ i') (Ψ i') (hΦ i i' t)
      (hΨ i i' t)
  smul_mem' := by
    intro a Φ hΦ i i' t
    have hc : ∀ j, ((nP j : ℝ≥0∞))⁻¹ * (κ : ℝ≥0∞) ≠ 0 := fun j =>
      mul_ne_zero (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
        (ENNReal.coe_ne_zero.2 hκ)
    exact ae_intertwined_smul (tendsto_ae_smul_spectralMeasure (hτ i i' t) (hc i'))
      (ae_spectralMeasure_le_smul (m i) (hc i)) a (Φ i) (Φ i') (hΦ i i' t)

end Families

end Langlands.Global.AdelicGroupPoints
