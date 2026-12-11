import Langlands.Representation.RealReductive.CartanFourierCoefficientStatement
import Langlands.Representation.RealReductive.CartanFourierUniquenessStatement
import Langlands.Representation.RealReductive.TemperedCharacterHilbertRealization

/-! # Vanishing of the Fourier coefficients on the ρ-cover -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped Langlands.RealReductive

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- Vanishing of the tempered character pairings forces every coefficient of an
eligible extension to vanish. -/
theorem cartanFourierVanishing
    (hcoeff : CartanFourierCoefficientStatement.{u, v, w} R)
    (hconnected : R.IsConnectedRealPoints) (d : R.IwasawaCoordinates)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (χ : R.splitComponent →* ℂˣ)
    (hχ : Continuous χ)
    (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (h𝔥 : R.IsThetaStableCartan 𝔥)
    (Φ : Finset (𝔥 →ₗ[ℝ] ℂ)) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (μH : Measure (R.cartanSubgroup 𝔥)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (νH : Measure (LeftQuotient (R.cartanSubgroup 𝔥)))
    (hνH : IsCompatible (R.cartanSubgroup 𝔥) μ μH νH)
    (f : R.zeroGroup → ℂ) (hf : R.schwartzSpace d f)
    (hvanish : ∀ (τ : HilbertRepresentation.{v, w} G) (Θ : R.zeroGroup → ℂ),
      τ.IsIrreducible → IsTempered R τ μ → HasSplitCharacter R τ χ⁻¹ →
      IsRegularCharacterFunction (R := R) τ χ μ Θ → (∫ g, f g * Θ g ∂μ) = 0)
    (hhigher : ∀ 𝔥' : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan 𝔥' →
      R.splitRank 𝔥 < R.splitRank 𝔥' →
      ∀ (μH' : Measure (R.cartanSubgroup 𝔥')) [μH'.IsHaarMeasure] [IsMulRightInvariant μH']
        (νH' : Measure (LeftQuotient (R.cartanSubgroup 𝔥'))),
        IsCompatible (R.cartanSubgroup 𝔥') μ μH' νH' →
        ∀ h : R.cartanSubgroup 𝔥', R.weylDiscriminant ((h : R.zeroGroup) : G) ≠ 0 →
          cartanOrbitalIntegral 𝔥' νH' (h : R.zeroGroup) f = 0)
    (F : R.rhoCover 𝔥 Φ → ℂ) (hF : R.IsRhoCoverSmoothOn 𝔥 Φ Set.univ F)
    (hFreg : ∀ x ∈ R.rhoCoverRegularSet 𝔥 Φ, F x = R.invariantIntegral 𝔥 Φ νH f x) :
    letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
    letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
    ∀ (μCover : Measure (R.rhoCover 𝔥 Φ)) [μCover.IsHaarMeasure],
      Integrable F μCover ∧
      ∀ η : PontryaginDual (R.rhoCover 𝔥 Φ),
        (∫ x, F x * (((η x)⁻¹ : Circle) : ℂ) ∂μCover) = 0 := by
  classical
  intro μCover hμCover
  obtain ⟨hintegrable, hcharacters⟩ :=
    (hcoeff hconnected d μ χ hχ).2 𝔥 h𝔥 Φ hΦ μH νH hνH μCover
  refine ⟨hintegrable f F ⟨hf, hhigher, hF, hFreg⟩, ?_⟩
  intro η
  let ηUnits := Circle.toUnits.comp η.toMonoidHom
  have hcast : ∀ x, (((η x)⁻¹ : Circle) : ℂ) = (↑((ηUnits x)⁻¹) : ℂ) := by
    intro x
    exact congrArg (fun z : ℂˣ => (z : ℂ)) (map_inv Circle.toUnits (η x))
  have hηcont : Continuous ηUnits := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact continuous_subtype_val.comp η.continuous
    · simp_rw [← hcast]
      exact continuous_subtype_val.comp η.continuous.inv
  have hηnorm (x : R.rhoCover 𝔥 Φ) : ‖(ηUnits x : ℂ)‖ = 1 :=
    Circle.norm_coe (η x)
  simp only [hcast]
  obtain ⟨heven, hgenuine⟩ := hcharacters ηUnits hηcont hηnorm
  by_cases hg : R.IsGenuineRhoCoverCharacter 𝔥 Φ ηUnits
  · obtain ⟨_, _, ηI, -, -, -, -, -, -, -, -, hnegative, hspectral⟩ := hgenuine hg
    by_cases hn : R.HasNegativeImaginaryStabilizer 𝔥
        (Φ.filter (R.IsImaginaryCartanRoot 𝔥)) ηI
    · exact hnegative hn f F ⟨hf, hhigher, hF, hFreg⟩
    · obtain ⟨_, _, _, _, _, -, -, -, -, -, -, -, -, n, τ, _, Θ, c, -, -, -, hτ, hsum⟩ :=
        hspectral hn
      have hzero (i : Fin n) : (∫ g, f g * Θ i g ∂μ) = 0 := by
        obtain ⟨hirr, htemp, hsplit, hΘ⟩ := hτ i
        obtain ⟨σ, hirr', htemp', hsplit', hΘ'⟩ :=
          exists_temperedRegularCharacter_in_universe (τ i) hirr htemp hsplit hΘ
        exact hvanish σ (Θ i) hirr' htemp' hsplit' hΘ'
      calc
        _ = ∑ i, c i * (∫ g, f g * Θ i g ∂μ) := hsum f F ⟨hf, hhigher, hF, hFreg⟩
        _ = 0 := by simp [hzero]
  · exact heven hg f F ⟨hf, hhigher, hF, hFreg⟩

end Langlands.RealReductive
