import Langlands.Representation.RealReductive.CartanFourierUniqueness
import Langlands.Representation.RealReductive.RhoCoverCompactCharacters
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-! # Fourier uniqueness on a ρ-cover -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open MeasureTheory MeasureTheory.Measure

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- Fourier uniqueness for continuous integrable functions on the ρ-cover of a
θ-stable Cartan subgroup. -/
theorem eq_zero_of_rhoCover_fourier (hR : R.IsConnectedRealPoints)
    (h𝔥 : R.IsThetaStableCartan 𝔥) (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))
    (F : R.rhoCover 𝔥 Φ → ℂ) (hF : Continuous F)
    (hcoeff : letI : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
      letI : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
      ∀ (μ : Measure (R.rhoCover 𝔥 Φ)) [μ.IsHaarMeasure],
        Integrable F μ ∧
        ∀ η : PontryaginDual (R.rhoCover 𝔥 Φ),
          (∫ x, F x * (((η x)⁻¹ : Circle) : ℂ) ∂μ) = 0) : F = 0 := by
  let := cartanSubgroupCommGroup hR h𝔥.1
  let : MeasurableSpace (R.rhoCover 𝔥 Φ) := borel _
  let : BorelSpace (R.rhoCover 𝔥 Φ) := ⟨rfl⟩
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology (R.cartanSubgroup 𝔥) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (R.rhoCover 𝔥 Φ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology (R.rhoCoverCompactPart 𝔥 Φ) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let : CompactSpace (R.rhoCoverCompactPart 𝔥 Φ) := compactSpace_rhoCoverCompactPart Φ
  obtain ⟨e⟩ := exists_rhoCoverProduct hR h𝔥 Φ
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace (R.cartanSubgroup 𝔥) := (R.isClosed_cartanSubgroup 𝔥).locallyCompactSpace
  have hclosed : IsClosed (R.rhoCover 𝔥 Φ : Set (R.cartanSubgroup 𝔥 × ℂˣ)) :=
    isClosed_eq (continuous_snd.pow 2) ((continuous_rhoSquareCharacter Φ).comp continuous_fst)
  let : LocallyCompactSpace (R.rhoCover 𝔥 Φ) := hclosed.locallyCompactSpace
  obtain ⟨hInt, hZero⟩ := hcoeff (haar : Measure (R.rhoCover 𝔥 Φ))
  exact cartanFourierUniqueness.{v, v} _ _ _ e
    (rhoCoverCompactPart_characters_separate hR h𝔥.1 Φ) haar F hF hInt hZero

end Langlands.RealReductive.RealReductiveGroup
