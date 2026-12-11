import Langlands.Representation.RealReductive.CartanFullLeviCoefficients
import Langlands.Representation.RealReductive.CartanFullLeviRegularCharacter
import Langlands.Representation.RealReductive.DiscreteSeriesCartanCharacterReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCartanExpansionReductionStatement
import Langlands.Representation.RealReductive.DiscreteSeriesCartanOccurrenceRankOneStatement
import Langlands.Representation.RealReductive.LeviCompactRoots
import Langlands.Representation.RealReductive.LeviSplitRank
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesInducingCharacter

/-! # Transport of Cartan occurrence from the full Levi to the zero Levi -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hLie : ZeroLeviLieAlgebraStatement.{u, v}) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "L" => P.leviGroup
local notation "M" => P.zeroLevi
local notation "B" => P.leviCartan 𝔥
local notation "B₀" => P.zeroLeviCartan hLie 𝔥
local notation "S" => P.fullLeviPositiveSystem Φ
local notation "S₀" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ
local notation "E" => P.leviCartanCoverEquiv h𝔥 hSplit hLie Φ

/-- Occurrence of `ψ` in the compact-Cartan character numerator of the zero Levi,
together with the signed Weyl expansion of that numerator. -/
def HasZeroLeviCharacterData (ψ : (M).rhoCover B₀ S₀ →* ℂˣ) : Prop :=
  ∃ (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (μM : Measure (M).zeroGroup)
    (χM : (M).splitComponent →* ℂˣ) (Θδ : (M).zeroGroup → ℂ),
    ((M).IsIrreducibleDiscreteSeries δ ∨ ((M).IsNondegenerateLimit δ ∧ δ.IsUnitary)) ∧
    μM.IsHaarMeasure ∧ Continuous χM ∧ HasSplitCharacter M δ χM⁻¹ ∧
    IsRegularCharacterFunction δ χM μM Θδ ∧
    (∃ b : ℂ, b ≠ 0 ∧ (M).IsRhoCoverCoefficient B₀ S₀ Θδ ψ b) ∧
    ∃ (ψ₀ : (M).rhoCover B₀ S₀ →* ℂˣ) (c : ℂ),
      (M).IsGenuineRhoCoverCharacter B₀ S₀ ψ₀ ∧
      (M).IsWeylAlternatingExpansion B₀ S₀ Θδ ψ₀ c

/-- Elliptic occurrence on `MA` gives compact Cartan occurrence on `M`.
In the limit branch the witness is unitary on the zero group of `MA` and
its restriction has nondegenerate limit data on `M`. -/
theorem exists_zeroLeviCharacterData_of_fullLevi (hR : R.IsConnectedRealPoints)
    (hCentralizer : HullTorusCentralizerStatement.{u, v})
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hExpansion : DiscreteSeriesCartanExpansionStatement.{u, v, w} L)
    (μ : Measure (L).zeroGroup) (hμ : μ.IsHaarMeasure)
    (ψ : (M).rhoCover B₀ S₀ →* ℂˣ)
    (hψ : (M).IsGenuineRhoCoverCharacter B₀ S₀ ψ)
    (hNoNeg : ¬ (M).HasNegativeImaginaryStabilizer B₀ S₀ ψ)
    (hOccurrence :
      let hL := connectedRealPointsInnerType 𝔸 P.leviSubgroup L
        (P.leviGroup_isConnectedRealPoints hCentralizer hR)
      let η := ψ.comp (E).toMulEquiv.toMonoidHom
      (L).IsGenuineRhoCoverCharacter B S η →
      ¬ (L).HasNegativeImaginaryStabilizer B S η →
      ∃ (π : HilbertRepresentation.{v, w} P.leviSubgroup) (χ : (L).splitComponent →* ℂˣ)
        (Θ : (L).zeroGroup → ℂ),
        ((L).IsDiscreteSeriesModuloSplit μ χ π ∨
          ((L).IsNondegenerateLimitModuloSplit hL χ π ∧
            (M).IsNondegenerateLimit (π.restrictToZeroLevi P) ∧ IsUnitaryOnZeroGroup L π)) ∧
        IsRegularCharacterFunction π χ μ Θ ∧
        ∃ b : ℂ, b ≠ 0 ∧ (L).IsRhoCoverCoefficient B S Θ η b) :
    P.HasZeroLeviCharacterData.{u, v, w} h𝔥 hSplit hLie ψ := by
  have hconn := P.leviGroup_isConnectedRealPoints hCentralizer hR
  let hL := connectedRealPointsInnerType 𝔸 P.leviSubgroup L hconn
  let hM := P.zeroLevi_isInnerType_of_leviGroup hL
  let hI := connectedRealPointsInnerType 𝔸 G R hR
  have hη := P.isGenuineRhoCoverCharacter_comp_leviCartanCoverEquiv h𝔥 hSplit hLie Φ ψ hψ
  have hNoNeg' := fun h =>
    hNoNeg (P.hasNegativeImaginaryStabilizer_zeroLevi_of_fullLevi
      h𝔥 hSplit hLie hL hM hI hΦ ψ h)
  obtain ⟨π, χ, Θ, hπ, hΘ, b, hb, hCoeff⟩ := hOccurrence hη hNoNeg'
  have hπ' : (L).IsDiscreteSeriesModuloSplit μ χ π ∨ (L).IsNondegenerateLimitModuloSplit hL χ π :=
    hπ.imp id And.left
  have hχ : Continuous χ := hπ'.elim (fun h => h.2.2.1) And.left
  obtain ⟨η₀, c, hη₀, hExp⟩ := hExpansion hconn B (P.leviCartan_isElliptic h𝔥 hSplit) S
    (P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit hLie hΦ) μ hμ π χ Θ hπ' hΘ
  let δ := π.restrictToZeroLevi P
  have hδ : (M).IsIrreducibleDiscreteSeries δ ∨ ((M).IsNondegenerateLimit δ ∧ δ.IsUnitary) :=
    hπ.imp (P.isIrreducibleDiscreteSeries_restrictToZeroLevi π hL hμ)
      (fun h => ⟨h.2.1, P.isUnitary_restrictToZeroLevi_of_isUnitaryOnZeroGroup π h.2.2⟩)
  let : μ.IsHaarMeasure := hμ
  refine ⟨δ, μ.map P.leviZeroSliceEquiv, 1, Θ ∘ P.leviZeroSliceEquiv.symm, hδ,
    P.leviZeroSliceEquiv.isHaarMeasure_map μ, continuous_const, ?_,
    P.isRegularCharacterFunction_restrictToZeroLevi hL π hχ hΘ,
    ⟨b, hb, P.isRhoCoverCoefficient_zeroLevi_of_fullLevi h𝔥 hSplit hLie Θ ψ b hCoeff⟩,
    η₀.comp (E).symm.toMulEquiv.toMonoidHom, c,
    P.isGenuineRhoCoverCharacter_comp_leviCartanCoverEquiv_symm h𝔥 hSplit hLie Φ η₀ hη₀,
    P.isWeylAlternatingExpansion_zeroLevi_of_fullLevi h𝔥 hSplit hLie hL hM hI hΦ Θ η₀ c hExp⟩
  intro a x
  simpa only [MonoidHom.inv_apply, MonoidHom.one_apply, inv_one] using
    P.hasSplitCharacter_zeroLevi δ a x

/-- For a noncentral parabolic in split rank at most one, the rank-one
elliptic character theorems give the required zero-Levi character data. -/
theorem hasZeroLeviCharacterData_of_noncentral_splitRankAtMostOne
    (hR : R.IsConnectedRealPoints) (hRank : R.HasSplitRankAtMostOne)
    (hP : R.lieSplitComponent < P.splitLiePart.toSubmodule)
    (hCentralizer : HullTorusCentralizerStatement.{u, v})
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hExpansion : DiscreteSeriesCartanExpansionRankOneStatement.{u, v, w} L)
    (hOccurrence : DiscreteSeriesCartanOccurrenceRankOneStatement.{u, v, w} L)
    (μ : Measure (L).zeroGroup) (hμ : μ.IsHaarMeasure)
    (ψ : (M).rhoCover B₀ S₀ →* ℂˣ)
    (hψ : (M).IsGenuineRhoCoverCharacter B₀ S₀ ψ)
    (hNo : ¬ (M).HasNegativeImaginaryStabilizer B₀ S₀ ψ) :
    P.HasZeroLeviCharacterData.{u, v, w} h𝔥 hSplit hLie ψ := by
  have hRankL := P.leviGroup_hasSplitRankAtMostOne hRank
  refine P.exists_zeroLeviCharacterData_of_fullLevi h𝔥 hSplit hLie hR hCentralizer hΦ
    (hExpansion hRankL) μ hμ ψ hψ hNo ?_
  intro hInner η hη hNo'
  have hconn := P.leviGroup_isConnectedRealPoints hCentralizer hR
  have hB := P.leviCartan_isElliptic h𝔥 hSplit
  have hS := P.fullLeviPositiveSystem_isCartanPositiveSystem h𝔥 hSplit hLie hΦ
  obtain ⟨π, χ, Θ, _, hΘ, hCoeff, hReg, _⟩ :=
    hOccurrence hRankL hconn B hB S hS μ hμ η hη hNo'
  exact ⟨π, χ, Θ, Or.inl (hReg
    (P.exists_regularRhoCoverDifferential_of_noncentral_splitRankAtMostOne
      hRank hP hconn hB hS hη hNo')), hΘ, hCoeff⟩

end Langlands.RealReductive.ParabolicPair
