import Langlands.Representation.RealReductive.CartanCentralLeviCoefficients
import Langlands.Representation.RealReductive.CartanCentralLeviLimit
import Langlands.Representation.RealReductive.CartanCentralLeviRepresentation
import Langlands.Representation.RealReductive.CartanFullLeviOccurrence

/-! # Elliptic character occurrence for parabolics with central split part -/

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped Langlands.RealReductive

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

/-- A nonzero cover coefficient witnessed by a discrete series or by a nondegenerate
limit modulo the split component. The given Hilbert norm of a limit witness is
unitary on the zero group. -/
def RealReductiveGroup.HasUnitaryRhoCoverCoefficient (R : RealReductiveGroup 𝔸 G)
    (hI : R.IsInnerType) (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (Φ : Finset (𝔥 →ₗ[ℝ] ℂ))
    (μ : Measure R.zeroGroup) (η : R.rhoCover 𝔥 Φ →* ℂˣ) : Prop :=
  ∃ (π : HilbertRepresentation.{v, w} G) (χ : R.splitComponent →* ℂˣ) (Θ : R.zeroGroup → ℂ),
    (R.IsDiscreteSeriesModuloSplit μ χ π ∨
      (R.IsNondegenerateLimitModuloSplit hI χ π ∧ IsUnitaryOnZeroGroup R π)) ∧
    IsRegularCharacterFunction π χ μ Θ ∧ ∃ b : ℂ, b ≠ 0 ∧ R.IsRhoCoverCoefficient 𝔥 Φ Θ η b

namespace ParabolicPair

variable (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hLie : ZeroLeviLieAlgebraStatement.{u, v}) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "M" => P.zeroLevi
local notation "𝔟" => P.zeroLeviCartan hLie 𝔥
local notation "Ψ" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ

/-- Elliptic occurrence on the ambient group gives the compact Cartan character data of a
central parabolic. The limit witness is required to be unitary on the ambient zero group. -/
theorem exists_zeroLeviCharacterData_of_centralLevi (hR : R.IsConnectedRealPoints)
    (hP : P.splitLiePart.toSubmodule = R.lieSplitComponent) (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hM : P.zeroLevi.IsInnerType)
    (hExpansion : DiscreteSeriesCartanExpansionStatement.{u, v, w} R)
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure)
    (ψ : (M).rhoCover 𝔟 Ψ →* ℂˣ) (hψ : (M).IsGenuineRhoCoverCharacter 𝔟 Ψ ψ)
    (hNo : ¬ (M).HasNegativeImaginaryStabilizer 𝔟 Ψ ψ)
    (hOccurrence : ∀ (η : R.rhoCover 𝔥 Φ →* ℂˣ), R.IsGenuineRhoCoverCharacter 𝔥 Φ η →
      ¬ R.HasNegativeImaginaryStabilizer 𝔥 Φ η →
      R.HasUnitaryRhoCoverCoefficient.{u, v, w} (connectedRealPointsInnerType 𝔸 G R hR) 𝔥 Φ μ η) :
    P.HasZeroLeviCharacterData.{u, v, w} h𝔥 hSplit hLie ψ := by
  let hI := connectedRealPointsInnerType 𝔸 G R hR
  have hfull := P.leviSubgroup_eq_top_of_splitLiePart_eq hI hP
  have hEll := P.isEllipticCartan_of_splitLiePart_eq h𝔥 hSplit hP
  let E := P.centralLeviCartanCoverEquiv h𝔥 hSplit hLie hI hEll hΦ
  let η := ψ.comp E.symm.toMulEquiv.toMonoidHom
  have hη := P.isGenuineRhoCoverCharacter_comp_centralLeviCartanCoverEquiv_symm
    h𝔥 hSplit hLie hI hEll hΦ ψ hψ
  have hNo' := fun h => hNo (P.hasNegativeImaginaryStabilizer_zeroLevi_of_centralLevi
    h𝔥 hSplit hLie hI hEll hΦ hfull hM ψ h)
  obtain ⟨π, χ, Θ, hπ, hΘ, b, hb, hCoeff⟩ := hOccurrence η hη hNo'
  have hπ' : R.IsDiscreteSeriesModuloSplit μ χ π ∨ R.IsNondegenerateLimitModuloSplit hI χ π :=
    hπ.imp id And.left
  have hχ : Continuous χ := hπ'.elim (fun h => h.2.2.1) And.left
  obtain ⟨η₀, c, hη₀, hExp⟩ := hExpansion hR 𝔥 hEll Φ hΦ μ hμ π χ Θ hπ' hΘ
  let δ := π.restrict P.zeroLeviSubgroup
  have hδ : (M).IsIrreducibleDiscreteSeries δ ∨ ((M).IsNondegenerateLimit δ ∧ δ.IsUnitary) :=
    hπ.imp (P.isIrreducibleDiscreteSeries_restrict_fullZeroLevi π hfull hI hμ)
      (fun h => ⟨P.isNondegenerateLimit_restrict_of_leviSubgroup_eq_top hfull hI h.1,
        P.isUnitary_restrict_zeroLevi_of_isUnitaryOnZeroGroup π h.2⟩)
  let e := P.fullLeviSliceEquiv hfull
  let : μ.IsHaarMeasure := hμ
  refine ⟨δ, μ.map e, 1, Θ ∘ e.symm, hδ, e.isHaarMeasure_map μ, continuous_const, ?_,
    P.isRegularCharacterFunction_restrict_fullZeroLevi π hfull hI hχ hΘ,
    ⟨b, hb, P.isRhoCoverCoefficient_zeroLevi_of_centralLevi h𝔥 hSplit hLie hI hEll hΦ hfull Θ ψ b hCoeff⟩,
    η₀.comp E.toMulEquiv.toMonoidHom, c,
    P.isGenuineRhoCoverCharacter_comp_centralLeviCartanCoverEquiv h𝔥 hSplit hLie hI hEll hΦ η₀ hη₀,
    P.isWeylAlternatingExpansion_zeroLevi_of_centralLevi h𝔥 hSplit hLie hI hEll hΦ hfull hM Θ η₀ c hExp⟩
  intro a x
  simpa only [MonoidHom.inv_apply, MonoidHom.one_apply, inv_one] using P.hasSplitCharacter_zeroLevi δ a x

end ParabolicPair
end Langlands.RealReductive
