import Langlands.Representation.RealReductive.CartanCentralLeviOccurrence
import Langlands.Representation.RealReductive.CartanFullLeviLimit
import Langlands.Representation.RealReductive.CartanFullLeviOccurrence

/-! # Zero-Levi Cartan character data from unitary elliptic occurrence -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (P : ParabolicPair R)
  {𝔥 : LieSubalgebra ℝ R.lieAlgebra} (h𝔥 : R.IsThetaStableCartan 𝔥)
  (hSplit : P.splitPart = (𝔥.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
  (hLie : ZeroLeviLieAlgebraStatement.{u, v}) {Φ : Finset (𝔥 →ₗ[ℝ] ℂ)}

local notation "L" => P.leviGroup
local notation "M" => P.zeroLevi
local notation "B" => P.leviCartan 𝔥
local notation "B₀" => P.zeroLeviCartan hLie 𝔥
local notation "S" => P.fullLeviPositiveSystem Φ
local notation "S₀" => P.zeroLeviPositiveSystem hLie h𝔥 hSplit Φ

/-- Elliptic expansion and occurrence on the full Levi give the signed expansion
and nonzero coefficient on the zero Levi. The given Hilbert norm of a limit
witness is assumed unitary on the zero group of the full Levi. -/
theorem exists_zeroLeviCharacterData_of_unitaryFullLeviOccurrence
    (hR : R.IsConnectedRealPoints) (hCentralizer : HullTorusCentralizerStatement.{u, v})
    (hΦ : R.IsCartanPositiveSystem 𝔥 Φ)
    (hExpansion : DiscreteSeriesCartanExpansionStatement.{u, v, w} L)
    (μ : Measure (L).zeroGroup) (hμ : μ.IsHaarMeasure)
    (ψ : (M).rhoCover B₀ S₀ →* ℂˣ) (hψ : (M).IsGenuineRhoCoverCharacter B₀ S₀ ψ)
    (hNo : ¬ (M).HasNegativeImaginaryStabilizer B₀ S₀ ψ)
    (hOccurrence : ∀ hConn : (L).IsConnectedRealPoints,
      ∀ η : (L).rhoCover B S →* ℂˣ, (L).IsGenuineRhoCoverCharacter B S η →
        ¬ (L).HasNegativeImaginaryStabilizer B S η →
        (L).HasUnitaryRhoCoverCoefficient.{u, v, w}
          (connectedRealPointsInnerType A P.leviSubgroup L hConn) B S μ η) :
    P.HasZeroLeviCharacterData.{u, v, w} h𝔥 hSplit hLie ψ := by
  refine P.exists_zeroLeviCharacterData_of_fullLevi h𝔥 hSplit hLie hR hCentralizer hΦ
    hExpansion μ hμ ψ hψ hNo ?_
  intro hInner η hη hNo'
  obtain ⟨π, χ, Θ, hπ, hΘ, hCoeff⟩ :=
    hOccurrence (P.leviGroup_isConnectedRealPoints hCentralizer hR) η hη hNo'
  exact ⟨π, χ, Θ, hπ.imp id (fun ⟨hLim, hU⟩ =>
    ⟨hLim, P.isNondegenerateLimit_restrictToZeroLevi hInner hLim, hU⟩), hΘ, hCoeff⟩

end Langlands.RealReductive.ParabolicPair
