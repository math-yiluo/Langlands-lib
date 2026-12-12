import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCentreDiscreteSeriesRealization
import Langlands.Representation.RealReductive.ConnectedInnerType
import Langlands.Representation.RealReductive.DiscreteSeriesFullSliceCartanFormula
import Langlands.Representation.RealReductive.DiscreteSeriesParameterCentreAction

/-! # Discrete-series exhaustion through a compact central product -/

noncomputable section

open MeasureTheory

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every irreducible discrete series at a given Haar measure has a regular
Harish-Chandra parameter on the given compact Cartan subalgebra. -/
def RealReductiveGroup.HasDiscreteSeriesParameterExhaustion (R : RealReductiveGroup A G)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) (μ : Measure R.zeroGroup) : Prop :=
  ∀ π : HilbertRepresentation.{v, w} G, π.IsIrreducible → IsDiscreteSeries R π μ →
    ∃ lam : 𝔱 →ₗ[ℝ] ℂ, R.IsDiscreteSeriesOfParameter 𝔱 lam μ π

namespace CompactCentreDerivedProduct.CartanData

variable {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace P.derivedGroup.zeroGroup] [BorelSpace P.derivedGroup.zeroGroup]
  [MeasurableSpace (centreIdentityComponent G)] [BorelSpace (centreIdentityComponent G)]

local notation "D" => P.derivedGroup
local notation "B" => P.derivedGroup.compactCartanSubgroup C.cartan
local notation "T" => centreIdentityComponent G

set_option maxHeartbeats 800000 in
/-- Exhaustion on the derived group transfers across a compact central product.
The actual central torus action determines the central part of the lifted parameter. -/
theorem hasDiscreteSeriesParameterExhaustion_of_derived
    (h𝔱 : R.IsCompactCartan 𝔱) {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
    {ν : Measure (D).zeroGroup} [ν.IsHaarMeasure] {τ : Measure T}
    [τ.IsHaarMeasure] [IsProbabilityMeasure τ]
    (hμ : (ν.prod τ).map P.zeroGroupMultiplication = μ)
    (hExhaustion : (D).HasDiscreteSeriesParameterExhaustion.{u, v, w} C.cartan ν) :
    R.HasDiscreteSeriesParameterExhaustion.{u, v, w} 𝔱 μ := by
  intro π hirr hπ
  obtain ⟨χ, hχ, hact⟩ := exists_torus_character (P := P) hirr hπ
  let σ := π.restrict (commutator G)
  obtain ⟨lam, hlam⟩ := hExhaustion σ (P.isIrreducible_restrict hact hirr)
    (P.isDiscreteSeries_restrict hμ hact hπ hirr)
  let : ConnectedSpace (commutator G) := P.derived_connected
  have hExp := compactCartanExponential D
  have hZ := (D).center_le_compactCartanSubgroup C.cartan
  obtain ⟨ξ, hξcont, hξ, hcentral⟩ := discreteSeriesParameterCentreAction D
    P.derived_zeroGroup (D).isInnerType_of_connectedSpace hExp hZ hlam
  have hOverlap (d : B) (z : T) (hdz : ((d : commutator G) : G) = (z : G)) :
      (d : commutator G) ∈ Subgroup.center (commutator G) :=
    Subgroup.mem_center_iff.mpr fun x =>
      Subtype.ext (by
        change (x : G) * (d : G) = (d : G) * (x : G)
        rw [hdz]
        exact Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center z.property) x)
  have hAgree (d : B) (z : T) (hdz : ((d : commutator G) : G) = (z : G)) : ξ d = χ z := by
    let : Nontrivial π.Space := hirr.1
    obtain ⟨x, hx⟩ := exists_ne (0 : π.Space)
    have h := hcentral ⟨d, hOverlap d z hdz⟩ x
    change π.action ((d : commutator G) : G) x = (ξ d : ℂ) • x at h
    rw [hdz, hact] at h
    exact Units.ext (smul_left_injective ℂ hx h.symm)
  obtain ⟨η, hη, hHC, hReg, _⟩ :=
    compactCentreDiscreteSeriesParameterLift (compactCartanCharacterData R) P 𝔱 h𝔱 C
      lam hlam.2.2.1 ξ hξcont hξ χ hχ hAgree
  obtain ⟨_, _, hRegD, _, _, _, χD, ΘD, hΘD, hFormulaD⟩ := hlam
  have hχD : χD = 1 := splitCharacter_eq_one P.derived_lieSplitComponent χD
  subst χD
  obtain ⟨Θ, hΘ, hProd⟩ := P.exists_regularCharacterFunction_of_restrict hμ hΘD hχ hact
  refine ⟨C.extendCartanForm lam η, h𝔱, hHC, hReg, inferInstance, hirr, hπ, 1, Θ, hΘ, ?_⟩
  apply C.isDiscreteSeriesCharacterFormula_of_extension hχ hη hFormulaD _ hProd
  intro n hn ξw hξw d z hd
  rw [← hAgree d z hd]
  exact compactCartanWeylCharacterCentre D hExp C.cartan C.cartan_compact lam hRegD
    n hn ξ ξw hξ hξw d (hOverlap d z hd)

end CompactCentreDerivedProduct.CartanData

namespace RealReductiveGroup

/-- On a group with trivial split Lie algebra, exhaustion gives the compact Cartan
formulas for the trivial split character. -/
theorem hasDiscreteSeriesCompactCartanCharacterFormulas_of_exhaustion
    (R : RealReductiveGroup A G) [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {μ : Measure R.zeroGroup}
    (hSplit : R.lieSplitComponent = ⊥)
    (hExhaustion : R.HasDiscreteSeriesParameterExhaustion.{u, v, w} 𝔱 μ) :
    R.HasDiscreteSeriesCompactCartanCharacterFormulas.{u, v, w} 𝔱 μ := by
  intro π hirr hπ
  obtain ⟨lam, h𝔱, _, hReg, _, _, _, χ, Θ, hΘ, hΘFormula⟩ := hExhaustion π hirr hπ
  have hχ : χ = 1 := CompactCentreDerivedProduct.CartanData.splitCharacter_eq_one hSplit χ
  subst χ
  exact ⟨Θ, lam, R.positiveRootsOfForm 𝔱 lam, hΘ,
    (compactCartanCharacterData R 𝔱 h𝔱).2.2.2.1 lam hReg,
    (R.isDiscreteSeriesCharacterFormula_iff 𝔱 lam Θ).mp hΘFormula⟩

end RealReductiveGroup

end Langlands.RealReductive
