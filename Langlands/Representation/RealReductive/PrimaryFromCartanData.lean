import Langlands.Representation.RealReductive.CartanSliceWeightTransport
import Langlands.Representation.RealReductive.AdmissibleTraceRoundTrip
import Langlands.Representation.RealReductive.CompactCartanRegularOrbit
import Langlands.Representation.RealReductive.PrimaryRoundTripModels
import Langlands.Representation.RealReductive.RegularTraceUniqueness
import Langlands.Representation.RealReductive.PrimaryOfProportionalTrace

/-! # Primary round trips from Cartan data -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}
namespace RealReductiveGroup
open FiniteDimensionalCartanTraceData

variable [ConnectedSpace G]

/-- The two trace expansions and unique shifts exist at every regular point,
with the same finite index type and stabilizer order. -/
def HasUniformCartanRoundTripData (R : RealReductiveGroup A G)
    (K : Type i) [Fintype K] (D F : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ D.Space] [FiniteDimensional ℂ F.Space]
    (ξ ζ : R.envelopingCenter →ₐ[ℂ] ℂ) (n : ℕ) : Prop :=
  ∀ (g : G) (hg : R.IsRegular g),
    R.HasCartanRoundTripData (𝔱 := R.fixedSubalgebra g) K D F ξ ζ n g
      (R.isCartanSubalgebra_fixedSubalgebra_of_innerType R.isInnerType_of_connectedSpace hg)

set_option backward.isDefEq.respectTransparency false in
/-- Proportionality of global characters turns the local Cartan computation
into a statement about all simple subquotients of the double translation. -/
theorem HasUniformCartanRoundTripData.hasPrimaryHilbertRoundTrips
    {K : Type i} [Fintype K] {D F : HilbertRepresentation.{v, w} G}
    [FiniteDimensional ℂ D.Space] [FiniteDimensional ℂ F.Space]
    {ξ ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {n : ℕ}
    (h : R.HasUniformCartanRoundTripData K D F ξ ζ n)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] : R.HasPrimaryHilbertRoundTrips D F ξ ζ := by
  let := R.t2Space
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  intro π δ σ hup hdown hadm hgen b hb hξ hirr
  exact hasPrimaryCompositionFactors_of_proportionalTrace R h₀ hs μ hadm hdown.1 hirr (n : ℂ)
    (R.hasProportionalTrace_roundTrip h₀ R.isInnerType_of_connectedSpace hs μ
      hup hdown hadm hgen hb hξ h)

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {lam mu : 𝔱 →ₗ[ℝ] ℂ}

local notation "HC" => GKModule.ofHilbertRepresentation R

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in
theorem hasUniformCartanRoundTripData_of_regular_shift (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hdom : R.IsDominant 𝔱 Δ lam) (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ))
    (hreg : R.IsRegularParameter 𝔱 (lam + mu))
    {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    (hF : F.IsIrreducible) {f : ((HC) F).Space} (hf : f ≠ 0)
    (hweight : f ∈ R.compactCartanWeightSpace ((HC) F).lieAction (-mu))
    (hkill : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), ((HC) F).lieAction Y f = 0) :
    R.HasUniformCartanRoundTripData (Fin (Module.finrank ℂ F.Space))
      F.finiteDual F (R.compactCartanCentralCharacter h𝔱 hΔ lam)
      (R.compactCartanCentralCharacter h𝔱 hΔ (lam + mu)) (wallOrder R lam) := by
  intro g hg
  obtain ⟨D⟩ := nonempty_finiteDimensionalCartanTraceData (F := F) h𝔱 hΔ hF
    (isHarishChandraModuleOf_harishChandra R F.toFrechet) hf hweight hkill
  exact D.exists_sliceTracePair h𝔱 hΔ (R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho h𝔱 hΔ hint)
    hdom (R.injective_cartanSliceForm_orbit h𝔱 hreg)
    (R.isCartanSubalgebra_fixedSubalgebra_of_innerType R.isInnerType_of_connectedSpace hg)
    (fun _ hx => R.mem_fixedSubalgebra.mp hx)

end RealReductiveGroup
end Langlands.RealReductive
