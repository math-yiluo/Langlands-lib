import Langlands.Covering.KazhdanPatterson.KPSectionPowerMoments
import Langlands.Covering.KazhdanPatterson.KPSectionPlaceFamily

/-! # Character moments and the comparison at the spherical test -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000
namespace Langlands.KazhdanPatterson.KPArchRadial
open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory CharZeroLocalField Unramified Correspondence Hecke.TestFunction
open HarmonicAnalysis HarmonicAnalysis.Distribution _root_.MeasureTheory Filter _root_.Topology
open scoped Classical
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]

section Transport
variable {X : Type*} {Y : Type} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

/-- Moment expansion with the Haar measure chosen in the original local coordinates. -/
def HasLocalCharacterMoments (a : X → SchwartzBruhat Y)
    (Δ : Subgroup N) [DiscreteTopology Δ] (δ : Measure N) [δ.IsHaarMeasure] [δ.IsMulRightInvariant]
    (F : X → ℕ → N → ℂ) : Prop :=
  letI : MeasurableSpace Y := borel _
  letI : BorelSpace Y := ⟨rfl⟩
  HasCharacterMoments Measure.haar a Δ δ F

variable {Z : Type} [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [T2Space Z]
  [LocallyCompactSpace Z] [TotallyDisconnectedSpace Z] [SecondCountableTopology Z]
  [MeasurableSpace Z] [BorelSpace Z] {m : Measure Z} [m.IsHaarMeasure]
  {Δ : Subgroup N} [DiscreteTopology Δ] {δ : Measure N} [δ.IsHaarMeasure] [δ.IsMulRightInvariant]
  {F : X → ℕ → N → ℂ}

theorem HasCharacterMoments.pullback (e : Y ≃ₜ* Z) (a : X → SchwartzBruhat Y)
    (h : HasCharacterMoments m (sectionTransport e a) Δ δ F) :
    HasLocalCharacterMoments a Δ δ F := by
  let : MeasurableSpace Y := borel _
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨V,_,_,_,I,L,hl,hm⟩ := h
  exact ⟨V,inferInstance,inferInstance,inferInstance,I,L,
    fun i => (hl i).pullback Measure.haar a e m,hm⟩
end Transport

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r n : ℕ}
  [NeZero n] [Fintype (rootsOfUnity n E.Carrier)] {hn : (n : E.Carrier) ≠ 0}
  (κ : CentralTwoCocycle (GeneralLinear (r+1) E.Carrier) (rootsOfUnity n E.Carrier))
  (H : E.Carrierˣ →* E.Carrierˣ →* rootsOfUnity n E.Carrier) (c : ℤ)
local notation "G" => GeneralLinear (r+1) E.Carrier
local notation "σ" => κ.pointwiseMul (determinantTwist H c)
local notation "J₀" => (singletons (r+1)).leviCongruenceOpenSubgroup E.Carrier
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (hD : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist H c)) D hn)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n E.Carrier))
  (ϖ : E.Carrierˣ) (b : SphericalDominantExponents r)
local notation "l" => sectionLinearFamily E ϖ b
local notation "t" => sectionCoverFamily E κ H c D hD ε ϖ b
variable (hζ : (primitiveRoots n E.Carrier).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue E.Carrier (n : E.Carrier) = 1)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hκ : ∀ s u : Fin (r+1) → E.Carrierˣ, κ (diagonalUnits s, diagonalUnits u) = torusPairing H 0 s u)
  (hnp : n.Coprime (residueChar E.Carrier))
  (hϖ : IsUniformizingElement (ValuativeRel.valuation E.Carrier) ϖ)
  (hgen : HasKPStandardGenerators E.Carrier r ϖ)

variable {Δ : Subgroup N} [DiscreteTopology Δ] {δ : Measure N} [δ.IsHaarMeasure] [δ.IsMulRightInvariant]
  {N' : Type*} [Group N'] [TopologicalSpace N'] [IsTopologicalGroup N'] [T2Space N']
  [LocallyCompactSpace N'] [SecondCountableTopology N'] [MeasurableSpace N'] [BorelSpace N']
  {Γ : Subgroup N'} [DiscreteTopology Γ] {δ' : Measure N'} [δ'.IsHaarMeasure] [δ'.IsMulRightInvariant]
  {f : SectionTestIndex r → ℕ → N → ℂ} {u : SectionTestIndex r → ℕ → N' → ℂ}

include hζ hn1 hH hκ hnp hϖ hgen in
theorem HasLocalCharacterMoments.compare (hm : HasLocalCharacterMoments (l) Δ δ f)
    (hm' : letI := D.topology
           letI := D.isTopologicalGroup
           letI := D.t2Space
           letI := D.locallyCompactSpace
           letI := D.totallyDisconnectedSpace
           HasLocalCharacterMoments (t) Γ δ' u) (d : ℂ)
    (he : ∀ a k z z', kpTraceOperatorTrace Δ δ (f (some a) k) z →
      kpTraceOperatorTrace Γ δ' (u (some a) k) z' → z = d * z') :
    ∃ z z', kpTraceOperatorTrace Δ δ (f none 0) z ∧
      kpTraceOperatorTrace Γ δ' (u none 0) z' ∧ z = d * z' := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  obtain ⟨V,_,_,_,I,L,hl,hf⟩ := hm
  obtain ⟨W,_,_,_,J,M,ht,hu⟩ := hm'
  exact sectionFamily_compare E κ H c D hD ε ϖ b hζ hn1 hH hκ hnp hϖ hgen hf hu d he
    Measure.haar Measure.haar (fun i => (hl i).linear E Measure.haar (l))
    (fun j => IsSectionCharacter.cover σ D ε Measure.haar (t)
      (sectionCoverFamily_anti E κ H c D hD ε ϖ b) (ht j))

end Langlands.KazhdanPatterson.KPArchRadial
