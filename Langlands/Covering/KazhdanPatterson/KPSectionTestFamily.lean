import Langlands.Covering.KazhdanPatterson.KPSectionSpectralReplacement
import Langlands.Covering.KazhdanPatterson.KPArchOperatorMoments

/-! # A common index for Cartan tests and interpolated pairs -/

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

/-- `none` selects the Cartan pair. `some a` selects the regular cell combination
with coefficient vector `a`. -/
abbrev SectionTestIndex (r : ℕ) := Option (StrictWeight (r+1) →₀ ℂ)

private theorem option_level {Y G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : Option Y → SchwartzBruhat G) (U : OpenSubgroup G)
    (hu : ∀ y, f (some y) ∈ biInvariant U.toSubgroup U.toSubgroup) :
    ∀ᶠ k in 𝓝 (1 : G), ∀ x g, f x (g*k) = f x g := by
  obtain ⟨N,ho,h1,hn⟩ := kpTrace_local_right_level (f none).property.1 (f none).property.2
  filter_upwards [ho.mem_nhds h1,U.isOpen.mem_nhds U.one_mem] with k hk hu' x g
  cases x with
  | none => exact hn g k hk
  | some y => exact (hu y).2 ⟨k,hu'⟩ g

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

/-- Ordinary local tests at the varying place. -/
def sectionLinearFamily : SectionTestIndex r → SchwartzBruhat G
  | none => kpSectionLinearCartanTest E ϖ b
  | some a => kpInterpolatedCellTest ϖ a

/-- Covered local tests at the same place. -/
def sectionCoverFamily : letI := D.topology; SectionTestIndex r → SchwartzBruhat (σ).Extension := by
  let := D.topology
  exact fun x => match x with
    | none => kpSectionCoverCartanTest hD ε.val (uniformizerDiagonal ϖ b.val)
    | some a => kpSectionInterpolatedTest σ D H c ε.val ϖ a

local notation "l" => sectionLinearFamily E ϖ b
local notation "t" => sectionCoverFamily E κ H c D hD ε ϖ b

theorem sectionLinearFamily_level : ∀ᶠ k in 𝓝 (1 : G), ∀ x g, l x (g*k) = l x g :=
  option_level (l) (J₀) (kpInterpolatedCellTest_mem ϖ)

omit [NeZero n] in
theorem sectionCoverFamily_level : letI := D.topology
    ∀ᶠ k in 𝓝 (1 : (σ).Extension), ∀ x g, t x (g*k) = t x g := by
  let := D.topology
  have := D.isTopologicalGroup
  exact option_level (t) (D.liftOpenSubgroup (J₀)) (kpSectionInterpolatedTest_mem σ D H c ε.val ϖ)

private theorem projected_anti {A Y : Type} [Group A] [Fintype A] [Group Y]
    [TopologicalSpace Y] [IsTopologicalGroup Y] (ι : A →* Y) (χ : A →* ℂˣ)
    (a : ℂ) (f : SchwartzBruhat Y) : IsAntiGenuine ι χ (a • antiGenuineProjection ι χ f) := by
  intro z y
  change a * antiGenuineProjection ι χ f _ = _ * (a * antiGenuineProjection ι χ f y)
  rw [isAntiGenuine_antiGenuineProjection,mul_left_comm]

omit [NeZero n] in
theorem sectionCoverFamily_anti : letI := D.topology
    ∀ x : SectionTestIndex r, IsAntiGenuine (inl σ) ε.val (t x) := by
  let := D.topology
  have := D.isTopologicalGroup
  rintro (_|a)
  · exact projected_anti _ _ _ _
  · exact kpSectionInterpolatedTest_anti σ D H c ε.val ϖ a

variable (hζ : (primitiveRoots n E.Carrier).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue E.Carrier (n : E.Carrier) = 1)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hκ : ∀ s u : Fin (r+1) → E.Carrierˣ, κ (diagonalUnits s, diagonalUnits u) = torusPairing H 0 s u)
  (hnp : n.Coprime (residueChar E.Carrier))
  (hϖ : IsUniformizingElement (ValuativeRel.valuation E.Carrier) ϖ)
  (hgen : HasKPStandardGenerators E.Carrier r ϖ)

include hζ hH hκ hnp hϖ in
theorem sectionFamily_match (a : StrictWeight (r+1) →₀ ℂ) : letI := D.topology
    KPStarOrbitalMatch hn κ H c (l (some a)) (t (some a)) := by
  let := D.topology
  exact kpSectionInterpolatedTest_match H c ε.val ϖ a hn hζ κ hH hκ D hD hnp hϖ.1

section Comparison
variable {I J : Type*} {L : I → SectionTestIndex r → ℂ} {L' : J → SectionTestIndex r → ℂ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] [CompleteSpace V']
  {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  {Δ : Subgroup N} [DiscreteTopology Δ] {δ : Measure N} [δ.IsHaarMeasure] [δ.IsMulRightInvariant]
  {N' : Type*} [Group N'] [TopologicalSpace N'] [IsTopologicalGroup N'] [T2Space N']
  [LocallyCompactSpace N'] [SecondCountableTopology N'] [MeasurableSpace N'] [BorelSpace N']
  {Γ : Subgroup N'} [DiscreteTopology Γ] {δ' : Measure N'} [δ'.IsHaarMeasure] [δ'.IsMulRightInvariant]
  {f : SectionTestIndex r → ℕ → N → ℂ} {u : SectionTestIndex r → ℕ → N' → ℂ}

include hζ hn1 hH hκ hnp hϖ hgen in
/-- Compare the Cartan traces at the first moment from comparison for every
regular cell combination at all moments. -/
theorem sectionFamily_compare (hm : HasOperatorMoments V Δ δ L f)
    (hm' : HasOperatorMoments V' Γ δ' L' u) (d : ℂ)
    (he : ∀ a k z z', kpTraceOperatorTrace Δ δ (f (some a) k) z →
      kpTraceOperatorTrace Γ δ' (u (some a) k) z' → z = d * z') :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
      [MeasurableSpace (σ).Extension] [BorelSpace (σ).Extension]
      (ν : Measure (σ).Extension) [ν.IsHaarMeasure],
      (∀ i, DependsOnFiniteTraces (fun (A : AutomorphicObject.{0,0} E r.succPNat) y =>
        Character.distribution μ A.obj.representation A.property.2 (l y)) (L i)) →
      (∀ j, DependsOnFiniteTraces (fun (B : KPCellCompetitor σ D ε) y =>
        Character.distribution ν B.val.obj.representation B.property.1 (t y)) (L' j)) →
      ∃ z z', kpTraceOperatorTrace Δ δ (f none 0) z ∧
        kpTraceOperatorTrace Γ δ' (u none 0) z' ∧ z = d * z' := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ μ _ _ _ ν _ hl hl'
  have hr := sectionCartanReplacement E κ H c D hD ε ϖ b hζ hn1 hH hκ hnp hϖ hgen
    (Set.range some) none L L' μ ν (l) (t) rfl rfl
    (fun a _ _ => ⟨some a,⟨a,rfl⟩,rfl,rfl⟩) hl hl'
  apply hm.compare hm' hr d
  rintro _ ⟨a,rfl⟩
  exact he a
end Comparison
end Langlands.KazhdanPatterson.KPArchRadial
