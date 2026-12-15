import Langlands.Representation.RealReductive.DominantJacquetTranslation
import Langlands.Representation.RealReductive.CompactCartanFundamentalSeriesProof
import Langlands.Representation.RealReductive.BlattnerCartanTraceProof
import Langlands.Representation.RealReductive.StrictRegularSeedFromBlattner

/-! # Existence of nondegenerate limits on a compact Cartan -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.Archimedean
open scoped Langlands.RealReductive

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- Translation of a regular discrete series with nonnegative Jacquet directions
realizes the prescribed nondegenerate limit. -/
theorem nondegenerateLimitExistence : NondegenerateLimitExistenceStatement.{u,v,w} R := by
  intro hc t lam Δ ht hΔ hd hint _ hnd
  obtain ⟨hp, hreg, he⟩ := R.regularHarishChandraParameter_add_two_rho ht hΔ hd hint
  obtain ⟨U, hu₀, hdir₀⟩ := exists_blattnerModel_with_dominantJacquetDirections ht
    compactCartanFundamentalSeries _ hp hreg
  obtain ⟨W, hw⟩ := GKModule.exists_equivalent_of_finitelyGenerated.{u,v,max u v,w} U
    (U.isFinitelyGenerated_of_isIrreducible hu₀.1)
  let := R.locallyCompactSpace_zeroGroup
  let μ : Measure R.zeroGroup := Measure.haar
  obtain ⟨π, ⟨hseed, _⟩, hπe⟩ := (hw.isBlattnerModel ht hu₀).exists_strictRegularSeed
    (blattnerCartanTrace R) ht hΔ hp hreg he μ
  have hdir := hdir₀.of_equivalent (hw.trans hπe)
  obtain ⟨hπ, hψ, hV⟩ := hseed
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hI := R.isInnerType_of_connectedSpace
  have hu : π.IsUnitary := fun g => hπ.2.2.2.2.2.1.1 ⟨g, h₀.ge trivial⟩
  have hirr := hπ.2.2.2.2.1
  have hadmFull := R.isAdmissible_of_isIrreducible_isUnitary π hirr hu
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  let X := hilbertGKModule R π
  have hXirr : X.IsIrreducible :=
    isIrreducibleGKModule_of_isHarishChandraModuleOf hadmFull hirr hHC
  have hadm : X.IsAdmissible := isAdmissibleGKModule_of_isHarishChandraModuleOf hadmFull hHC
  have hfg := X.isFinitelyGenerated_of_isIrreducible hXirr
  obtain ⟨F, hdim, hFirr, ρ, d, hHCf, f, hf, hF, hline, hkill, J, ε, hJ, hε, hJf⟩ :=
    R.exists_hilbertLowestWeightRepresentation_with_weights_and_involution.{u,v,w} ht hΔ
  let : FiniteDimensional ℂ F.toFrechet.Space := hdim
  have hcan := isHarishChandraModuleOf_harishChandra R F.toFrechet
  rw [hHCf.lieAction_eq hcan] at hF hline hkill hJ
  have hε0 : ε ≠ 0 := by intro hz; simp [hz] at hε
  let E := GKModule.ofHilbertRepresentation R F
  have hfw : f ∈ R.compactCartanWeightSpace E.lieAction (-(2 • rho Δ)) :=
    hline.symm ▸ Submodule.mem_span_singleton_self f
  obtain ⟨D⟩ := nonempty_finiteDimensionalCartanTraceData (F := F) ht hΔ hFirr hcan hf hfw hkill
  have hcartan := hasUniformCartanRoundTripData_of_regular_shift (F := F) ht hΔ hd hint hreg
    hFirr hf hfw hkill
  let : μ.IsHaarMeasure := hπ.2.2.2.1
  have hprimary := hcartan.hasPrimaryHilbertRoundTrips h₀ (R.lieSplitComponent_eq_bot_of_isCompactCartan ht) μ
  have hround := hprimary.hasPrimaryRoundTrips hI hu hirr (R.isEquivalent_finiteDual F)
  have hl := R.hasLowestCompactCartanHighestWeight_and_ne_bot_of_two_rho_translation ht hΔ
    hd hint hnd X.lieAction E.lieAction X.compatible E.compatible hadm hV hψ hF hf hline
    hkill hJ hε0 hJf
  have hT := GKModule.isIrreducible_translation_of_compactHighestWeight_finrank_one X E
    hI (R.compactCartanCentralCharacter ht hΔ lam) (R.compactCartanCentralCharacter ht hΔ (lam + 2 • rho Δ))
    ht Δ (R.compactCartanLowestKTypeWeight Δ lam) hXirr hadm hψ hround hl.1.1
  have hunit := D.isUnitarizable_translation_of_dominantJacquetDirections ht hΔ hI hd hint he
    X hadm hfg hdir hψ
    h₀ hF hf hline hT
  exact R.exists_unitaryLimitOfDiscreteSeries_of_primaryRoundTrips (F := F) ht hΔ hd hint hnd
    hπ hV hψ hFirr hF hf hline hkill hJ hε0 hJf hround hunit

end Langlands.RealReductive
