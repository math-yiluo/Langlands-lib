import Langlands.Representation.RealReductive.RankOneTranslationSigns
import Langlands.Representation.RealReductive.SingularTranslationFromPrimaryRoundTrips
import Langlands.Representation.RealReductive.PrimaryFromCartanData
import Langlands.Representation.RealReductive.NondegenerateLimitExistenceStatement
import Langlands.Representation.RealReductive.FullSliceRegularSeed
import Langlands.Representation.RealReductive.IrreducibleGKFiniteGeneration

/-! # Constructing nondegenerate limits from strict regular seeds -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Langlands.Archimedean
open scoped Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The regular discrete series can be chosen with its specified scalar
centre, bottom compact type and strict minimal-parabolic inequalities. -/
def HasStrictRegularSeeds (R : RealReductiveGroup A G) : Prop :=
  ∀ (t : LieSubalgebra ℝ R.lieAlgebra) (ν : t →ₗ[ℝ] ℂ) (Δ : Set (t →ₗ[ℝ] ℂ))
    (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ),
    R.IsHarishChandraParameter t ν → R.IsRegularParameter t ν → R.positiveRootsOfForm t ν = Δ →
    ∃ (μ : Measure R.zeroGroup) (π : HilbertRepresentation.{v,w} G),
      R.IsFullSliceRegularSeed ht hΔ ν μ π ∧ (hilbertGKModule R π).HasStrictCoinvariants

variable {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)} {lam : t →ₗ[ℝ] ℂ}

/-- Translation of a strict regular seed at the shift by twice the half-sum
produces a unitary limit at the prescribed nondegenerate parameter. -/
theorem exists_unitaryLimitOfDiscreteSeries_of_strictRegularSeed [ConnectedSpace G]
    (hr : R.HasSplitRankAtMostOne) (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hd : R.IsDominant t Δ lam) (hint : R.IsAnalyticallyIntegral t (lam - rho Δ))
    (hnd : R.IsNondegenerateParameter t lam Δ)
    {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v,w} G}
    (hseed : R.IsFullSliceRegularSeed ht hΔ (lam + 2 • rho Δ) μ π)
    (hs : (hilbertGKModule R π).HasStrictCoinvariants) :
    ∃ δ : HilbertRepresentation.{v,w} G, δ.IsIrreducible ∧ δ.IsUnitary ∧
      R.IsLimitOfDiscreteSeries t lam Δ δ := by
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
  obtain ⟨_, hreg, he⟩ := R.regularHarishChandraParameter_add_two_rho ht hΔ hd hint
  have hd' : R.IsDominant t Δ (lam + 2 • rho Δ) := by
    intro α ha
    rw [← he] at ha
    exact ha.2.le
  have hi := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ hint
  have hi' := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hΔ
    (R.isAnalyticallyIntegral_add_two_rho_sub_rho ht hΔ hint)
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
  have hunit := D.isUnitarizable_translation ht hΔ hr hI hi hd hi' hd' X hadm hfg hs hψ
    h₀ hF hf hline hT
  exact R.exists_unitaryLimitOfDiscreteSeries_of_primaryRoundTrips (F := F) ht hΔ hd hint hnd
    hπ hV hψ hFirr hF hf hline hkill hJ hε0 hJf hround hunit

/-- The regular seed hypothesis suffices for the split rank one existence statement. -/
theorem nondegenerateLimitExistenceRankOne_of_strictRegularSeeds
    (h : R.HasSplitRankAtMostOne → ConnectedSpace G → R.HasStrictRegularSeeds.{u,v,w}) :
    NondegenerateLimitExistenceRankOneStatement.{u,v,w} R := by
  intro hr hc t lam Δ ht hΔ hd hint _ hnd
  obtain ⟨hp, hreg, he⟩ := R.regularHarishChandraParameter_add_two_rho ht hΔ hd hint
  obtain ⟨μ, π, hseed, hs⟩ := h hr hc t _ Δ ht hΔ hp hreg he
  exact R.exists_unitaryLimitOfDiscreteSeries_of_strictRegularSeed hr ht hΔ hd hint hnd hseed hs

end Langlands.RealReductive.RealReductiveGroup
