import Langlands.Representation.RealReductive.CompactCartanTranslationNonzero
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.HarishChandraTranslationPrimaryNoetherian
import Langlands.Representation.RealReductive.SingularTranslationGlobalization
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-! # The limit construction from primary round trips -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.Archimedean

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G}

/-- The canonical Harish-Chandra module of a Hilbert representation. -/
abbrev GKModule.ofHilbertRepresentation (R : RealReductiveGroup A G)
    (π : HilbertRepresentation.{v, w} G) : GKModule.{u, v, w} R :=
  ofRepresentation π.toFrechet (harishChandraKAction R π.toFrechet)
    (harishChandraLieAction R π.toFrechet) (isHarishChandraModuleOf_harishChandra R π.toFrechet)

instance (R : RealReductiveGroup A G) (π : HilbertRepresentation.{v, w} G)
    [FiniteDimensional ℂ π.toFrechet.Space] :
    FiniteDimensional ℂ (GKModule.ofHilbertRepresentation R π).Space :=
  FiniteDimensional.of_injective (harishChandraSpace R π.toFrechet).subtype Subtype.val_injective

namespace RealReductiveGroup

variable (R) {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {lam : 𝔱 →ₗ[ℝ] ℂ}
  (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)

/-- A compact Cartan parameter witness identifies the scalar action on the canonical
Harish-Chandra module of the Hilbert representation. -/
theorem hasSpecifiedInfinitesimalCharacter_of_hilbertParameter
    {π : HilbertRepresentation.{v, w} G}
    {ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π.toFrechet)}
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π.toFrechet)}
    {χ : R.envelopingCenter →ₐ[ℂ] ℂ} (hπ : IsHarishChandraModuleOf R π.toFrechet ρ d)
    (hχ : R.IsInfinitesimalCharacterOfParameter 𝔱
      ((fun α => α.comp (R.compactPartInclusion 𝔱)) '' Δ) (lam.comp (R.compactPartInclusion 𝔱)) 0 χ)
    (hscalar : HasSpecifiedInfinitesimalCharacter R d χ) :
    HasSpecifiedInfinitesimalCharacter R (GKModule.ofHilbertRepresentation R π).lieAction
      (R.compactCartanCentralCharacter h𝔱 hΔ lam) := by
  have hd := hπ.lieAction_eq (isHarishChandraModuleOf_harishChandra R π.toFrechet)
  have he := (R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter h𝔱 hΔ lam χ).mp hχ
  have hχ' : χ = R.compactCartanCentralCharacter h𝔱 hΔ lam := DFunLike.ext _ _ (congrFun he)
  rw [hd, hχ'] at hscalar
  exact hscalar

variable [ConnectedSpace G] {π : HilbertRepresentation.{v, w} G}
  {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.toFrechet.Space]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup}

local notation "X" => GKModule.ofHilbertRepresentation R π
local notation "E" => GKModule.ofHilbertRepresentation R F
local notation "χ" => R.compactCartanCentralCharacter h𝔱 hΔ lam
local notation "ψ" => R.compactCartanCentralCharacter h𝔱 hΔ (lam + 2 • rho Δ)
local notation "T" => GKModule.translation X E χ (RealReductiveGroup.isInnerType_of_connectedSpace R)

/-- The regular seed and the finite-dimensional lowest-weight factor give a unitary limit when
the round trips are primary and the translated block admits a positive invariant form. -/
theorem exists_unitaryLimitOfDiscreteSeries_of_primaryRoundTrips
    (hdom : R.IsDominant 𝔱 Δ lam) (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ))
    (hnd : R.IsNondegenerateParameter 𝔱 lam Δ)
    (hπ : R.IsDiscreteSeriesOfParameter 𝔱 (lam + 2 • rho Δ) μ π)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + 2 • rho Δ)) (X).lieAction)
    (hψ : HasSpecifiedInfinitesimalCharacter R (X).lieAction ψ)
    (hFirr : F.IsIrreducible) (hF : R.HasPositiveRootShiftWeights Δ (-(2 • rho Δ)) (E).lieAction)
    {f : (E).Space} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace (E).lieAction (-(2 • rho Δ)) = ℂ ∙ f)
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), (E).lieAction Y f = 0)
    {J : Module.End ℂ (E).Space} {ε : ℂ} (hJ : R.IsCartanInvolutionOn (E).lieAction J)
    (hε : ε ≠ 0) (hJf : J f = ε • f)
    (hround : (T).HasPrimaryRoundTrips E χ ψ R.isInnerType_of_connectedSpace)
    (hunit : R.harishChandraPair.IsUnitarizable (T).compactAction (T).lieAction) :
    ∃ δ : HilbertRepresentation.{v, w} G, δ.IsIrreducible ∧ δ.IsUnitary ∧
      R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ := by
  have hUnitπ : π.IsUnitary := fun g => hπ.2.2.2.2.2.1.1
    ⟨g, (R.zeroGroup_eq_top_of_isCompactCartan h𝔱).ge trivial⟩
  have hadmFull := R.isAdmissible_of_isIrreducible_isUnitary π hπ.2.2.2.2.1 hUnitπ
  have hHC := isHarishChandraModuleOf_harishChandra R π.toFrechet
  have hXirr : (X).IsIrreducible :=
    isIrreducibleGKModule_of_isHarishChandraModuleOf hadmFull hπ.2.2.2.2.1 hHC
  have hadm : (X).IsAdmissible := isAdmissibleGKModule_of_isHarishChandraModuleOf hadmFull hHC
  have hl := R.hasLowestCompactCartanHighestWeight_and_ne_bot_of_two_rho_translation h𝔱 hΔ
    hdom hint hnd (X).lieAction (E).lieAction (X).compatible (E).compatible hadm hV hψ hF hf hline
    hfn hJ hε hJf
  have hirr : (T).IsIrreducible :=
    GKModule.isIrreducible_translation_of_compactHighestWeight_finrank_one X E
      R.isInnerType_of_connectedSpace χ ψ h𝔱 Δ (R.compactCartanLowestKTypeWeight Δ lam)
      hXirr hadm hψ hround hl.1.1
  have hfw : f ∈ R.compactCartanWeightSpace (E).lieAction (-(2 • rho Δ)) :=
    hline.symm ▸ Submodule.mem_span_singleton_self f
  have hlow := R.mem_compactCartanWeightSpace.mp hfw
  exact R.exists_unitaryLimitOfDiscreteSeries_of_two_rho h𝔱 hΔ hdom hint hπ
    (inferInstanceAs (FiniteDimensional ℂ F.toFrechet.Space)) hFirr
    (isHarishChandraModuleOf_harishChandra R F.toFrechet)
    ⟨f, hf, hlow, hfn⟩
    (R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter h𝔱 hΔ lam)
    ⟨hirr, hunit⟩

end RealReductiveGroup
end Langlands.RealReductive
