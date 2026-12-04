import Langlands.Covering.KazhdanPatterson.KPRefinedPowerLevi
import Langlands.Covering.KazhdanPatterson.CoverStandardFamily
import Langlands.Covering.KazhdanPatterson.CoveredLeviPowerIndex
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Induction.OpenSubgroupRestriction

/-! # Restriction of relative normalized induction to blockwise determinant powers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Aubert.General (inducingRepresentation subgroupOfContinuousEquiv)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe uF uV

variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {I K : Finset (Fin (r - 1))}

/-- The covered blockwise determinant-power subgroup of the coarse Levi, as an
open subgroup of the covered standard Levi `M̃_K`. -/
def kpStandardLeviPowerOpenSubgroup (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    OpenSubgroup (kpStandardLevi σ K) :=
  letI : TopologicalSpace σ.Extension := D.topology
  { toSubgroup := (coveredLeviPowerOpenSubgroup (kpRootShape r K) n σ hn D).toSubgroup
    isOpen' := (coveredLeviPowerOpenSubgroup (kpRootShape r K) n σ hn D).isOpen' }

local notation "M" => (kpStandardLevi σ K)
local notation "P" => (Subgroup.subgroupOf (kpStandardParabolic σ I) (kpStandardLevi σ K))
local notation "N" => (kpStandardLeviPowerOpenSubgroup σ D hn K)

/-- Every coset of the blockwise determinant-power subgroup of the covered
coarse Levi meets the covered parabolic cut out by the fine Levi. -/
theorem kpStandardParabolic_factor_blockPower (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ x : M, ∃ p : P, ∃ y : N, x = (p : M) * (y : M) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro x
  let B := kpRootShape r K
  obtain ⟨S, hS⟩ := Aubert.exists_refinement_of_cuts_subset B (kpRootShape r I)
    (kpRootShape_cuts_subset hIK)
  obtain ⟨y, z, h⟩ := leviPreimage_factor_refined_power B S n σ x
  have hy : (y : σ.Extension) ∈ kpStandardLevi σ I := by
    rw [kpStandardLevi, ← hS]
    exact y.property
  have hyP : (y : σ.Extension) ∈ kpStandardParabolic σ I :=
    (kpStandard_isSemidirectDecomposition σ D hn I).levi_le hy
  let w := coveredLeviPowerEquiv B n σ z
  exact ⟨⟨⟨y.val, kpStandardLevi_mono σ hIK hy⟩, hyP⟩, ⟨w.val, w.property⟩, Subtype.ext h⟩

/-- Relative normalized induction restricts to smooth induction on the
blockwise determinant-power subgroup, with the original normalized
covariance restricted to the intersection parabolic. -/
def kpLeviInductionPowerEquiv (hIK : I ⊆ K)
    (A : letI : TopologicalSpace σ.Extension := D.topology;
      SmoothRep.{0, uF, uV} ℂ (kpStandardLevi σ I)) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
    let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
    let hU := (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
    let α := inducingRepresentation d hU
      (SmoothRep.pullback (subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)) A)
    Representation.Equiv
      (((kpLeviInduction σ D hn hIK).obj A).representation.comp (N).toSubgroup.subtype)
      (Induction.smoothInduced ((P).comap (N).toSubgroup.subtype)
        (Induction.openSubgroupInducingRepresentation P N α)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  dsimp only
  exact Induction.openSubgroupInductionEquiv P N _
    (kpStandardParabolic_factor_blockPower σ D hn hIK)

end Langlands.KazhdanPatterson
