import Langlands.Covering.KazhdanPatterson.KPCuspidalAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.CoverCuspidalSplittingProof
import Langlands.Representation.Aubert.General.RationalInductionDualityReduction

/-! # Admissibility of irreducible representations of covered standard Levis -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Aubert.General
open NormalizedTwoCocycle.Extension (projection)

universe u v
attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized induction inside a covered standard Levi preserves
admissibility by compactness of the relative parabolic quotient. -/
theorem kpLeviInduction_obj_isAdmissible {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ A : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ I), A.IsAdmissible →
      ((kpLeviInduction σ D hn hIK).obj A).IsAdmissible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let M := kpStandardLevi σ K
  let : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let geo := kpLeviParabolicGeometry F r n σ D hn
  let : CompactSpace (Induction.LeftQuotient ((kpStandardParabolic σ I).subgroupOf M)) :=
    geo.1 I K hIK
  intro A hA
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  exact normalizedInductionFunctor_obj_isAdmissible h
    ((kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val)
    (geo.2.2.1 I K hIK) ((SmoothRep.pullbackFunctor e).obj A)
    (isAdmissible_comp_continuousMulEquiv A.representation e hA)

include hn in
/-- The cuspidal embedding theorem for the standard Levi family, together
with admissibility of its cuspidal inductions, gives admissibility of each
irreducible smooth representation in the family. -/
theorem kpStandardLevi_isAdmissible_of_isIrreducible
    (htheory : KPLeviCuspidalTheoryStatement.{u}) (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ A : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K), A.IsIrreducible → A.IsAdmissible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro A hA
  obtain ⟨I, hIK, ρ, hρ, hc, j, hj⟩ := (htheory F r n σ D hn K).1 A hA
  exact isAdmissible_of_injective (SmoothRep.hom j) hj
    (kpLeviInduction_obj_isAdmissible σ D hn hIK ρ (isAdmissible_of_isKPStandardCuspidal σ D hn I ρ hρ hc))

end Langlands.KazhdanPatterson
