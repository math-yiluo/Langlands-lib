import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.KPStrictJacquetPolynomials
import Langlands.Representation.Filtration.DetectingPolynomialAnnihilation
import Langlands.Representation.Exponents.JacquetExponentRestriction

/-! # Transfer of central annihilating polynomials across covered Levi refinements -/

noncomputable section

open Polynomial

namespace Langlands.KazhdanPatterson

open Aubert.General
open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)

/-- If the refinement Jacquet functor detects all irreducible subquotients, an annihilating
polynomial at an element central in the larger Levi transfers from the normalized
Jacquet module to the original object. -/
theorem aeval_eq_zero_of_kpLeviJacquet
    (z : kpStandardLevi σ I)
    (hz : Subgroup.inclusion (kpStandardLevi_mono σ hIK) z ∈
      Subgroup.center (kpStandardLevi σ K)) (p : ℂ[X]) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ A : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K),
      (∀ B : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K), B.IsIrreducible →
        SmoothRep.IsSubquotient B A → Nontrivial ((kpLeviJacquet σ D hn hIK).obj B)) →
      aeval (((kpLeviJacquet σ D hn hIK).obj A).representation z) p = 0 →
      aeval (A.representation (Subgroup.inclusion (kpStandardLevi_mono σ hIK) z)) p = 0 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let M := kpStandardLevi σ K
  let : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro A hdet hp
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let U := (kpStandardUnipotent σ D hn I).subgroupOf M
  let L := (kpStandardLevi σ I).subgroupOf M
  let hU : IsClosed (U : Set M) :=
    (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  let z' : L := (subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)).symm z
  let J := kpLeviJacquet.{u, v} σ D hn hIK
  have hJ := kpLeviJacquet_mapsShortExactIntertwiners.{u, v} σ D hn hIK
    ((kpLeviParabolicGeometry F r n σ D hn).2.1 I K hIK)
  let q : A →ₗ[ℂ] J.obj A := Jacquet.Localization.mk A.representation U 1
  refine SmoothRep.aeval_eq_zero_of_detecting_quotient J hJ A hdet
    ⟨Subgroup.inclusion (kpStandardLevi_mono σ hIK) z, hz⟩
    ((J.obj A).representation z) p q (Jacquet.Localization.mk_surjective _ _ _) ?_ ?_ hp
  · ext v
    change q (A.representation z'.val v) =
      ((normalizedJacquetFunctor U L hU h.levi_le_normalizer).obj A).representation z' (q v)
    exact (normalizedJacquetFunctor_obj_apply_of_mem_center U L hU h.levi_le_normalizer A z'
      hz v).symm
  · intro f v
    exact normalizedJacquetFunctor_map_mk U L hU h.levi_le_normalizer f v

/-- Under the same detection hypothesis, a strict annihilator of an element central
in the larger Levi transfers from the normalized Jacquet module to the original object. -/
theorem hasStrictAnnihilator_of_kpLeviJacquet
    (z : kpStandardLevi σ I)
    (hz : Subgroup.inclusion (kpStandardLevi_mono σ hIK) z ∈
      Subgroup.center (kpStandardLevi σ K)) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ A : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K),
      (∀ B : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K), B.IsIrreducible →
        SmoothRep.IsSubquotient B A → Nontrivial ((kpLeviJacquet σ D hn hIK).obj B)) →
      HasStrictAnnihilator (((kpLeviJacquet σ D hn hIK).obj A).representation z) →
      HasStrictAnnihilator (A.representation (Subgroup.inclusion (kpStandardLevi_mono σ hIK) z)) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro A hdet hs
  obtain ⟨p, hp, hr, h0⟩ := hs
  exact Exists.intro p ⟨hp, hr, aeval_eq_zero_of_kpLeviJacquet σ D hn hIK z hz p A hdet h0⟩

end Langlands.KazhdanPatterson
