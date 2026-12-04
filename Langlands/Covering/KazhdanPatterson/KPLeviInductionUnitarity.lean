import Langlands.Covering.KazhdanPatterson.CoverLeviUnimodularity
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Covering.KazhdanPatterson.CoverHarishChandraForwardProof
import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Aubert.General.RationalCompactRestrictionUnitarity
import Langlands.Representation.Unitary.Restriction

/-! # Positive forms for cuspidal representations and induction in covered Levis -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.KazhdanPatterson

open Aubert.General
open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- A cuspidal irreducible representation of a covered standard Levi with
unitary central character admits an invariant positive form. -/
theorem kpStandardCuspidal_isUnitarizable (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ A : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K), A.IsIrreducible →
      IsKPStandardCuspidal σ D hn K A → UnitaryCentralCharacter A.representation →
      IsUnitarizable A.representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : LocallyCompactSpace (kpStandardLevi σ K) := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  intro A hA hco c
  let H := kpLeviDeterminantUnit σ K
  let : H.Normal := kpLeviDeterminantUnit_normal σ K
  let : (H ⊔ Subgroup.center (kpStandardLevi σ K)).FiniteIndex :=
    kpLeviDeterminantUnit_sup_center_finiteIndex σ hn K
  exact ⟨c.compactRestrictionPositiveForm H A.isSmooth hA
    (kpLeviHarishChandraForward F r n σ D hn K A hco)
    (compactOpenCofinal_of_isClosed (kpStandardLevi_isClosed σ D hn K))⟩

/-- Normalized induction inside a covered standard Levi preserves
unitarizability. Its parabolic modular character is the radical modulus,
since the ambient and inducing Levis and the split radical are unimodular. -/
theorem kpLeviInduction_obj_isUnitarizable {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ A : SmoothRep.{0, u, v} ℂ (kpStandardLevi σ I), IsUnitarizable A.representation →
      IsUnitarizable ((kpLeviInduction σ D hn hIK).obj A).representation := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let M := kpStandardLevi σ K
  let U := (kpStandardUnipotent σ D hn I).subgroupOf M
  let P := (kpStandardParabolic σ I).subgroupOf M
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let : LocallyCompactSpace M := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  let hU : IsClosed (U : Set M) := (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  let hP : IsClosed (P : Set M) := (kpStandardParabolic_isClosed σ D hn I).preimage continuous_subtype_val
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let geo := kpLeviParabolicGeometry F r n σ D hn
  let : CompactSpace (Induction.LeftQuotient P) := geo.1 I K hIK
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  intro A hA
  exact normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace h hU hP
    (kpLevi_modularCharacter σ D hn K) (kpLeviParabolic_modularCharacter σ D hn hIK)
    ((SmoothRep.pullbackFunctor e).obj A) (IsUnitarizable.comp hA e.toMonoidHom)

end Langlands.KazhdanPatterson
