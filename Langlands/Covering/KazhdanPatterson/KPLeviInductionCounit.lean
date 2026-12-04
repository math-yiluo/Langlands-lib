import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Covering.KazhdanPatterson.KPLeviParabolicTopology
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Aubert.General.InductionCentralCharacter

/-! # Evaluation and central scalars on a covered Levi induction -/

noncomputable section

namespace Langlands.Aubert.General

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G} (h : IsSemidirectDecomposition P M U)
  (hU : IsClosed (U : Set G))

/-- An element of the Levi that commutes with the whole group acts on normalized induction by the
scalar by which it acts on the inducing representation. -/
theorem normalizedInduction_smul_of_commute (A : SmoothRep.{0, uG, uV} ℂ M) (z : M)
    (hz : ∀ g : G, (z : G) * g = g * z) (a : ℂ) (ha : ∀ v, A.representation z v = a • v)
    (f : (normalizedInductionFunctor h hU).obj A) :
    ((normalizedInductionFunctor h hU).obj A).representation (z : G) f = a • f := by
  have hzc : (z : G) ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g => (hz g).symm
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change Induction.eval P (inducingRepresentation h hU A) f (x * (z : G)) =
    a • Induction.eval P (inducingRepresentation h hU A) f x
  rw [← hz x]
  let p : P := ⟨z, h.levi_le z.property⟩
  change Induction.eval P (inducingRepresentation h hU A) f ((p : G) * x) = _
  rw [normalizedInductionFunctor_covariant h hU A f p x,
    closedHalfCharacter_eq_one_of_mem_center U P hU h.le_normalizer p hzc,
    Units.val_one, one_smul, h.projection_levi]
  exact ha _

end Langlands.Aubert.General

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {I J : Finset (Fin (r - 1))} (hIJ : I ⊆ J)

set_option maxHeartbeats 1500000 in
/-- An element of the finer covered Levi that commutes with the coarser covered Levi acts on the
relative normalized induction by its scalar on the inducing representation. -/
theorem kpLeviInduction_smul_of_commute
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (y : kpStandardLevi σ I)
    (hy : ∀ g : kpStandardLevi σ J, Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y * g =
      g * Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y)
    (a : ℂ) (ha : letI := D.topology; ∀ v, X.representation y v = a • v)
    (f : letI := D.topology; (kpLeviInduction σ D hn hIJ).obj X) :
    letI := D.topology
    ((kpLeviInduction σ D hn hIJ).obj X).representation
      (Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y) f = a • f := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ
  have hU := (kpStandardUnipotent_isClosed σ D hn I).preimage
    (continuous_subtype_val (p := fun x => x ∈ kpStandardLevi σ J))
  let z : (kpStandardLevi σ I).subgroupOf (kpStandardLevi σ J) :=
    ⟨Subgroup.inclusion (kpStandardLevi_mono σ hIJ) y, Subgroup.mem_subgroupOf.mpr y.property⟩
  exact normalizedInduction_smul_of_commute h hU
    ((SmoothRep.pullbackFunctor (subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIJ))).obj X)
    z hy a ha f

set_option maxHeartbeats 1500000 in
/-- The first-adjunction counit from the Jacquet module of a covered standard
induction onto its inducing representation is surjective. -/
theorem kpLeviFirstAdjunction_counit_surjective
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI := D.topology
    Function.Surjective (SmoothRep.hom ((kpLeviFirstAdjunction σ D hn hIJ).counit.app A)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn J).locallyCompactSpace
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIJ
  let U := (kpStandardUnipotent σ D hn I).subgroupOf (kpStandardLevi σ J)
  have hU : IsClosed (U : Set (kpStandardLevi σ J)) :=
    (kpStandardUnipotent_isClosed σ D hn I).preimage continuous_subtype_val
  have hUc := (kpLeviParabolicGeometry F r n σ D hn).2.1 I J hIJ
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups U hU hUc
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIJ)
  let E := SmoothRep.pullbackEquivalence.{u, u, u} e.symm
  let X := E.inverse.obj A
  let B := (normalizedInductionFunctor h hU).obj X
  let adj := firstAdjointnessAdjunction.{u, u} h hU hδ
  have hs : Function.Surjective (SmoothRep.hom (adj.counit.app X)) := by
    change Function.Surjective
      (FirstAdjointness.equiv h hU hδ B X (Representation.IntertwiningMap.id _))
    intro x
    obtain ⟨v, hv⟩ := normalizedInduction_eval_surjective h hU
      (continuous_kpStandardProjection_subgroupOf σ D hn hIJ) X x
    exact ⟨Jacquet.Localization.mk B.representation U 1 v, hv⟩
  change Function.Surjective (SmoothRep.hom ((adj.comp E.toAdjunction).counit.app A))
  rw [Adjunction.comp_counit_app, SmoothRep.hom_comp]
  exact (SmoothRep.hom_hom_surjective (E.counitIso.app A)).comp hs

end Langlands.KazhdanPatterson
