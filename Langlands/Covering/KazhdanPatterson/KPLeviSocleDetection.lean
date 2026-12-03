import Langlands.Covering.KazhdanPatterson.CoverLeviFunctorBasics
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport
import Langlands.Representation.Aubert.General.InductionLimits
import Langlands.Representation.Classification.ExactImageEndpoints
import Langlands.Representation.Category.RenardFinitenessProof
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof

/-! # First adjunction and simple socles for covered Levi induction -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory CategoryTheory.Limits
open NormalizedTwoCocycle.Extension (projection)
open Aubert.General
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)

/-- First adjunction for the normalized functors between covered standard Levis. -/
def kpLeviFirstAdjunction :
    letI := D.topology
    kpLeviJacquet.{u, u} σ D hn hIK ⊣ kpLeviInduction.{u, u} σ D hn hIK := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let := (kpStandardLevi_isClosed σ D hn K).locallyCompactSpace
  let h := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  have hU := (kpStandardUnipotent_isClosed σ D hn I).preimage
    (continuous_subtype_val (p := fun x => x ∈ kpStandardLevi σ K))
  have hUc := (kpLeviParabolicGeometry F r n σ D hn).2.1 I K hIK
  let e := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  exact (firstAdjointnessAdjunction.{u, u} h hU
    (isUnimodularModulus_of_isLimitOfCompactSubgroups _ hU hUc)).comp
      (SmoothRep.pullbackEquivalence.{u, u, u} e.symm).toAdjunction

/-- An irreducible inducing representation occurs as a quotient of the Jacquet
module of any irreducible subrepresentation of its normalized induction. -/
theorem kpLeviJacquet_hasInducingQuotient :
    letI := D.topology
    ∀ (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)), ρ.IsIrreducible →
      ∀ (V : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K)), V.IsIrreducible →
        ∀ (j : V ⟶ (kpLeviInduction.{u, u} σ D hn hIK).obj ρ),
          Function.Injective (SmoothRep.hom j) →
          SmoothRep.IsQuotient ρ ((kpLeviJacquet.{u, u} σ D hn hIK).obj V) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro ρ hρ V hV j hj
  let Ind := kpLeviInduction.{u, u} σ D hn hIK
  let adj := kpLeviFirstAdjunction σ D hn hIK
  have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn hIK
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 I K hIK)
  let : Ind.PreservesZeroMorphisms :=
    RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners Ind hInd
  let : V.representation.IsIrreducible := hV
  let : Nontrivial V := CuspidalSupport.nontrivial_of_isIrreducible V.representation
  have hj0 : j ≠ 0 := by
    intro h
    exact LinearMap.ne_zero_of_injective hj
      (congrArg (fun f => (SmoothRep.hom f).toLinearMap) h)
  let q := (adj.homEquiv V ρ).symm j
  have hq0 : SmoothRep.hom q ≠ 0 := by
    intro hq
    have hq' : q = 0 := congrArg (fun f => SmoothRep.ofHom f) hq
    have h := (adj.homEquiv V ρ).apply_symm_apply j
    change (adj.homEquiv V ρ) q = j at h
    rw [hq', Adjunction.homEquiv_unit] at h
    exact hj0 (by simpa only [Functor.map_zero, comp_zero] using h.symm)
  let : ρ.representation.IsIrreducible := hρ
  exact ⟨q, (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom q)).resolve_right hq0⟩

/-- A finite-length covered Levi induction with self-Jacquet multiplicity one has a
strong simple socle of multiplicity one. -/
theorem kpLeviInduction_socle_of_selfJacquetMultiplicityOne :
    letI := D.topology
    ∀ (ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)), ρ.IsIrreducible →
      let P := (kpLeviInduction.{u, u} σ D hn hIK).obj ρ
      let J := kpLeviJacquet.{u, u} σ D hn hIK
      P.HasFiniteLength →
      HasJordanHolderMultiplicity (J.obj P).obj ρ.obj 1 →
      ∃ V : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ K),
        IsIrreducibleSocle P.representation V.representation ∧
          HasJordanHolderMultiplicity P.obj V.obj 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  intro ρ hρ P J hP hJP
  have hJ := kpLeviJacquet_mapsShortExactIntertwiners σ D hn hIK
    ((kpLeviParabolicGeometry F r n σ D hn).2.1 I K hIK)
  have hf : (J.obj P).HasFiniteLength := by
    obtain ⟨r, s, hs, _⟩ := hJP
    exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength ⟨s, hs⟩
  let M : SmoothRep.FiniteLengthObject ℂ (kpStandardLevi σ I) := ⟨J.obj P, hf⟩
  have hcount := HasJordanHolderMultiplicity.unique
    (SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity_witness M ρ) hJP
  have hocc := (SmoothRep.compositionMultiplicity_pos_iff_isSubquotient M ρ hρ).mp
    (by rw [hcount]; exact Nat.zero_lt_one)
  let : ρ.representation.IsIrreducible := hρ
  let : Nontrivial ρ := CuspidalSupport.nontrivial_of_isIrreducible ρ.representation
  have hnonzero := RepresentedParabolic.nontrivial_of_isSubquotient hocc
  let : Nontrivial P := by
    by_contra hPzero
    let : Subsingleton P := not_nontrivial_iff_subsingleton.mp hPzero
    exact (not_nontrivial_iff_subsingleton.mpr
      (RepresentedParabolic.subsingleton_obj_of_subsingleton hJ P)) hnonzero
  obtain ⟨V, hV, j, hj⟩ :=
    SmoothRep.RenardIrreducibleExistence.exists_irreducible_subrepresentation_of_finiteLength P
      ((SmoothRep.renardFiniteLength_iff P).mpr hP)
  refine ⟨V, Langlands.Classification.isIrreducibleSocle_of_exactImage J hJ hP hρ hJP
    (fun W hW i hi => ?_) hV j hj⟩
  obtain ⟨q, hq⟩ := kpLeviJacquet_hasInducingQuotient σ D hn hIK ρ hρ W hW i hi
  exact SmoothRep.isSubquotient_iff_exists.mpr ⟨_, 𝟙 _, q, Function.injective_id, hq⟩

end Langlands.KazhdanPatterson
