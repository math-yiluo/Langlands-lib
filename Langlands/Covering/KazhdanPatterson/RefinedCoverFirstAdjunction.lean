import Langlands.Covering.KazhdanPatterson.RefinedCoverJacquetRepresentation
import Langlands.Covering.KazhdanPatterson.CoverLeviParabolicGeometryProof
import Langlands.Representation.Aubert.General.InductionLimits
import Langlands.Representation.Aubert.RefinementCuts
import Langlands.Representation.Aubert.General.CuspidalRemainderTransport
import Langlands.Representation.Category.ExactFunctor
import Langlands.Representation.Jacquet.LocalizationExactnessStatement

/-! # First adjunction for a covered refinement in block coordinates -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open Jacquet.Localization (IsLimitOfCompactSubgroups)
open GeneralLinear (BlockShape)
open Geometric (BlockRefinement)
open NormalizedTwoCocycle.Extension (projection)

universe u v

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (B : BlockShape r) (S : BlockRefinement B)
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option quotPrecheck false

local notation "C" => B.flatten S
local notation "M" => leviPreimage B σ
local notation "L" => (leviPreimage C σ).subgroupOf M
local notation "R" => refinedCoveredRadical B S n hn (fun a => Subtype.ext a.property) σ
local notation "T" => kpParabolicTriple σ D hn C
local notation "d" => refinedCoveredDecomposition B S σ D hn

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A refinement adds cuts, so its Levi root subset is contained in the
coarse Levi root subset. -/
theorem leviRootSubsetEquiv_flatten_subset :
    BlockShape.leviRootSubsetEquiv r C ⊆ BlockShape.leviRootSubsetEquiv r B := by
  change (C).cutsᶜ ⊆ B.cutsᶜ
  exact Finset.compl_subset_compl.mpr (Aubert.cuts_subset_flatten B S)

/-- In nested block coordinates the covered relative parabolic quotient
is compact, and the relative radical is a directed union of compact subgroups. -/
theorem refinedCoveredParabolicGeometry :
    letI : TopologicalSpace σ.Extension := D.topology
    CompactSpace (Induction.LeftQuotient ((T).P.subgroupOf M)) ∧ IsLimitOfCompactSubgroups R := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let I := BlockShape.leviRootSubsetEquiv r C
  let K := BlockShape.leviRootSubsetEquiv r B
  have hIK : I ⊆ K := leviRootSubsetEquiv_flatten_subset B S
  have hshapeI : kpRootShape r I = C := kpRootShape_leviRootSubsetEquiv r C
  have hshapeK : kpRootShape r K = B := kpRootShape_leviRootSubsetEquiv r B
  let hgeo := kpLeviParabolicGeometry F r n σ D hn
  constructor
  · have h := hgeo.1 I K hIK
    change CompactSpace (Induction.LeftQuotient
      ((kpParabolicTriple σ D hn (kpRootShape r I)).P.subgroupOf
        (leviPreimage (kpRootShape r K) σ))) at h
    rwa [hshapeI, hshapeK] at h
  · have h := hgeo.2.1 I K hIK
    change IsLimitOfCompactSubgroups
      ((kpParabolicTriple σ D hn (kpRootShape r I)).U.subgroupOf
        (leviPreimage (kpRootShape r K) σ)) at h
    rwa [hshapeI, hshapeK] at h

/-- Normalized induction for the actual relative parabolic, with input
read on the ambient fine Levi. -/
def refinedCoveredInductionFunctor :
    letI : TopologicalSpace σ.Extension := D.topology
    SmoothRep.{0, u, v} ℂ (leviPreimage C σ) ⥤ SmoothRep.{0, u, max u v} ℂ M := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  exact SmoothRep.pullbackFunctor (subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)) ⋙
    normalizedInductionFunctor d ((T).closed_U.preimage continuous_subtype_val)

theorem refinedCoveredInduction_preservesZeroMorphisms :
    letI : TopologicalSpace σ.Extension := D.topology
    (refinedCoveredInductionFunctor.{u, u} B S σ D hn).PreservesZeroMorphisms := by
  let : TopologicalSpace σ.Extension := D.topology
  constructor
  intro A Y
  apply SmoothRep.hom_ext'
  ext f
  rfl

/-- The first adjunction for the covered relative parabolic, in the same
coordinates as the genuine Jacquet quotient of a coarse tensor. -/
def refinedCoveredFirstAdjunction :
    letI : TopologicalSpace σ.Extension := D.topology
    refinedCoveredFineJacquetFunctor.{u, u} B S σ D hn ⊣
      refinedCoveredInductionFunctor.{u, u} B S σ D hn := by
  letI : TopologicalSpace σ.Extension := D.topology
  letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
  letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  letI : LocallyCompactSpace M := coveredLeviLocallyCompactSpace B σ D
  let hU : IsClosed (R : Set M) := (T).closed_U.preimage continuous_subtype_val
  let e := subgroupOfContinuousEquiv (leviPreimage_flatten_le B S σ)
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups R hU
    (refinedCoveredParabolicGeometry B S σ D hn).2
  exact (firstAdjointnessAdjunction.{u, u} d hU hδ).comp
    (SmoothRep.pullbackEquivalence.{u, u, u} e.symm).toAdjunction

section RootIndices

variable {I K : Finset (Fin (r - 1))} (hIK : I ⊆ K)
  {C₀ B₀ : BlockShape r} (hC₀ : kpRootShape r I = C₀) (hB₀ : kpRootShape r K = B₀)
  (hle : leviPreimage C₀ σ ≤ leviPreimage B₀ σ)

include hC₀ hB₀ in
/-- In the identified block coordinates, normalized relative induction
is the induction in the standard Levi family. -/
theorem kpLeviInduction_heq_of_rootShapes :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    HEq (kpLeviInduction.{u, v} σ D hn hIK)
      (leviNormalizedInductionFunctor.{u, v} (isClosed_coveredLevi B₀ σ D) hle
        ((kpParabolicTriple σ D hn C₀).isSemidirectDecomposition.subgroupOf_of_levi_le hle)
        (kpParabolicTriple σ D hn C₀).closed_U) := by
  subst C₀
  subst B₀
  rfl

include hC₀ hB₀ in
/-- In the identified block coordinates, normalized relative Jacquet
restriction is the Jacquet functor in the standard Levi family. -/
theorem kpLeviJacquet_heq_of_rootShapes :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : LocallyCompactSpace (GeneralLinear r F) := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
    letI : NonarchimedeanGroup (GeneralLinear r F) := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    HEq (kpLeviJacquet.{u, v} σ D hn hIK)
      (leviNormalizedJacquetFunctor.{u, v} (isClosed_coveredLevi B₀ σ D) hle
        ((kpParabolicTriple σ D hn C₀).isSemidirectDecomposition.subgroupOf_of_levi_le hle)
        (kpParabolicTriple σ D hn C₀).closed_U) := by
  subst C₀
  subst B₀
  rfl

end RootIndices

/-- The induction for a refinement equals the standard Levi induction
after identifying the two indexing shapes. -/
theorem kpLeviInduction_heq_refinedCoveredInductionFunctor :
    letI : TopologicalSpace σ.Extension := D.topology
    HEq (kpLeviInduction.{u, v} σ D hn (leviRootSubsetEquiv_flatten_subset B S))
      (refinedCoveredInductionFunctor.{u, v} B S σ D hn) :=
  kpLeviInduction_heq_of_rootShapes σ D hn (leviRootSubsetEquiv_flatten_subset B S)
    (kpRootShape_leviRootSubsetEquiv r C) (kpRootShape_leviRootSubsetEquiv r B)
    (leviPreimage_flatten_le B S σ)

/-- The Jacquet functor for a refinement equals the standard Levi
Jacquet functor after identifying the two indexing shapes. -/
theorem kpLeviJacquet_heq_refinedCoveredFineJacquetFunctor :
    letI : TopologicalSpace σ.Extension := D.topology
    HEq (kpLeviJacquet.{u, v} σ D hn (leviRootSubsetEquiv_flatten_subset B S))
      (refinedCoveredFineJacquetFunctor.{u, v} B S σ D hn) :=
  kpLeviJacquet_heq_of_rootShapes σ D hn (leviRootSubsetEquiv_flatten_subset B S)
    (kpRootShape_leviRootSubsetEquiv r C) (kpRootShape_leviRootSubsetEquiv r B)
    (leviPreimage_flatten_le B S σ)

end Langlands.KazhdanPatterson
