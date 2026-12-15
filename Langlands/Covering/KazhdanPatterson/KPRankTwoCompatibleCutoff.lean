import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelCutoff
import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncationEstimate

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions

section Family
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B" => fam.bot

omit [NumberField F] in
/-- The unique relative simple root at the minimal member is the unique ambient simple root. -/
theorem simpleRoots_singleton (α : fam.relativeSimpleRoots B)
    (hα : ∀ β : fam.relativeSimpleRoots B, β = α) :
    simpleRelativeRoots fam.i fam.ν = {α.val} := by
  classical
  have : Mono fam.i.hom.hom.left := fam.maximalSplit.isSplitSubtorus.mono
  have he (x : characterLattice fam.T) : x ∈ fam.relativeSimpleRoots B ↔ x ∈ simpleRelativeRoots fam.i fam.ν := by
    rw [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter, ArthurTruncation.mem_simpleFinset]
    exact and_iff_left (Set.notMem_empty _)
  exact Set.Subset.antisymm (fun x hx => Set.mem_singleton_iff.mpr
    (congrArg Subtype.val (hα ⟨x, (he x).mpr hx⟩))) (Set.singleton_subset_iff.mpr ((he _).mp α.property))

variable [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

/-- A maximal compact common to all standard Iwasawa decompositions suffices for the
rank-one expansion of the continuous diagonal on compact cutoffs. -/
theorem rankOneCutoff (α : fam.relativeSimpleRoots B) (hα : ∀ β : fam.relativeSimpleRoots B, β = α)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) (hk : IsMaximalCompactSubgroup F G K) :
    MinimalCutoffExpansion fam hK rho hs hc α := by
  refine minimalCutoffExpansion fam hK rho hs hc α hN hr hk
    (minimalPlancherel fam hK rho hs hc α hα hN hr hk ?_)
  have ha := simpleRoots_singleton fam α hα
  refine discrete_orthogonal_of_two_parabolics fam hK rho hs hc hk hr ?_ ?_
  · intro he
    have he' : ∅ = simpleRelativeRoots fam.i fam.ν := congrArg Subtype.val he
    rw [ha] at he'
    exact Set.singleton_ne_empty α.val he'.symm
  · intro J
    rcases J.val.eq_empty_or_nonempty with h | ⟨β, hβ⟩
    · exact Or.inl (Subtype.ext h)
    right
    refine le_antisymm (fam.le_top J) ?_
    change simpleRelativeRoots fam.i fam.ν ⊆ J.val
    have hβ' := J.property hβ
    rw [ha] at hβ'
    exact ha.le.trans (Set.singleton_subset_iff.mpr ((Set.mem_singleton_iff.mp hβ') ▸ hβ))

end Family

section Standard
open Langlands.Aubert.General.RepresentedParabolic
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) {K : Subgroup (AdelicGroupPoints F G)}
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν

/-- Convert the Iwasawa hypothesis from finite sets of simple roots to the corresponding
standard parabolic family. -/
theorem familyIwasawa (hK : ∀ S : AI, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K) :
    ∀ J, IsIwasawaCompact ((Fam).p J) K := by
  classical
  intro J
  let S : AI := ⟨(ArthurTruncation.simpleFinset ν hG hi).filter (· ∈ J.val),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
  have he : S.roots = J.val := by
    ext x
    change x ∈ (ArthurTruncation.simpleFinset ν hG hi).filter (· ∈ J.val) ↔ _
    rw [Finset.mem_filter, ArthurTruncation.mem_simpleFinset]
    exact and_iff_right_of_imp (fun h => J.property h)
  have h := hK S
  rw [he] at h
  exact h

end Standard
section GLTwo
open Langlands.Aubert.General.RepresentedParabolic
open Langlands.Global.GeneralLinearStandardFamily Langlands.Global.AdelicBlockEisensteinGeometry

private local instance (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

private local instance (F : Type) [Field F] (n : ℕ) :
    LocallyOfFiniteType (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_generalLinear F (Fin n))
  inferInstance

variable (F : Type) [Field F] [NumberField F]
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "𝓕" => family F 2
local notation "std" => MatrixRepresentation.standard (Fin 2) (CommRingCat.of F)

/-- The Borel cutoff formula in the standard representation with Arthur Iwasawa data. -/
def CompatibleBorelCutoff [Fintype (relativeWeylGroup (𝓕).i)]
    {K : Subgroup (AdelicGroupPoints F GLG)}
    (hK : ∀ S : ArthurTruncation.StandardIndex (𝓕).connectedReductive (𝓕).maximalSplit (𝓕).ν,
      IsIwasawaCompact (Standard.parabolicHom (𝓕).i (𝓕).ν S.roots) K)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (GLG).X.hom)
    (hc : AdelicDifferentialCommutator F GLG hs) : Prop :=
    MinimalCutoffExpansion (𝓕) (familyIwasawa (𝓕).connectedReductive (𝓕).maximalSplit (𝓕).generic hK)
      std hs hc (borelRoot F)

/-- At GL₂ the compact in the truncation theorem can be used in the Borel cutoff formula. -/
theorem borelCutoff_of_arthur [Fintype (relativeWeylGroup (𝓕).i)]
    {K : Subgroup (AdelicGroupPoints F GLG)} (hk : IsMaximalCompactSubgroup F GLG K)
    (hK : ∀ S : ArthurTruncation.StandardIndex (𝓕).connectedReductive (𝓕).maximalSplit (𝓕).ν,
      IsIwasawaCompact (Standard.parabolicHom (𝓕).i (𝓕).ν S.roots) K)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (GLG).X.hom)
    (hc : AdelicDifferentialCommutator F GLG hs) :
    CompatibleBorelCutoff F hK hs hc := by
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (GLG).X.left)
    infer_instance
  exact rankOneCutoff (𝓕) _ std hs hc (borelRoot F) (borelRoot_unique F) (by decide) hr hk

end GLTwo
end Langlands.KazhdanPatterson.RankTwoMoments
