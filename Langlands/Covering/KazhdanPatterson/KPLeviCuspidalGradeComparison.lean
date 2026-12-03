import Langlands.Covering.KazhdanPatterson.KPLeviModulusBalance
import Langlands.Representation.Aubert.CorrectedOrbitCutIntegrals
import Langlands.Representation.Aubert.General.GroupTransport
import Langlands.Representation.Aubert.General.ParabolicSupportGradeVanishing
import Langlands.Representation.Intertwining.PQIntegralIdentificationGroup

/-! # Comparison of cuspidal orbit grades with covered Levi functors -/

noncomputable section

open CategoryTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear Aubert.General
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  {I J K B : Finset (Fin (r - 1))}

local notation "Ṁ" I:max => kpStandardLevi σ I
local notation "P̃" I:max => kpStandardParabolic σ I
local notation "Ũ" I:max => kpStandardUnipotent σ D hn I
local notation "A" => (kpStandardLevi σ K)
local notation "M" => (Subgroup.subgroupOf (Ṁ I) A)
local notation "L" => (Subgroup.subgroupOf (Ṁ J) A)
local notation "R" B:max => (Subgroup.subgroupOf (Subgroup.subgroupOf (P̃ B) A) L)
local notation "M₁" B:max => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ṁ B) A) L)
local notation "U₁" B:max => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ũ B) A) L)
local notation "N" B:max => (Subgroup.subgroupOf (Ũ B) A ⊓ M : Subgroup A)
local notation "eL" h:max => (subgroupOfContinuousEquiv (kpStandardLevi_mono σ h))

/-- The vanishing radical, viewed in the ambient covered Levi, has compact containment. -/
theorem kpLevi_vanishingRadical_isLimitOfCompactSubgroups (B : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups (N B) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have hN : IsClosed (N B : Set A) :=
    ((kpStandardUnipotent_isClosed σ D hn B).preimage continuous_subtype_val).inter
      ((kpStandardLevi_isClosed σ D hn I).preimage continuous_subtype_val)
  exact IntegralIdentification.isLimitOfCompactSubgroups_of_le inf_le_left hN
    (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn B K)

/-- A zero normalized Jacquet module inside the source Levi gives vanishing of the
coinvariants by the same radical in its realization inside the ambient Levi. -/
theorem kpLevi_mem_coinvariants_ker_of_jacquet_zero (hIK : I ⊆ K) (hBI : B ⊆ I) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ (ρ : SmoothRep.{0, u, u} ℂ (Ṁ I)),
      Subsingleton ((kpLeviJacquet σ D hn hBI).obj ρ) →
      ∀ v : (SmoothRep.pullbackFunctor (eL hIK)).obj ρ,
        v ∈ Representation.Coinvariants.ker
          (((SmoothRep.pullbackFunctor (eL hIK)).obj ρ).representation.comp
            ((N B).subgroupOf M).subtype) := by
  let : TopologicalSpace σ.Extension := D.topology
  intro ρ h v
  let W := (Ũ B).subgroupOf (Ṁ I)
  change Subsingleton (Jacquet.Localization.Coinvariants ρ.representation W 1) at h
  have hv : v ∈ Representation.Coinvariants.ker (ρ.representation.comp W.subtype) := by
    have h0 := (Jacquet.Localization.mk_eq_zero ρ.representation W 1 v).mp
      (@Subsingleton.elim _ h _ _)
    rwa [Jacquet.Localization.relations_one] at h0
  change v ∈ Representation.Coinvariants.ker
    ((ρ.representation.comp (eL hIK).toMonoidHom).comp ((N B).subgroupOf M).subtype)
  refine Induction.coinvariants_ker_comp_le_of_range₂ ρ.representation W.subtype
    (eL hIK).toMonoidHom ((N B).subgroupOf M).subtype (fun x => ?_) hv
  exact ⟨⟨⟨⟨x.val.val, kpStandardLevi_mono σ hIK x.val.2⟩, x.val.2⟩, x.2, x.val.2⟩, rfl⟩

/-- The parabolic of the survivor as a subgroup of the target Levi inside the ambient Levi. -/
theorem kpLevi_nestedSemidirectDecomposition (hJK : J ⊆ K) (hBJ : B ⊆ J) :
    IsSemidirectDecomposition (R B) (M₁ B) (U₁ B) :=
  (kpStandard_isSemidirectDecomposition_of_subset σ D hn (hBJ.trans hJK)).subgroupOf_of_levi_le
    (fun _ hx => kpStandardLevi_mono σ hBJ hx)

include hn in
/-- The survivor parabolic has compact quotient in the target Levi. -/
theorem kpLevi_nestedParabolic_compactQuotient (hJK : J ⊆ K) (hBJ : B ⊆ J) :
    letI : TopologicalSpace σ.Extension := D.topology
    CompactSpace (Induction.LeftQuotient (R B)) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : CompactSpace (Induction.LeftQuotient ((P̃ B).subgroupOf (Ṁ J))) :=
    kpStandardParabolic_subgroupOf_compactQuotient σ D hn hBJ
  exact (QuotientIntegration.leftQuotientHomeomorph (eL hJK)
    (R B) ((P̃ B).subgroupOf (Ṁ J)) (fun _ => Iff.rfl)).symm.compactSpace

/-- Inverse conjugation identifies the survivor's refined Levi with the inducing Levi. -/
def kpLeviSurvivorLeviEquiv (hIK : I ⊆ K) (hJK : J ⊆ K)
    (w : KPLeviMinimalReps I J K) (hs : BlocksInto I J w.val) :
    letI : TopologicalSpace σ.Extension := D.topology
    M₁ (conjugateRoots I w.val) ≃ₜ* M := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let B := conjugateRoots I w.val
  let e : (M₁ B) ≃ₜ* (Ṁ B).subgroupOf (Ṁ J) :=
    GroupTransport.subgroupEquiv (eL hJK) (fun _ => Iff.rfl)
  let eB := subgroupOfContinuousEquiv (kpStandardLevi_mono σ (conjugateRoots_subset hs))
  let c := conjugationEquiv (kpPermutationLift σ w.val) (kpLeviRepresentative_conjugation σ w hs)
  exact ((e.trans eB).trans c).trans (eL hIK).symm

theorem kpLeviSurvivorLeviEquiv_val (hIK : I ⊆ K) (hJK : J ⊆ K)
    (w : KPLeviMinimalReps I J K) (hs : BlocksInto I J w.val) (x : M₁ (conjugateRoots I w.val)) :
    letI : TopologicalSpace σ.Extension := D.topology
    (kpLeviSurvivorLeviEquiv σ D hIK hJK w hs x).val =
      (kpLeviRepresentative σ I J K w)⁻¹ * x.val.val * kpLeviRepresentative σ I J K w :=
  rfl

set_option maxHeartbeats 2400000 in
/-- Normalized induction for the survivor's target parabolic, transported out of the
ambient Levi, gives covered Levi induction of the conjugate representation. -/
def kpLevi_survivorInductionIso (hIK : I ⊆ K) (hJK : J ⊆ K)
    (w : KPLeviMinimalReps I J K) (hs : BlocksInto I J w.val)
    (dR : IsSemidirectDecomposition (R (conjugateRoots I w.val))
      (M₁ (conjugateRoots I w.val)) (U₁ (conjugateRoots I w.val))) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup A := (kpStandardLevi_topology σ D hn K).1
    letI : LocallyCompactSpace A := (kpStandardLevi_topology σ D hn K).2.1
    letI : LocallyCompactSpace L :=
      ((kpStandardLevi_isClosed σ D hn J).preimage continuous_subtype_val).locallyCompactSpace
    ∀ (hU₁ : IsClosed (U₁ (conjugateRoots I w.val) : Set L))
      (ρ : SmoothRep.{0, u, u} ℂ (Ṁ I)),
      (SmoothRep.pullbackFunctor (eL hJK).symm).obj ((normalizedInductionFunctor dR hU₁).obj
        ((SmoothRep.pullbackFunctor (kpLeviSurvivorLeviEquiv σ D hIK hJK w hs)).obj
          ((SmoothRep.pullbackFunctor (eL hIK)).obj ρ))) ≅
      (kpLeviInduction σ D hn (conjugateRoots_subset hs)).obj
        ((conjugationFunctor (kpPermutationLift σ w.val)
          (kpLeviRepresentative_conjugation σ w hs)).obj ρ) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : NonarchimedeanGroup A := (kpStandardLevi_topology σ D hn K).1
  have : LocallyCompactSpace A := (kpStandardLevi_topology σ D hn K).2.1
  have : LocallyCompactSpace L :=
    ((kpStandardLevi_isClosed σ D hn J).preimage continuous_subtype_val).locallyCompactSpace
  intro hU₁ ρ
  let B := conjugateRoots I w.val
  have hBJ : B ⊆ J := conjugateRoots_subset hs
  have : NonarchimedeanGroup (Ṁ J) := (kpStandardLevi_topology σ D hn J).1
  have : LocallyCompactSpace (Ṁ J) := (kpStandardLevi_topology σ D hn J).2.1
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hBJ
  have hc : IsClosed ((Ũ B).subgroupOf (Ṁ J) : Set (Ṁ J)) :=
    (kpStandardUnipotent_isClosed σ D hn B).preimage continuous_subtype_val
  let C := (SmoothRep.pullbackFunctor (kpLeviSurvivorLeviEquiv σ D hIK hJK w hs)).obj
    ((SmoothRep.pullbackFunctor (eL hIK)).obj ρ)
  have hR (x : Ṁ J) : x ∈ (P̃ B).subgroupOf (Ṁ J) ↔ (eL hJK).symm x ∈ R B := Iff.rfl
  have hM (x : Ṁ J) : x ∈ (Ṁ B).subgroupOf (Ṁ J) ↔ (eL hJK).symm x ∈ M₁ B := Iff.rfl
  have hU (x : Ṁ J) : x ∈ (Ũ B).subgroupOf (Ṁ J) ↔ (eL hJK).symm x ∈ U₁ B := Iff.rfl
  refine GroupTransport.inductionIsoApp dR d (eL hJK).symm hR hM hU hU₁ hc C ≪≫
    (normalizedInductionFunctor d hc).mapIso ?_
  refine SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ ρ) ?_)
  intro x
  apply LinearMap.ext
  intro v
  rfl

end Langlands.KazhdanPatterson
