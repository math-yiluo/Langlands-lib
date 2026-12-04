import Langlands.Covering.KazhdanPatterson.KPLeviVanishingModulusBalance
import Langlands.Representation.Aubert.General.GroupTransport

/-! # Comparison of arbitrary orbit grades with covered Levi functors -/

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
  {I J K : Finset (Fin (r - 1))}

local notation "Ṁ" I:max => kpStandardLevi σ I
local notation "P̃" I:max => kpStandardParabolic σ I
local notation "Ũ" I:max => kpStandardUnipotent σ D hn I
local notation "A" => (kpStandardLevi σ K)
local notation "M" => (Subgroup.subgroupOf (Ṁ I) A)
local notation "L" => (Subgroup.subgroupOf (Ṁ J) A)
local notation "R" B:max => (Subgroup.subgroupOf (Subgroup.subgroupOf (P̃ B) A) L)
local notation "M₁" B:max => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ṁ B) A) L)
local notation "U₁" B:max => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ũ B) A) L)
local notation "M₂" B:max => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ṁ B) A) M)
local notation "N₂" B:max => (Subgroup.subgroupOf (Subgroup.subgroupOf (Ũ B) A) M)

/-- Inverse conjugation by the lift identifies the Levi `M̃_{J_w}` of the orbit's target
parabolic with the Levi `M̃_{I_w}` of the standard parabolic of `M̃_I` with roots `I_w`. -/
def kpLeviVanishingLeviEquiv (hIK : I ⊆ K) (hJK : J ⊆ K) (w : KPLeviMinimalReps I J K) :
    letI : TopologicalSpace σ.Extension := D.topology
    M₁ (conjugateRoots (vanishingRoots I J w.val) w.val) ≃ₜ*
      M₂ (vanishingRoots I J w.val) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let Iw := vanishingRoots I J w.val
  let B := conjugateRoots Iw w.val
  let e : (M₁ B) ≃ₜ* (Ṁ B).subgroupOf (Ṁ J) :=
    GroupTransport.subgroupEquiv (subgroupOfContinuousEquiv (kpStandardLevi_mono σ hJK))
      (fun _ => Iff.rfl)
  let eB := subgroupOfContinuousEquiv
    (kpStandardLevi_mono σ (conjugateRoots_vanishingRoots_subset (I := I) (J := J) (w := w.val)))
  let cg := conjugationEquiv (kpPermutationLift σ w.val)
    (kpLeviRepresentative_vanishingConjugation σ w)
  let eIw := subgroupOfContinuousEquiv (kpStandardLevi_mono σ (vanishingRoots_subset (I := I)
    (J := J) (w := w.val)))
  let f : (M₂ Iw) ≃ₜ* (Ṁ Iw).subgroupOf (Ṁ I) :=
    GroupTransport.subgroupEquiv (subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK))
      (fun _ => Iff.rfl)
  exact ((e.trans eB).trans cg).trans (eIw.symm.trans f.symm)

theorem kpLeviVanishingLeviEquiv_val (hIK : I ⊆ K) (hJK : J ⊆ K) (w : KPLeviMinimalReps I J K)
    (x : M₁ (conjugateRoots (vanishingRoots I J w.val) w.val)) :
    letI : TopologicalSpace σ.Extension := D.topology
    (((kpLeviVanishingLeviEquiv σ D hIK hJK w x : M) : A)) =
      (kpLeviRepresentative σ I J K w)⁻¹ * (x : L) * kpLeviRepresentative σ I J K w :=
  rfl

/-- The standard parabolic of `M̃_I` with roots `B ⊆ I`, as a subgroup of the source Levi
inside the ambient Levi. -/
theorem kpLevi_sourceNestedSemidirectDecomposition (hIK : I ⊆ K) {B : Finset (Fin (r - 1))}
    (hBI : B ⊆ I) :
    IsSemidirectDecomposition (((P̃ B).subgroupOf A).subgroupOf M) (M₂ B) (N₂ B) :=
  kpLevi_nestedSemidirectDecomposition σ D hn hIK hBI

/-- The radical `Ũ_B ∩ M̃_I` is closed in the source Levi inside the ambient Levi. -/
theorem kpLevi_sourceNestedRadical_isClosed (B : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    IsClosed ((N₂ B : Subgroup M) : Set M) := by
  let : TopologicalSpace σ.Extension := D.topology
  exact ((kpStandardUnipotent_isClosed σ D hn B).preimage continuous_subtype_val).preimage
    continuous_subtype_val

/-- The radical `Ũ_B ∩ M̃_I` is a limit of compact subgroups of the source Levi inside the
ambient Levi. -/
theorem kpLevi_sourceNestedRadical_isLimitOfCompactSubgroups (B : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    Jacquet.Localization.IsLimitOfCompactSubgroups (N₂ B) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact isLimitOfCompactSubgroups_subgroupOf _ _
    ((kpStandardLevi_isClosed σ D hn I).preimage continuous_subtype_val)
    (kpStandardUnipotent_subgroupOf_isLimitOfCompactSubgroups σ D hn B K)

set_option maxHeartbeats 2400000 in
/-- Normalized induction for the orbit's target parabolic of the transported normalized Jacquet
module along `Ũ_{I_w} ∩ M̃_I`, carried out of the ambient Levi, gives covered Levi induction of
the conjugate of the covered Levi Jacquet module. -/
def kpLevi_vanishingInductionIso (hIK : I ⊆ K) (hJK : J ⊆ K) (w : KPLeviMinimalReps I J K)
    (dR : IsSemidirectDecomposition (R (conjugateRoots (vanishingRoots I J w.val) w.val))
      (M₁ (conjugateRoots (vanishingRoots I J w.val) w.val))
      (U₁ (conjugateRoots (vanishingRoots I J w.val) w.val))) :
    letI : TopologicalSpace σ.Extension := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup A := (kpStandardLevi_topology σ D hn K).1
    letI : LocallyCompactSpace A := (kpStandardLevi_topology σ D hn K).2.1
    letI : LocallyCompactSpace L :=
      ((kpStandardLevi_isClosed σ D hn J).preimage continuous_subtype_val).locallyCompactSpace
    letI : LocallyCompactSpace M :=
      ((kpStandardLevi_isClosed σ D hn I).preimage continuous_subtype_val).locallyCompactSpace
    ∀ (hU₁ : IsClosed (U₁ (conjugateRoots (vanishingRoots I J w.val) w.val) : Set L))
      (hN₂ : IsClosed ((N₂ (vanishingRoots I J w.val) : Subgroup M) : Set M))
      (hM₂ : M₂ (vanishingRoots I J w.val) ≤
        Subgroup.normalizer ((N₂ (vanishingRoots I J w.val) : Subgroup M) : Set M))
      (ρ : SmoothRep.{0, u, u} ℂ (Ṁ I)),
      (SmoothRep.pullbackFunctor (subgroupOfContinuousEquiv (kpStandardLevi_mono σ hJK)).symm).obj
        ((normalizedInductionFunctor dR hU₁).obj
          ((SmoothRep.pullbackFunctor (kpLeviVanishingLeviEquiv σ D hIK hJK w)).obj
            ((normalizedJacquetFunctor (N₂ (vanishingRoots I J w.val))
              (M₂ (vanishingRoots I J w.val)) hN₂ hM₂).obj
              ((SmoothRep.pullbackFunctor
                (subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK))).obj ρ)))) ≅
      (kpLeviInduction σ D hn
        (conjugateRoots_vanishingRoots_subset (I := I) (J := J) (w := w.val))).obj
        ((conjugationFunctor (kpPermutationLift σ w.val)
          (kpLeviRepresentative_vanishingConjugation σ w)).obj
          ((kpLeviJacquet σ D hn (vanishingRoots_subset (I := I) (J := J) (w := w.val))).obj
            ρ)) := by
  let : TopologicalSpace σ.Extension := D.topology
  have : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have : NonarchimedeanGroup A := (kpStandardLevi_topology σ D hn K).1
  have : LocallyCompactSpace A := (kpStandardLevi_topology σ D hn K).2.1
  have : LocallyCompactSpace L :=
    ((kpStandardLevi_isClosed σ D hn J).preimage continuous_subtype_val).locallyCompactSpace
  have : LocallyCompactSpace M :=
    ((kpStandardLevi_isClosed σ D hn I).preimage continuous_subtype_val).locallyCompactSpace
  intro hU₁ hN₂ hM₂ ρ
  let Iw := vanishingRoots I J w.val
  let B := conjugateRoots Iw w.val
  have hBJ : B ⊆ J := conjugateRoots_vanishingRoots_subset
  have hIwI : Iw ⊆ I := vanishingRoots_subset
  have : NonarchimedeanGroup (Ṁ J) := (kpStandardLevi_topology σ D hn J).1
  have : LocallyCompactSpace (Ṁ J) := (kpStandardLevi_topology σ D hn J).2.1
  have : NonarchimedeanGroup (Ṁ I) := (kpStandardLevi_topology σ D hn I).1
  have : LocallyCompactSpace (Ṁ I) := (kpStandardLevi_topology σ D hn I).2.1
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hBJ
  have hc : IsClosed ((Ũ B).subgroupOf (Ṁ J) : Set (Ṁ J)) :=
    (kpStandardUnipotent_isClosed σ D hn B).preimage continuous_subtype_val
  let dI := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIwI
  have hcI : IsClosed ((Ũ Iw).subgroupOf (Ṁ I) : Set (Ṁ I)) :=
    (kpStandardUnipotent_isClosed σ D hn Iw).preimage continuous_subtype_val
  let dN := kpLevi_sourceNestedSemidirectDecomposition σ D hn hIK hIwI
  let eI := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hIK)
  let eJ := subgroupOfContinuousEquiv (kpStandardLevi_mono σ hJK)
  have hR (x : Ṁ J) : x ∈ (P̃ B).subgroupOf (Ṁ J) ↔ eJ.symm x ∈ R B := Iff.rfl
  have hM (x : Ṁ J) : x ∈ (Ṁ B).subgroupOf (Ṁ J) ↔ eJ.symm x ∈ M₁ B := Iff.rfl
  have hU (x : Ṁ J) : x ∈ (Ũ B).subgroupOf (Ṁ J) ↔ eJ.symm x ∈ U₁ B := Iff.rfl
  have hMI (x : M) : x ∈ M₂ Iw ↔ eI x ∈ (Ṁ Iw).subgroupOf (Ṁ I) := Iff.rfl
  have hUI (x : M) : x ∈ N₂ Iw ↔ eI x ∈ (Ũ Iw).subgroupOf (Ṁ I) := Iff.rfl
  let jac := GroupTransport.jacquetIsoApp dI dN eI hMI hUI hcI hN₂ ρ
  refine GroupTransport.inductionIsoApp dR d eJ.symm hR hM hU hU₁ hc _ ≪≫
    (normalizedInductionFunctor d hc).mapIso ?_
  refine (SmoothRep.pullbackFunctor (GroupTransport.subgroupEquiv eJ.symm hM)).mapIso
    ((SmoothRep.pullbackFunctor (kpLeviVanishingLeviEquiv σ D hIK hJK w)).mapIso jac.symm) ≪≫ ?_
  refine SmoothRep.mkIso (Representation.Equiv.mk (LinearEquiv.refl ℂ _) ?_)
  intro x
  apply LinearMap.ext
  intro v
  rfl

end Langlands.KazhdanPatterson
