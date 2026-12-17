import Langlands.Representation.Archimedean.RealGKSubmodule
import Langlands.Representation.Archimedean.RealSwapSurjectiveProof
import Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionSubquotient
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness

/-! # Recognizing a full generalized central block by a subquotient -/

noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open scoped MonoidAlgebra
namespace Langlands.RealReductive.GKModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- The same module viewed as a representation of the Harish-Chandra pair. -/
abbrev toPairModule (X : GKModule.{u,v,w} R) : ModuleRep.{v,u,w} R.harishChandraPair where
  Space := X.Space
  groupAction := X.compactAction
  lieAction := X.lieAction
  isGKModule := X.compatible

private theorem compactSection {X Y : ModuleRep.{v,u,w} R.harishChandraPair}
    (q : X.Space →ₗ[ℂ] Y.Space) (hq : X.Intertwines Y q) (hs : Function.Surjective q) :
    ∃ s : Y.Space →ₗ[ℂ] X.Space,
      (∀ k y, s (Y.groupAction k y) = X.groupAction k (s y)) ∧ ∀ y, q (s y) = y := by
  let qK := q.intertwiningMap_of_isIntertwiningMap X.groupAction Y.groupAction hq.1
  let q' := Representation.IntertwiningMap.equivLinearMapAsModule _ _ qK
  let : IsSemisimpleModule ℂ[R.maximalCompact] X.groupAction.asModule :=
    Langlands.KFiniteDual.isSemisimpleModule X.isGKModule.1 X.isGKModule.2.1
  obtain ⟨s', hs'⟩ := IsSemisimpleModule.lifting_property q'
    (show Function.Surjective q' from hs) LinearMap.id
  let s := (Representation.IntertwiningMap.equivLinearMapAsModule Y.groupAction X.groupAction).symm s'
  exact ⟨s.toLinearMap, fun k y => LinearMap.congr_fun (s.isIntertwining' k) y,
    fun y => LinearMap.congr_fun hs' y⟩

variable {V Y : GKModule.{u,v,w} R} {χ : R.envelopingCenter → ℂ} {hI : R.IsInnerType}

/-- A subquotient concentrated in one generalized central character embeds into
that block on restriction to the maximal compact subgroup. -/
theorem exists_compactInjection_generalizedCentralBlock (hI : R.IsInnerType)
    (hV : V.IsAdmissible) (hY : Y.IsAdmissible)
    (hχ : ∀ y, y ∈ generalizedEigenspace Y.lieAction χ)
    (ho : Y.toPairModule.OccursAsSubquotient V.toPairModule) :
    ∃ a : Y.Space →ₗ[ℂ] (V.generalizedCentralBlock χ hI).Space,
      (∀ k y, a (Y.compactAction k y) = (V.generalizedCentralBlock χ hI).compactAction k (a y)) ∧
        Function.Injective a := by
  obtain ⟨T, j, q, hj, hi, hq, hs⟩ := ho
  obtain ⟨s, hsk, hqs⟩ := compactSection q hq hs
  have ha : IsAdmissibleGKModule T.groupAction := IsAdmissibleGKModule.of_injective
    (show IsAdmissibleGKModule V.compactAction from hV) ⟨j, fun k => LinearMap.ext (hj.1 k)⟩ hi
  have hZ : ∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter, R.envelopingAdjoint (k : G) z = z :=
    fun k z hz => innerTypeEnvelopingCenter A G R hI (k : G) z hz
  have t := isEnvelopingCenterFinite_of_admissible R T.isGKModule ha hZ
  have v := isEnvelopingCenterFinite_of_admissible R V.compatible hV hZ
  have r := isEnvelopingCenterFinite_of_admissible R Y.compatible hY hZ
  let p := generalizedEigenspaceProjection χ v
  let b := generalizedEigenspaceProjection χ t
  have hjb (x : T.Space) : (p (j x) : V.Space) = j (b x) :=
    generalizedEigenspaceProjection_apply_map χ t v j
      (fun z y => lift_apply_map_of_intertwines _ _ _ hj.2 z y) x
  have hqb (y : Y.Space) : q (b (s y)) = y := by
    have eq := generalizedEigenspaceProjection_apply_map χ t r q
      (fun z x => lift_apply_map_of_intertwines _ _ _ hq.2 z x) (s y)
    rw [hqs] at eq
    exact eq.symm.trans (congrArg Subtype.val
      (generalizedEigenspaceProjection_subtype χ r ⟨y, hχ y⟩))
  refine ⟨p.comp (j.comp s), ?_, ?_⟩
  · intro k y
    exact (congrArg (fun z => p (j z)) (hsk k y)).trans
      ((congrArg p (hj.1 k _)).trans ((isIntertwiner_generalizedEigenspaceProjection V χ hI v).1 k _))
  · intro x y h
    have eq : (p (j (s x)) : V.Space) = (p (j (s y)) : V.Space) := congrArg Subtype.val h
    rw [hjb, hjb] at eq
    exact (hqb x).symm.trans ((congrArg q (hi eq)).trans (hqb y))

/-- A joint injection of a generalized central block into an admissible
subquotient supported at the same character gives an equivalence. -/
theorem isEquivalent_generalizedCentralBlock_of_subquotient
    (hV : V.IsAdmissible) (hY : Y.IsAdmissible)
    (hχ : ∀ y, y ∈ generalizedEigenspace Y.lieAction χ)
    (ho : Y.toPairModule.OccursAsSubquotient V.toPairModule)
    {f : (V.generalizedCentralBlock χ hI).Space →ₗ[ℂ] Y.Space}
    (hf : (V.generalizedCentralBlock χ hI).IsIntertwiner Y f) (hi : Function.Injective f) :
    (V.generalizedCentralBlock χ hI).IsEquivalent Y := by
  obtain ⟨a, ha, hai⟩ := exists_compactInjection_generalizedCentralBlock hI hV hY hχ ho
  have hb : IsAdmissibleGKModule (V.generalizedCentralBlock χ hI).compactAction :=
    IsAdmissibleGKModule.of_injective (show IsAdmissibleGKModule Y.compactAction from hY)
      ⟨f, fun k => LinearMap.ext (hf.1 k)⟩ hi
  have hs := RealSwapSurjective.surjective_of_injective hb
    (show IsAdmissibleGKModule Y.compactAction from hY) Y.compatible.1 Y.compatible.2.1
    f hf.1 hi a ha hai
  exact ⟨LinearEquiv.ofBijective f ⟨hi, hs⟩, hf⟩

end Langlands.RealReductive.GKModule
