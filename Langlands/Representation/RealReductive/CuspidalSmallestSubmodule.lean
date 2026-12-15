import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Representation.RealReductive.CuspidalStagesSubrepresentation
import Langlands.Representation.RealReductive.CuspidalStagesPairModule
import Langlands.Representation.RealReductive.ZeroGroupHarishChandraModule

/-! # Detecting automorphisms on the smallest nonzero submodule -/

noncomputable section
universe u v w
namespace Langlands.Archimedean.HarishChandraPair.ModuleRep
open FiniteVectors
attribute [local instance 100] LieRing.ofAssociativeRing
variable {K : Type u} [Group K] [TopologicalSpace K]
  {L : Type v} [LieRing L] [LieAlgebra ℂ L] {P : HarishChandraPair K L}
  {X : ModuleRep.{u,v,w} P}

/-- A nonzero submodule contained in every nonzero submodule. -/
structure SmallestSubmodule (Y : ModuleRep.{u,v,w} P) where
  space : GKStableSubspaces Y.groupAction Y.lieAction
  ne_bot : space ≠ ⊥
  least : ∀ U : GKStableSubspaces Y.groupAction Y.lieAction, U ≠ ⊥ → space ≤ U

/-- On an admissible pair module, an injective endomorphism is onto on each
finite-dimensional space of maps from a compact orbit span. -/
theorem surjective_of_injective (ha : IsAdmissibleGKModule X.groupAction)
    {f : Module.End ℂ X.Space} (hf : X.Intertwines X f) (hi : Function.Injective f) :
    Function.Surjective f := by
  intro x
  let S := orbitSubrepresentation X.groupAction x
  let : FiniteDimensional ℂ S.toSubmodule := X.isGKModule.1 x
  have hc (y : S.toSubmodule) (l : Module.Dual ℂ S.toSubmodule) :
      Continuous fun k => l (S.toRepresentation k y) := by
    obtain ⟨g,hg⟩ := LinearMap.exists_extend l
    rw [← hg]
    exact X.isGKModule.2.1 y g
  let := finiteDimensional_intertwiningMap_of_isAdmissible S.toRepresentation X.groupAction hc ha
  let F := f.intertwiningMap_of_isIntertwiningMap X.groupAction X.groupAction hf.1
  let T := Representation.IntertwiningMap.llcomp S.toRepresentation X.groupAction X.groupAction F
  have ht : Function.Injective T := by
    intro g h e
    exact Representation.IntertwiningMap.ext (LinearMap.ext fun y =>
      hi (congrArg (fun t : S.toRepresentation.IntertwiningMap X.groupAction => t y) e))
  let j := S.toSubmodule.subtype.intertwiningMap_of_isIntertwiningMap
    S.toRepresentation X.groupAction (fun _ _ => rfl)
  obtain ⟨g,hg⟩ := LinearMap.surjective_of_injective ht j
  let y : S.toSubmodule := ⟨x,self_mem_orbitSpan _ x⟩
  exact ⟨g y,congrArg (fun t : S.toRepresentation.IntertwiningMap X.groupAction => t y) hg⟩

theorem SmallestSubmodule.exists_vector (V : SmallestSubmodule X)
    (ha : IsAdmissibleGKModule X.groupAction) :
    ∃ x : X.Space, x ≠ 0 ∧ ∀ f : Module.End ℂ X.Space, X.Intertwines X f → f x ≠ 0 →
      Function.Bijective f := by
  obtain ⟨x,hx,hne⟩ := V.space.val.ne_bot_iff.mp (fun h => V.ne_bot (Subtype.ext h))
  refine ⟨x,hne,fun f hf hfx => ?_⟩
  let U : GKStableSubspaces X.groupAction X.lieAction := ⟨LinearMap.ker f,by
    refine ⟨fun k y hy => ?_,fun a y hy => ?_⟩
    · rw [LinearMap.mem_ker,hf.1,LinearMap.mem_ker.mp hy,map_zero]
    · rw [LinearMap.mem_ker,hf.2,LinearMap.mem_ker.mp hy,map_zero]⟩
  have hu : U = ⊥ := by
    by_contra h
    exact hfx ((show V.space.val ≤ U.val from V.least U h) hx)
  have hi : Function.Injective f := LinearMap.ker_eq_bot.mp (congrArg Subtype.val hu)
  exact ⟨hi,surjective_of_injective ha hf hi⟩

end Langlands.Archimedean.HarishChandraPair.ModuleRep

namespace Langlands.RealReductive.CuspidalInductionSummands
open Langlands.Archimedean HarishChandraPair ParabolicPair
open private isUnitary_of_temperedInducing from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {P : ParabolicPair R} {ν : P.ComplexDual} {δ : HilbertRepresentation.{v,max v w} P.zeroLeviSubgroup}
  {d : CuspidalInductionStages P δ ν} (S : CuspidalInductionSummands d) (i : Fin S.count)

local notation "Y" => hilbertPairModule R (S.induce i)

theorem smallestSubmodule (hR : R.IsInnerType) :
    IsAdmissibleGKModule (Y).groupAction ∧ Nonempty (ModuleRep.SmallestSubmodule (Y)) := by
  let B := d.refiningParabolic
  let σ := S.outerCoefficient i
  let ξ := d.refiningExponent
  let η := B.hermitianDualExponent ξ
  have hd := S.dual_data i
  have hu := isUnitary_of_temperedInducing B σ hd.1
  have ha := B.isAdmissible_normalizedInduction_of_isIrreducible σ ξ hu hd.1.1
  have hb := B.isAdmissible_normalizedInduction_of_isIrreducible σ η hu hd.1.1
  obtain ⟨e, he⟩ := normalizedInductionHermitianPairing inductionBasicStatement
    normalizedInductionSmoothComparison hR B σ ξ hu hd.1.1
  obtain ⟨_, _, _, ⟨W, _, hw, hmax⟩, _⟩ := langlandsQuotientUniqueFromInputs
    inductionBasicStatement (temperedOppositeIntertwining R) temperedOppositeCoefficientLimit
    hR B σ η hd
  obtain ⟨V, hn, hmin⟩ := hermitianPairingSmallestSubmodule (S.induce i)
    (B.normalizedInduction σ η) ha hb e he W hw hmax
  exact ⟨isAdmissibleGKModule_of_submodule_of_isAdmissibleLC (π := (S.induce i).toFrechet)
    (Y).groupAction (isHarishChandraModuleOf_harishChandra R (S.induce i).toFrechet).1 ha,
    ⟨V,hn,hmin⟩⟩

end Langlands.RealReductive.CuspidalInductionSummands
