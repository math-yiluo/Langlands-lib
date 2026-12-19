import Langlands.Representation.RealReductive.VoganLeviInduced
import Langlands.Representation.RealReductive.VoganCoinducedAdjunction
import Langlands.Representation.RealReductive.VoganCompactTest

/-! # Maps out of enveloping induction from the compact Levi -/

open scoped TensorProduct
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic.LeviInduced
open Langlands.Archimedean.HarishChandraPair ModuleRep Langlands.Algebra UniversalEnvelopingAlgebra
open Langlands.Representation (HasContinuousFiniteOrbits)
open CompactEnvelopingInduction (coefficientAction)
open private intertwines_enveloping from
  Langlands.Representation.RealReductive.CompactEnvelopingInductionUniversalProof
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (E : ModuleRep.{v,u,w} Q.levi.group.compactPair)
  (C : ModuleRep.{v,u,z} Q.intermediatePair)
local notation "L" => Q.levi.group
local notation "B" => Q.levi.group.maximalCompact
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "M" => moduleRep Q E
local notation "H" => E.groupAction.IntertwiningMap C.groupAction

/-- The generators of the induced module. -/
def generator : E.Space →ₗ[ℂ] (M).Space :=
  InducedAlgebraModule.generator (inclusion Q) (coefficientAction E)

theorem generator_group (k : B) (x : E.Space) :
    generator Q E (E.groupAction k x) = (M).groupAction k (generator Q E x) := by
  change tensor Q E 1 _ = groupAction Q E k (tensor Q E 1 x)
  rw [group_tensor,Coinduced.adjoint_apply,map_one]

/-- Evaluation of pair maps on the compact Levi module of generators. -/
def restrict : (M).arrows C →ₗ[ℂ] (H) where
  toFun f := (f.val.comp (generator Q E)).intertwiningMap_of_isIntertwiningMap _ _ (by
    intro k x
    rw [LinearMap.comp_apply,generator_group,LinearMap.comp_apply]
    exact (arrows.intertwines f).1 k _)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem restrict_apply (f : (M).arrows C) (x : E.Space) :
    restrict Q E C f x = f.val (tensor Q E 1 x) := rfl

theorem arrow_tensor (f : (M).arrows C) (a : U) (x : E.Space) :
    f.val (tensor Q E a x) = lift ℂ C.lieAction a (restrict Q E C f x) := by
  let d := InducedAlgebraModule.action (inclusion Q) (coefficientAction E)
  have h (X : R.complexLieAlgebra) (y : space Q E) :
      f.val (d (ι ℂ X) y) = lift ℂ C.lieAction (ι ℂ X) (f.val y) := by
    rw [lift_ι_apply]
    exact (arrows.intertwines f).2 X y
  have he := intertwines_enveloping d (lift ℂ C.lieAction) f.val h a (tensor Q E 1 x)
  rw [show d a (tensor Q E 1 x) = tensor Q E (a * 1) x from
    InducedAlgebraModule.action_tensor _ _ _ _ _,mul_one] at he
  exact he

theorem restrict_injective : Function.Injective (restrict Q E C) := by
  intro f g h
  apply Subtype.ext
  apply InducedAlgebraModule.hom_ext
  intro a x
  change f.val (tensor Q E a x) = g.val (tensor Q E a x)
  rw [arrow_tensor,arrow_tensor,h]

theorem compact_lie (t : H) (Z : (L).kAlgebra) (x : E.Space) :
    t (E.lieAction Z x) = C.lieAction (Q.compactLeviMap Z) (t x) := by
  have hE : (L).IsKTypeDifferential E.groupAction E.lieAction :=
    ⟨E.isGKModule.2.1,E.isGKModule.2.2.1⟩
  have hC : (L).IsKTypeDifferential C.groupAction (C.lieAction.comp Q.compactLeviMap) :=
    ⟨C.isGKModule.2.1,fun γ Y h => C.isGKModule.2.2.1 γ (Q.compactLeviMap Y)
      (Q.leviSection_isGeometric.2 γ Y.val h)⟩
  exact hE.intertwine_lie hC t Z x

set_option maxHeartbeats 600000 in
theorem restrict_surjective : Function.Surjective (restrict Q E C) := by
  intro t
  let d := lift ℂ C.lieAction
  have hgen (Z : (L).kAlgebra) (x : E.Space) :
      t (coefficientAction E (ι ℂ Z) x) = d (inclusion Q (ι ℂ Z)) (t x) := by
    unfold coefficientAction inclusion d
    rw [lift_ι_apply,LieEnvelopingEquiv.map_generator,lift_ι_apply]
    exact compact_lie Q E C t Z x
  have hb (b : UniversalEnvelopingAlgebra ℂ (L).kAlgebra) (x : E.Space) :
      t (coefficientAction E b x) = d (inclusion Q b) (t x) :=
    intertwines_enveloping _ (d.comp (inclusion Q)) t.toLinearMap hgen b x
  let T : (U) ⊗[ℂ] E.Space →ₗ[ℂ] C.Space :=
    TensorProduct.lift d.toLinearMap ∘ₗ TensorProduct.map LinearMap.id t.toLinearMap
  have ht (a : U) (x : E.Space) : T (a ⊗ₜ[ℂ] x) = d a (t x) := by simp [T]
  let S := InducedAlgebraModule.relations (inclusion Q) (coefficientAction E)
  have hk : S ≤ LinearMap.ker T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a,b,x,rfl⟩
    change T _ = 0
    rw [map_sub,ht,ht,map_mul,Module.End.mul_apply,← hb,sub_self]
  let f := S.liftQ T hk
  have hf (a : U) (x : E.Space) : f (tensor Q E a x) = d a (t x) := ht a x
  refine ⟨⟨f,?_,?_⟩,?_⟩
  · intro k
    have h : f.comp (groupAction Q E k) = (C.groupAction k).comp f := by
      apply InducedAlgebraModule.hom_ext
      intro a x
      change f (groupAction Q E k (tensor Q E a x)) = C.groupAction k (f (tensor Q E a x))
      rw [group_tensor,hf,hf,t.isIntertwining]
      exact (Coinduced.adjoint_covariance Q C k a (t x)).symm
    exact LinearMap.congr_fun h
  · intro Z
    have h : f.comp (lieAction Q E Z) = (C.lieAction Z).comp f := by
      apply InducedAlgebraModule.hom_ext
      intro a x
      change f (lieAction Q E Z (tensor Q E a x)) = C.lieAction Z (f (tensor Q E a x))
      rw [lie_tensor,hf,hf,map_mul,Module.End.mul_apply]
      rw [show d (ι ℂ Z) = C.lieAction Z from lift_ι_apply ℂ C.lieAction Z]
    exact LinearMap.congr_fun h
  · ext x
    change f (tensor Q E 1 x) = t x
    rw [hf,map_one,Module.End.one_apply]

/-- The adjunction with restriction to the compact Levi group. -/
def arrowEquiv : (M).arrows C ≃ₗ[ℂ] (H) :=
  LinearEquiv.ofBijective _ ⟨restrict_injective Q E C,restrict_surjective Q E C⟩

theorem arrowEquiv_apply (f : (M).arrows C) (x : E.Space) :
    arrowEquiv Q E C f x = f.val (generator Q E x) := rfl

theorem projective : IsProjectiveTest.{v,u,max u w,z} (M) := by
  intro X Y p hp f hr
  let t := restrict Q E Y f
  let : CompactSpace (B) := isCompact_iff_compactSpace.mp (L).isCompact_maximalCompact
  let : X.groupAction.IsSemisimpleRepresentation :=
    HasContinuousFiniteOrbits.isSemisimple ⟨X.isGKModule.1,X.isGKModule.2.1⟩
  obtain ⟨s,hs,he⟩ := Zuckerman.lift_of_semisimple E.groupAction X.groupAction Y.groupAction
    p hp.1 t.toLinearMap t.isIntertwining (fun x => hr (generator Q E x))
  let r := s.intertwiningMap_of_isIntertwiningMap _ _ hs
  obtain ⟨g,hg⟩ := restrict_surjective Q E X r
  have h : restrict Q E Y (hp.post _ g) = t := by
    ext x
    change p (restrict Q E X g x) = t x
    rw [hg]
    exact he x
  exact ⟨g,congrArg Subtype.val (restrict_injective Q E Y (show restrict Q E Y (hp.post _ g) =
    restrict Q E Y f from h))⟩

end Langlands.RealReductive.VoganThetaParabolic.LeviInduced
