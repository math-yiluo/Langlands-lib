import Langlands.Representation.RealReductive.VoganMixedParabolic
import Langlands.Representation.RealReductive.VoganCoinducedAction

/-! # Extending a Levi module by an action of the nilradical -/

noncomputable section
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R)

/-- The nilradical viewed as a Levi module. -/
abbrev leviNil := Q.nilModule.restrictAlong Q.leviSection Q.leviSection_isGeometric

def nilBracket (N M : Q.nilradical) : Q.nilradical := Q.nilLieAction N.val M

theorem nilBracket_group (k : Q.levi.group.maximalCompact) (N M : Q.nilradical) :
    Q.leviNil.groupAction k (Q.nilBracket N M) =
      Q.nilBracket (Q.leviNil.groupAction k N) (Q.leviNil.groupAction k M) :=
  Subtype.ext (Q.parabolicPair.ad_lie k N.val M.val)

theorem nilBracket_lie (X : Q.levi.group.complexLieAlgebra) (N M : Q.nilradical) :
    Q.leviNil.lieAction X (Q.nilBracket N M) =
      Q.nilBracket (Q.leviNil.lieAction X N) M + Q.nilBracket N (Q.leviNil.lieAction X M) :=
  Subtype.ext (leibniz_lie (Q.leviToLie X) N.val M.val)

/-- Projection along the section of the Levi. -/
def nilComponent : Q.lie →ₗ[ℂ] Q.nilradical :=
  (LinearMap.id - Q.leviToLie.toLinearMap.comp Q.projection.toLinearMap).codRestrict
    Q.nilradical fun X => by
      change Q.projection (X - Q.leviToLie (Q.projection X)) = 0
      rw [map_sub,Q.projection_leviToLie,sub_self]

@[simp] theorem nilComponent_levi (X : Q.levi.group.complexLieAlgebra) :
    Q.nilComponent (Q.leviToLie X) = 0 := by
  apply Subtype.ext
  change Q.leviToLie X - Q.leviToLie (Q.projection (Q.leviToLie X)) = 0
  rw [Q.projection_leviToLie,sub_self]

@[simp] theorem nilComponent_nil (N : Q.nilradical) : Q.nilComponent N.val = N := by
  apply Subtype.ext
  change N.val - Q.leviToLie (Q.projection N.val) = N.val
  rw [show Q.projection N.val = 0 from N.prop,map_zero,sub_zero]

theorem nilComponent_tangent {γ : ℝ → Q.levi.group.maximalCompact} {X : Q.lie}
    (h : Q.parabolicPair.IsTangent γ X) : Q.nilComponent X = 0 := by
  obtain ⟨_,Y,he,_⟩ := h
  let Y' : Q.levi.group.lieAlgebra := ⟨Y,Q.mem_levi_of_real Y (he ▸ X.prop)⟩
  rw [show X = Q.leviToLie ((1 : ℂ) ⊗ₜ[ℝ] Y') from Subtype.ext he,Q.nilComponent_levi]

variable (V : ModuleRep.{v,u,w} Q.levi.group.harishChandraPair)
  (b : Q.nilradical →ₗ[ℂ] Module.End ℂ V.Space)

/-- The two compatibility conditions on a nilradical action. -/
def IsNilAction : Prop :=
  ModuleRep.IsCovariantAction Q.leviNil V b ∧
    ∀ N M x, b (Q.nilBracket N M) x = b N (b M x) - b M (b N x)

def extendedAction : Q.lie →ₗ[ℂ] Module.End ℂ V.Space :=
  V.lieAction.toLinearMap.comp Q.projection.toLinearMap + b.comp Q.nilComponent

@[simp] theorem extendedAction_levi (X : Q.levi.group.complexLieAlgebra) :
    Q.extendedAction V b (Q.leviToLie X) = V.lieAction X := by
  change V.lieAction (Q.projection _) + b (Q.nilComponent _) = _
  rw [Q.projection_leviToLie,Q.nilComponent_levi,map_zero,add_zero]

@[simp] theorem extendedAction_nil (N : Q.nilradical) : Q.extendedAction V b N.val = b N := by
  change V.lieAction (Q.projection _) + b (Q.nilComponent _) = _
  rw [show Q.projection N.val = 0 from N.prop,Q.nilComponent_nil,map_zero,zero_add]

variable (h : Q.IsNilAction V b)
include h in
theorem extendedAction_lie (X Y : Q.lie) :
    Q.extendedAction V b ⁅X,Y⁆ = ⁅Q.extendedAction V b X,Q.extendedAction V b Y⁆ := by
  have lm (X : Q.levi.group.complexLieAlgebra) (M : Q.nilradical) :
      Q.extendedAction V b ⁅Q.leviToLie X,M.val⁆ = ⁅V.lieAction X,b M⁆ := by
    change Q.extendedAction V b ((Q.leviNil.lieAction X M : Q.nilradical).val) = _
    erw [Q.extendedAction_nil]
    ext1 x
    exact eq_sub_of_add_eq (h.1.2 X M x).symm
  have nn (N M : Q.nilradical) : Q.extendedAction V b ⁅N.val,M.val⁆ = ⁅b N,b M⁆ := by
    change Q.extendedAction V b (Q.nilBracket N M).val = _
    rw [Q.extendedAction_nil]
    exact LinearMap.ext (h.2 N M)
  obtain ⟨X,N,rfl⟩ := Q.exists_levi_add_nil X
  obtain ⟨Y,M,rfl⟩ := Q.exists_levi_add_nil Y
  rw [add_lie,lie_add,lie_add,← LieHom.map_lie,← lie_skew N.val (Q.leviToLie Y)]
  rw [map_add,map_add,map_add,map_neg,lm,lm,nn,Q.extendedAction_levi,LieHom.map_lie,lie_skew]
  simp only [map_add,Q.extendedAction_levi,Q.extendedAction_nil,add_lie,lie_add]
  abel

/-- Extension of the action to the whole parabolic by the specified nilradical action. -/
def extendedLie : Q.lie →ₗ⁅ℂ⁆ Module.End ℂ V.Space where
  toLinearMap := Q.extendedAction V b
  map_lie' := Q.extendedAction_lie V b h _ _

def extendByNil : ModuleRep.{v,u,w} Q.parabolicPair where
  Space := V.Space
  groupAction := V.groupAction
  lieAction := Q.extendedLie V b h
  isGKModule := by
    refine ⟨V.isGKModule.1,V.isGKModule.2.1,?_,?_⟩
    · intro γ X hx x l
      change HasDerivAt _ (l ((V.lieAction (Q.projection X) + b (Q.nilComponent X)) x)) _
      rw [Q.nilComponent_tangent hx,map_zero,add_zero]
      exact V.isGKModule.2.2.1 _ _ (Q.projectionMap_isGeometric.2 γ X hx) x l
    · intro k X x
      change V.groupAction k (Q.extendedAction V b X x) =
        Q.extendedAction V b (Q.parabolicPair.ad k X) (V.groupAction k x)
      obtain ⟨X,N,rfl⟩ := Q.exists_levi_add_nil X
      have hl : Q.parabolicPair.ad k (Q.leviToLie X) =
          Q.leviToLie (Q.levi.group.harishChandraPair.ad k X) := (Q.leviSection.map_ad k X).symm
      have hn : Q.parabolicPair.ad k N.val = (Q.leviNil.groupAction k N : Q.nilradical).val := rfl
      rw [map_add,map_add,map_add,hl,hn,Q.extendedAction_levi,Q.extendedAction_nil,
        Q.extendedAction_levi]
      erw [Q.extendedAction_nil V b (Q.leviNil.groupAction k N)]
      rw [LinearMap.add_apply,map_add,LinearMap.add_apply,
        V.isGKModule.2.2.2]
      exact congrArg (_ + ·) (h.1.1 k N x)

end Langlands.RealReductive.VoganThetaParabolic
