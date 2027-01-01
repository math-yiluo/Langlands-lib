import Langlands.Representation.RealReductive.VoganLeviAdjunction
import Langlands.Representation.RealReductive.VoganTestResolution

/-! # A projective test resolution for the intermediate pair -/
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganThetaParabolic
open Langlands.Archimedean.HarishChandraPair ModuleRep
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w z
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (Q : VoganThetaParabolic R) (X : ModuleRep.{v,u,max u w} Q.intermediatePair)

/-- The compact Levi module underlying an intermediate module. -/
abbrev intermediateCompact : ModuleRep.{v,u,max u w} Q.levi.group.compactPair where
  Space := X.Space
  groupAction := X.groupAction
  lieAction := X.lieAction.comp Q.compactLeviMap
  isGKModule := by
    refine ⟨X.isGKModule.1,X.isGKModule.2.1,?_,?_⟩
    · exact fun γ Y h => X.isGKModule.2.2.1 γ (Q.compactLeviMap Y)
        (Q.leviSection_isGeometric.2 γ Y.val h)
    · intro k Y x
      change X.groupAction k (X.lieAction (Q.compactLeviMap Y) x) =
        X.lieAction (Q.compactLeviMap (Q.levi.group.compactPair.ad k Y)) _
      rw [Q.compactLeviMap_ad,X.isGKModule.2.2.2]

abbrev intermediateProjective := LeviInduced.moduleRep Q (Q.intermediateCompact X)

/-- The map out of enveloping induction extending the identity on generators. -/
def intermediatePresentation : (Q.intermediateProjective X).arrows X :=
  (LeviInduced.arrowEquiv Q (Q.intermediateCompact X) X).symm
    (LinearMap.id.intertwiningMap_of_isIntertwiningMap X.groupAction X.groupAction (fun _ _ => rfl))

theorem intermediatePresentation_generator (x : X.Space) :
    (Q.intermediatePresentation X).val (LeviInduced.generator Q (Q.intermediateCompact X) x) = x := by
  rw [← LeviInduced.arrowEquiv_apply,intermediatePresentation,LinearEquiv.apply_symm_apply]
  rfl

theorem intermediatePresentation_surjective : Function.Surjective (Q.intermediatePresentation X).val :=
  fun x => ⟨_,Q.intermediatePresentation_generator X x⟩

/-- Successive kernels, starting at the module to be resolved. -/
def intermediateSyzygy : ℕ → ModuleRep.{v,u,max u w} Q.intermediatePair
  | 0 => X
  | m+1 => kerModule (arrows.intertwines (Q.intermediatePresentation (intermediateSyzygy m)))

local notation "S" => Q.intermediateSyzygy X
local notation "p" => fun m => Q.intermediatePresentation ((S) m)

/-- Present a kernel and include it in the preceding projective. -/
def intermediateDifferential (m : ℕ) : (Q.intermediateProjective ((S) (m+1))).arrows
    (Q.intermediateProjective ((S) m)) :=
  (kerModule_inclusion (arrows.intertwines ((p) m))).post _ ((p) (m+1))

theorem range_intermediateDifferential (m : ℕ) : LinearMap.range (Q.intermediateDifferential X m).val =
    LinearMap.ker ((p) m).val := by
  apply le_antisymm
  · rintro _ ⟨x,rfl⟩
    let y : LinearMap.ker ((p) m).val := ((p) (m+1)).val x
    exact y.property
  · intro x hx
    let y : LinearMap.ker ((p) m).val := ⟨x,hx⟩
    obtain ⟨t,ht⟩ := Q.intermediatePresentation_surjective ((S) (m+1)) y
    exact ⟨t,congrArg (LinearMap.ker ((p) m).val).subtype ht⟩

/-- Resolution by induction from the compact Levi. -/
def intermediateResolution : TestResolution X where
  term m := Q.intermediateProjective ((S) m)
  d m := (Q.intermediateDifferential X m).val
  hd m := arrows.intertwines _
  aug := (Q.intermediatePresentation X).val
  haug := arrows.intertwines _
  surj := Q.intermediatePresentation_surjective X
  exact_zero := Q.range_intermediateDifferential X 0
  exact_succ m := by
    rw [Q.range_intermediateDifferential]
    exact (LinearMap.ker_comp_of_ker_eq_bot ((p) (m+1)).val
      (LinearMap.ker ((p) m).val).ker_subtype).symm

theorem intermediateResolution_projective (m : ℕ) :
    IsProjectiveTest.{v,u,max u w,z} ((Q.intermediateResolution X).term m) :=
  LeviInduced.projective Q (Q.intermediateCompact ((S) m))

end Langlands.RealReductive.VoganThetaParabolic
