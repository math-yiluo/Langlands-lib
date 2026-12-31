import Langlands.Endoscopy.Weighted.RegularDiscOrbit
import Langlands.Endoscopy.Weighted.IntegralLoopChart

/-! # Picard labels for full-level cosets on a regular disc -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme.SchemeAction.InvariantPullback
open CategoryTheory.Limits

namespace Langlands.Ngo.Hitchin
open TwistBaseChange
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] TwistBaseChange.action
namespace DiscLoop
open HiggsFiber

variable {k : CommRingCat.{u}} {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp)
  {u : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X S).left}
  (r : 𝟙_ _ ⟶ (Over.pullback u).obj (fieldSpace a χ h)) (O : V.left.Opens)

local notation "Z₀" => fieldSpace a χ h
local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "D₀" => fixedDatum r O
local notation "F₀" => fixedCentralizer E r O
local notation "J₁" => Functor.obj (baseChange u) J₀
local notation "G₁" => Functor.obj (baseChange u) G₀

variable {rs : C.left.Opens} (he : E.IsGerbePresentation O)
  (hu : χ.left ⁻¹ᵁ rs ≤ O) (hi : Set.range (u ≫ a.left) ⊆ rs)

variable [IsAffineHom G.X.hom] [Smooth G.X.hom] [IsAffineHom χ.left]
  [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

private local instance : Smooth (G₁).X.hom :=
  inferInstanceAs (Smooth (pullback.snd (pullback.snd G.X.hom (family X S).hom) u))
private local instance : IsAffineHom (G₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ u
    (MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom (family X S).hom inferInstance)
private local instance : IsAffineHom (J₁).X.hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ u
    (MorphismProperty.pullback_snd (P := @IsAffineHom) J.X.hom a.left inferInstance)
private local instance : Flat (J₁).X.hom :=
  inferInstanceAs (Flat (pullback.snd (pullback.snd J.X.hom a.left) u))
private local instance : LocallyOfFinitePresentation (J₁).X.hom :=
  inferInstanceAs (LocallyOfFinitePresentation (pullback.snd (pullback.snd J.X.hom a.left) u))
private local instance : IsCommMonObj (J₁).X :=
  inferInstanceAs (IsCommMonObj ((CommGroupScheme.baseChange u).obj (centralizer X J a)).X)
private local instance : IsSeparated (D₀).V.hom := by
  have : IsAffineHom (D₀).V.hom := MorphismProperty.pullback_snd (P := @IsAffineHom)
    (fieldSpace a χ h).hom u inferInstance
  infer_instance
private local instance : IsSeparated (𝟙_ (Over (Spec (CommRingCat.of (PowerSeries k))))).hom :=
  inferInstanceAs (IsSeparated (𝟙 (Spec (CommRingCat.of (PowerSeries k)))))

open Langlands.Endoscopy.Weighted
variable {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
  {T : Type v} [Group T] {U : Subgroup T} {keep : T ⧸ U → Prop}
  (B₁ : IntegralLoopChart K (fixedDatum r O) U keep)

local notation "A₀" => CommAlgCat.of k K
local notation "e₀" => fixedOrbit E r O he hu hi A₀

/-- The unique Picard label of an integral translate at a regular disc. -/
def awayEquiv : {x // keep x} ≃ Grassmannian J₁ A₀ :=
  B₁.springerEquiv.trans (e₀).symm

local notation "e₁" => awayEquiv E r O he hu hi B₁

theorem awayEquiv_unit (x : {x // keep x}) :
    e₁ x = Loop.Picard.unit J₁ A₀ ↔ x.val = QuotientGroup.mk 1 := by
  change (e₀).symm (B₁.springerEquiv x) = _ ↔ _
  rw [Equiv.symm_apply_eq, Subtype.ext_iff, fixedOrbit_unit, B₁.springerEquiv_unit]

theorem awayEquiv_translate (t : T) (j : (loop J₁).obj A₀)
    (ht : B₁.toLoops t = (F₀).referenceLoop A₀ j) (x y : {x // keep x})
    (hy : y.val = t • x.val) :
    e₁ y = Loop.Picard.mul twistedTorsorStatement
      (ofCoset J₁ A₀ (QuotientGroup.mk j)) (e₁ x) := by
  change (e₀).symm (B₁.springerEquiv y) =
    Loop.Picard.mul _ _ ((e₀).symm (B₁.springerEquiv x))
  rw [Equiv.symm_apply_eq, fixedOrbit_mul, Equiv.apply_symm_apply]
  exact B₁.springerEquiv_translate (F₀) t j ht x y hy

end DiscLoop
end Langlands.Ngo.Hitchin
