import Langlands.Endoscopy.Classification.ExtensionFibre
import Langlands.Endoscopy.Classification.LateTensorFactor
import Langlands.Representation.Category.FiniteIndexRestriction

/-! # The full labels over a factor of an automorphic copy -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis _root_.AlgebraicGeometry Langlands.Global
open Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o

namespace LocalGroup
variable {L : LocalGroup.{g}} {π τ : L.Irr.{g,r}} {a b : L.onIdentity.Irr.{g,r}}

theorem CopyFactor.above {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {H : HeckeDiscrete X} {j : H.Parts} {v : FinitePlace F}
    {e : L.identity.toSubgroup ≃ₜ* PlaceGroupPoints F X.G (.inr v)}
    (A : L.CopyFactor.{g,r} H j v e) : Above A.occurrence.label A.connected := by
  refine ⟨A.occurrence.inc, fun hz => ?_⟩
  obtain ⟨y,hy⟩ := FiniteIndexRestriction.exists_ne_zero
    (L.onIdentity.model A.connected).representation A.connected.val.exists_eq.choose_spec.choose
  exact hy (by simpa [hz] using (A.occurrence.split y).symm)

/-- Keep the model of the connected label fixed while changing the full label. -/
def Above.member (h : Above π a) : L.ConnectedMember π where
  V := L.onIdentity.model a
  rep := (L.onIdentity.model a).representation
  adm := a.property
  irr := a.val.exists_eq.choose_spec.choose
  inc := h.choose
  inj := by
    have : (L.onIdentity.model a).representation.IsIrreducible := a.val.exists_eq.choose_spec.choose
    exact (Representation.IsIrreducible.injective_or_eq_zero h.choose).resolve_right h.choose_spec

theorem Above.transport (h : Above π a) (e : Representation.Equiv
    ((L.model τ).representation.comp L.identity.toSubgroup.subtype)
    ((L.model π).representation.comp L.identity.toSubgroup.subtype)) : Above τ a := by
  obtain ⟨j,hj⟩ := h
  refine ⟨e.symm.toIntertwiningMap.comp j, fun hz => hj ?_⟩
  ext v
  exact e.symm.toLinearEquiv.injective (by simpa using DFunLike.congr_fun hz v)

/-- Conjugating a connected constituent by a reflection preserves every
full label above it. -/
theorem Above.reflect (h : Above π a) (D : L.Reflection) (e : Representation.Equiv
    (L.onIdentity.model b).representation
    ((L.onIdentity.model a).representation.comp D.c.toMulEquiv.toMonoidHom)) : Above π b := by
  let ρ := (L.model π).representation
  let j := h.choose
  let k : (L.onIdentity.model b).representation.IntertwiningMap
      (ρ.comp L.identity.toSubgroup.subtype) := {
    toLinearMap := (ρ D.ε) ∘ₗ j.toLinearMap ∘ₗ e.toLinearEquiv.toLinearMap
    isIntertwining' := by
      intro x
      ext y
      change ρ D.ε (j (e.toIntertwiningMap ((L.onIdentity.model b).representation x y))) =
        ρ x (ρ D.ε (j (e.toIntertwiningMap y)))
      rw [e.toIntertwiningMap.isIntertwining]
      change ρ D.ε (j ((L.onIdentity.model a).representation (D.c x) (e.toIntertwiningMap y))) = _
      rw [j.isIntertwining]
      change ρ D.ε (ρ (D.c x) (j (e.toIntertwiningMap y))) = _
      rw [← Module.End.mul_apply, ← map_mul, ← D.commute, map_mul, Module.End.mul_apply] }
  refine ⟨k, fun hz => ?_⟩
  obtain ⟨y,hy⟩ := FiniteIndexRestriction.exists_ne_zero
    (L.onIdentity.model b).representation b.val.exists_eq.choose_spec.choose
  have z : ρ D.ε (j (e y)) = 0 := DFunLike.congr_fun hz y
  have z' := congrArg (ρ D.ε) z
  rw [← Module.End.mul_apply, ← map_mul, D.square, map_one, Module.End.one_apply, map_zero] at z'
  have hj : Function.Injective j := h.member.inj
  apply hy
  apply e.toLinearEquiv.injective
  apply hj
  rw [map_zero, map_zero]
  exact z'

end LocalGroup

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

structure ReflectedPlace where
  D : (B.group x).Reflection
  index : (B.group x).identity.toSubgroup.index = 2
  regular : (B.group x).haar.Regular

namespace ReflectedPlace
variable {B x}

def of_even (D : (B.group x).Reflection) (he : x.G.kind = .evenO) (hp : 0 < x.G.degree)
    (hr : (B.group x).haar.Regular) : B.ReflectedPlace x where
  D := D
  regular := hr
  index := by
    rw [← B.group_eq x] at hp
    have h := B.components (B.P x).group hp
    rw [B.kind, B.group_eq, he] at h
    exact h

variable (R : B.ReflectedPlace x)

def choice : (B.group x).ComponentChoice := .reflected R.index R.D

def average (f : B.S.Test (B.P x).group) : (B.group x).IdentityTest :=
  R.choice.average (ExtensionFibre.onIdentity B x f)

theorem inside (f : B.S.Test (B.P x).group) :
    (B.group x).inside (R.average f) = Tempered.outerAverage R.D.c
      ((B.group x).inside (ExtensionFibre.onIdentity B x f)) := by
  apply Hecke.TestFunction.ext
  intro y
  exact SchwartzBruhat.extendZero_apply_of_mem (B.group x).identity.isOpen
    (Tempered.outerAverage R.D.c ((B.group x).inside (ExtensionFibre.onIdentity B x f))) y.property

def fibre : B.ExtensionFibre x := (ExtensionFibre.exists_of_index R.index R.regular).some

/-- The finite set depends only on the connected label, even if the copy
supplies several different initial extensions. -/
def labels (a : (B.group x).onIdentity.Irr.{g,r}) : Finset (B.group x).Irr.{g,r} :=
  if h : ∃ π : (B.group x).Irr.{g,r}, LocalGroup.Above π a then R.fibre.labels h.choose else ∅

variable {a : (B.group x).onIdentity.Irr.{g,r}} {π : (B.group x).Irr.{g,r}}

theorem mem : π ∈ R.labels a ↔ LocalGroup.Above π a := by
  unfold labels
  split
  next h => exact R.fibre.mem_iff R.D R.index R.regular h.choose_spec π
  next h => exact iff_of_false (Finset.notMem_empty _) (fun ha => h ⟨π,ha⟩)

theorem sum (h : LocalGroup.Above π a) (f : B.S.Test (B.P x).group) :
    ∑ τ : ↥(R.labels a), B.S.theta (B.P x).group τ.val f =
      2 * (B.group x).onIdentity.theta a ((B.group x).inside (R.average f)) := by
  have he : R.labels a = R.fibre.labels π := by
    ext τ
    rw [R.mem, R.fibre.mem_iff R.D R.index R.regular h τ]
  rw [R.inside, Finset.sum_coe_sort (R.labels a) (fun τ => B.S.theta (B.P x).group τ f), he]
  exact R.fibre.trace R.D R.index R.regular h f

end ReflectedPlace
end PacketTable
end Langlands.Endoscopy.Classification
