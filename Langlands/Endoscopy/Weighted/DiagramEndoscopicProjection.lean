import Langlands.Endoscopy.Weighted.DiagramDirectionUniqueness
import Langlands.Endoscopy.Weighted.DiagramCentralizerSection
import Langlands.Endoscopy.Weighted.DiagramNeutral

/-! # Projecting endoscopic roots via the norm character -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple) (s : D.Y →+ Additive ℂˣ)

/-- The norm of the dual point on an indivisible direction. -/
def dualValue (hb : T.θ.indexEquiv '' D.simple = D.simple) (s : D.Y →+ Additive ℂˣ)
    (r : Roots C) : ℂˣ := (C.orbitAt hb r).dualNorm s

/-- The norm character with the multiplicity of the endoscopic root.
The value is zero if the direction does not occur. -/
def endoscopicCharacter (hb : T.θ.indexEquiv '' D.simple = D.simple) (s : D.Y →+ Additive ℂˣ)
    (r : Roots C) : D'.X :=
  innerPower (C.multiple r) (C.dualValue hb s r) • (C.orbitAt hb r).χ

/-- The root description in the quotient lattice before centralizing the
geometric point, hence the first root formula at the identity. -/
def EndoscopicRoots {I : Type*} (s : D.Y →+ Additive ℂˣ) (u : I → D'.X) : Prop :=
  Set.range u = {χ | ∃ o : DiagramRootOrbit C, o.First (0 : D'.X →+ Additive ℂˣ) s χ}

include hb

theorem dualValue_eq {o : DiagramRootOrbit C} {r : Roots C} (h : diagramRestriction C o.α = r.val) :
    C.dualValue hb s r = o.dualNorm s := by
  let := Fintype.ofFinite D.I
  change (s (C.orbitAt hb r).normCoroot).toMul = (s o.normCoroot).toMul
  rw [← C.corootNorm_eq hb (C.orbitAt_val hb r),← C.corootNorm_eq hb h]

theorem first_identity {o : DiagramRootOrbit C} {r : Roots C} (h : diagramRestriction C o.α = r.val)
    (χ : D'.X) : o.First (0 : D'.X →+ Additive ℂˣ) s χ ↔
      (C.dualValue hb s r = 1 ∨ C.multiple r ∧ C.dualValue hb s r = -1) ∧
      χ = C.endoscopicCharacter hb s r := by
  have he := C.norm_eq_of_over hb (r := r) (Or.inl h) o.norm
  have hn : (1 : ℂˣ) ≠ -1 := by
    intro e
    have : (1 : ℂ) = -1 := by simpa using congrArg Units.val e
    norm_num at this
  rw [endoscopicCharacter,C.dualValue_eq hb s h,he,propext (C.multiple_iff h)]
  by_cases hm : o.Multipliable <;> by_cases hp : o.dualNorm s = 1 <;>
    simp [DiagramRootOrbit.First,innerPower,WeilInversion.ambient,hm,hp,hn,and_comm]
  by_cases ht : o.dualNorm s = -1 <;> simp [ht]

theorem endoscopic_direction {r : Roots C}
    (ha : C.dualValue hb s r = 1 ∨ C.multiple r ∧ C.dualValue hb s r = -1) :
    C.Direction (C.endoscopicCharacter hb s r) r := by
  apply (C.norm_direction hb r).nsmul
  unfold innerPower WeilInversion.ambient
  split_ifs <;> first | decide | tauto

variable {s} {I : Type*} {u : I → D'.X} (hu : C.EndoscopicRoots s u)
include hu

theorem endoscopic_range (χ : D'.X) : χ ∈ Set.range u ↔
    ∃ r : Roots C, (C.dualValue hb s r = 1 ∨ C.multiple r ∧ C.dualValue hb s r = -1) ∧
      χ = C.endoscopicCharacter hb s r := by
  rw [hu]
  constructor
  · rintro ⟨o,ho⟩
    let r : Roots C := ⟨_,o.α,o.indivisible,rfl⟩
    exact ⟨r,(C.first_identity hb s (o := o) (r := r) rfl χ).mp ho⟩
  · rintro ⟨r,hr⟩
    exact ⟨_,(C.first_identity hb s (C.orbitAt_val hb r) χ).mpr hr⟩

/-- Assign the unique indivisible direction to an endoscopic root. -/
def endoscopicIndex (hb : T.θ.indexEquiv '' D.simple = D.simple) (hu : C.EndoscopicRoots s u)
    (i : I) : Roots C := ((C.endoscopic_range hb hu (u i)).mp ⟨i,rfl⟩).choose

theorem endoscopic_spec (i : I) :
    (C.dualValue hb s (C.endoscopicIndex hb hu i) = 1 ∨
      C.multiple (C.endoscopicIndex hb hu i) ∧ C.dualValue hb s (C.endoscopicIndex hb hu i) = -1) ∧
      u i = C.endoscopicCharacter hb s (C.endoscopicIndex hb hu i) :=
  ((C.endoscopic_range hb hu (u i)).mp ⟨i,rfl⟩).choose_spec

theorem endoscopicIndex_eq {i : I} {r : Roots C} : C.endoscopicIndex hb hu i = r ↔ C.Direction (u i) r := by
  obtain ⟨ha,he⟩ := C.endoscopic_spec hb hu i
  have h : C.Direction (u i) (C.endoscopicIndex hb hu i) := by
    rw [he]
    exact C.endoscopic_direction hb s ha
  exact ⟨fun e => e ▸ h, C.direction_unique hb h⟩

theorem endoscopic_occurs (r : Roots C) : r ∈ Set.range (C.endoscopicIndex hb hu) ↔
    C.dualValue hb s r = 1 ∨ C.multiple r ∧ C.dualValue hb s r = -1 := by
  constructor
  · rintro ⟨i,rfl⟩
    exact (C.endoscopic_spec hb hu i).1
  · intro h
    obtain ⟨i,hi⟩ := (C.endoscopic_range hb hu _).mpr ⟨r,h,rfl⟩
    refine ⟨i,(C.endoscopicIndex_eq hb hu).mpr ?_⟩
    rw [hi]
    exact C.endoscopic_direction hb s h

theorem endoscopic_injective (hinj : Function.Injective u) : Function.Injective (C.endoscopicIndex hb hu) := by
  intro i j e
  apply hinj
  rw [(C.endoscopic_spec hb hu i).2,(C.endoscopic_spec hb hu j).2,e]

variable {Λ L : Type*} [Group Λ] [Group L]
  (a : DiagramRootSymmetry C Λ) (o : RootOrientation L I) (pull : Λ →* L)

theorem endoscopic_chamber (y : G.Y)
    (h : ∀ i, i ∈ o.pos ↔ 0 < D'.datum.toLinearMap (u i) (T.π (C.g y)))
    (h' : ∀ r : Roots C, a.positive r.val ↔ 0 < r.val y) (i : I) :
    i ∈ o.pos ↔ a.positive (C.endoscopicIndex hb hu i).val := by
  obtain ⟨d,hd,he⟩ := (C.endoscopicIndex_eq hb hu (i := i)).mp rfl
  rw [h,h',he,mul_pos_iff_of_pos_left hd]

/-- The projection under compatible actions on the fixed lattice. -/
def endoscopicProjection (hb : T.θ.indexEquiv '' D.simple = D.simple) (hu : C.EndoscopicRoots s u)
    (hp : ∀ i, i ∈ o.pos ↔ a.positive (C.endoscopicIndex hb hu i).val)
    (ha : ∀ g i y, D'.datum.toLinearMap (u (o.act (pull g) i)) (T.π (C.g y)) =
      D'.datum.toLinearMap (u i) (T.π (C.g (a.act g⁻¹ y)))) : a.orientation.Projection o pull where
  index := C.endoscopicIndex hb hu
  positive := hp
  equiv g i := by
    apply (C.endoscopicIndex_eq hb hu).mpr
    obtain ⟨d,hd,he⟩ := (C.endoscopicIndex_eq hb hu (i := i)).mp rfl
    exact ⟨d,hd,fun y => (ha g i y).trans (he _)⟩

end Langlands.Endoscopy.Weighted.DiagramAmbient
