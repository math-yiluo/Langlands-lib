import Langlands.Stabilization.Geometric.GlobalExtensionAction

/-! # Global pair orbits and the outer action on Levi classes -/

noncomputable section
open Langlands.Global
open scoped Classical Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Geometric.ArithmeticRow.Inclusion

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {q : FinitePlace F}
    {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}
    {J : ArithmeticRow A B q U a m} (ι : J.Inclusion)

@[instance_reducible] def outerAction : MulAction ι.Outer ι.Extension where
  smul g e := ι.action g e
  one_smul e := by change ι.action 1 e = e; rw [map_one]; rfl
  mul_smul g h e := by change ι.action (g*h) e = _; rw [map_mul]; rfl

attribute [local instance] outerAction

abbrev Classes := Quotient (MulAction.orbitRel ι.Outer ι.Extension)

def classify (e : ι.Extension) : ι.Classes := Quotient.mk _ e

abbrev selected (g : ι.Classes) : ι.Extension := Quotient.out g

theorem classify_selected (g : ι.Classes) : ι.classify (ι.selected g) = g := Quotient.out_eq g

theorem classify_eq (e : ι.Extension) (g : ι.Classes) : ι.classify e = g ↔
    ∃ x : ι.stabilizer, (ι.selected g).val.move x.val = e.val := by
  constructor
  · intro h
    have he : e ∈ MulAction.orbit ι.Outer (ι.selected g) :=
      Quotient.exact (h.trans (ι.classify_selected g).symm)
    obtain ⟨u,hu⟩ := he
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective ι.inner u
    exact ⟨x,congrArg Subtype.val hu⟩
  · rintro ⟨x,hx⟩
    have he : ι.classify e = ι.classify (ι.selected g) :=
      Quotient.sound (show e ∈ MulAction.orbit ι.Outer (ι.selected g) from
        ⟨QuotientGroup.mk' ι.inner x,Subtype.ext hx⟩)
    exact he.trans (ι.classify_selected g)

abbrev datum (g : ι.Classes) := ι.enumeration.datum (ι.selected g)

theorem mark_datum (g : ι.Classes) : J.ambientMark (ι.datum g) = (ι.selected g).val :=
  congrArg Subtype.val (ι.lookup_enumeration (ι.selected g))

/-- A simultaneous stabilizer element gives an automorphism of the
ambient endoscopic datum, with multiplier read from the parameter coset. -/
theorem mem_aut (g : ι.Classes) (x : ι.stabilizer)
    (h : (ι.selected g).val.move x.val = (ι.selected g).val) : x.val ∈ (ι.datum g).datum.aut := by
  rw [← ι.mark_datum] at h
  refine ⟨x.property.1,congrArg ExtensionMark.group h,?_⟩
  let s : ComplexGL J.ambientL.n := (ι.datum g).datum.s
  have hs : s ∈ (J.ambientMark (ι.datum g)).elements := ⟨1,(center J.ambientL).one_mem,mul_one s⟩
  have he : ConjAct.toConjAct x.val • s ∈ (J.ambientMark (ι.datum g)).elements := by
    rw [← h]
    exact ⟨s,hs,rfl⟩
  obtain ⟨z,hz,hz'⟩ := he
  have hm : s ∈ J.ambientL.dual := by
    simpa [MatrixLGroup.untwisted] using (ι.datum g).datum.s_mem
  exact ⟨z,hz,hz'.symm.trans (Subgroup.mem_centralizer_iff.mp hz.2 s hm)⟩

variable [Finite ι.Outer]

def extensions (g : ι.Classes) : MarkedAction where
  group := ι.Outer
  space := ι.Extension
  point := ι.selected g

/-- Matrices fixing both the Levi and the ambient mark. -/
def both (g : ι.Classes) := (ι.extensions g).stab.comap (QuotientGroup.mk' ι.inner)

def project (g : ι.Classes) : ι.both g →* (ι.extensions g).stab :=
  ((QuotientGroup.mk' ι.inner).comp (ι.both g).subtype).codRestrict _ (fun x => x.property)

theorem project_onto (g : ι.Classes) : Function.Surjective (ι.project g) := by
  intro y
  obtain ⟨x,hx⟩ := QuotientGroup.mk'_surjective ι.inner y.val
  have hm : x ∈ ι.both g := show QuotientGroup.mk' ι.inner x ∈ (ι.extensions g).stab by
    rw [hx]; exact y.property
  exact ⟨⟨x,hm⟩,Subtype.ext hx⟩

def automorphism (g : ι.Classes) : ι.both g →* (ι.datum g).datum.aut :=
  (ι.stabilizer.subtype.comp (ι.both g).subtype).codRestrict _ fun x =>
    ι.mem_aut g x.val (congrArg (fun e : ι.Extension => e.val)
      (show ι.action (QuotientGroup.mk' ι.inner x.val) (ι.selected g) = ι.selected g from x.property))

def toOuter (g : ι.Classes) : ι.both g →* (ι.datum g).datum.Out :=
  (QuotientGroup.mk' _).comp (ι.automorphism g)

theorem project_ker (g : ι.Classes) : (ι.project g).ker ≤ (ι.toOuter g).ker := by
  intro y hy
  have h : QuotientGroup.mk' ι.inner y.val = 1 :=
    congrArg Subtype.val (show ι.project g y = 1 from hy)
  have he : MonoidHom.inl _ J.M.W y.val.val ∈ ι.embedded :=
    (QuotientGroup.eq_one_iff (N := ι.inner) y.val).mp h
  have hm := ((ι.extension_iff _).mp (ι.enumeration.incidence (ι.selected g))).2.2 he
  exact (QuotientGroup.eq_one_iff (ι.automorphism g y)).mpr ((ι.datum g).datum.dual_le_outKernel hm)

/-- Forget the Levi in a simultaneous automorphism. -/
def forget (g : ι.Classes) : (ι.extensions g).stab →* (ι.datum g).datum.Out :=
  (ι.project g).liftOfRightInverseAux _ (Function.surjInv_eq (ι.project_onto g))
    (ι.toOuter g) (ι.project_ker g)

theorem forget_project (g : ι.Classes) (y : ι.both g) :
    ι.forget g (ι.project g y) = ι.toOuter g y :=
  MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

variable [∀ g : ι.Classes, Finite (ι.datum g).datum.Out]

/-- The outer orbit of a Levi class in the chosen ambient datum. -/
def outer (g : ι.Classes) : MarkedAction where
  group := (ι.datum g).datum.Out
  space := (ι.datum g).datum.Out ⧸ (ι.forget g).range
  point := ((1 : (ι.datum g).datum.Out) : (ι.datum g).datum.Out ⧸ (ι.forget g).range)

theorem outer_stab (g : ι.Classes) : (ι.outer g).stab = (ι.forget g).range :=
  MulAction.stabilizer_quotient _

def toStab (g : ι.Classes) : (ι.extensions g).stab →* (ι.outer g).stab :=
  (ι.forget g).codRestrict _ fun x => by rw [ι.outer_stab]; exact ⟨x,rfl⟩

theorem toStab_onto (g : ι.Classes) : Function.Surjective (ι.toStab g) := by
  rintro ⟨y,hy⟩
  rw [ι.outer_stab] at hy
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,Subtype.ext hx⟩

theorem mem_ker_iff (g : ι.Classes) (x : ι.both g) :
    ι.project g x ∈ (ι.toStab g).ker ↔ (ι.automorphism g x).val ∈ (ι.datum g).datum.outKernel := by
  rw [MonoidHom.mem_ker,← Subtype.val_inj]
  change ι.forget g (ι.project g x) = 1 ↔ _
  rw [ι.forget_project]
  exact QuotientGroup.eq_one_iff (ι.automorphism g x)

/-- Weyl and numerical inputs to the comparison, indexed by the actual
extension classes for a fixed global Levi mark. -/
structure WeylData (ambient : LeviWeylAction.{0}) where
  restrict : ι.Outer →* ambient.relative.stab
  onto : Function.Surjective restrict
  prime : ι.Classes → LeviWeylAction.{0}
  relative : ∀ g, (ι.toStab g).ker ≃* (prime g).relative.group
  centerG_pos : ∀ g, 0 < ExtensionMark.order J.ambientL (ι.selected g).val.group
  centerR_pos : 0 < ExtensionMark.order J.M.L J.D.datum.group
  kernelRatio : ℚ

namespace WeylData

variable {ι} {ambient : LeviWeylAction.{0}} (T : ι.WeylData ambient)

def pair (g : ι.Classes) : LeviPairOrbit where
  prime := T.prime g
  outer := ι.outer g
  ambient := ambient
  extensions := ι.extensions g
  restrict := T.restrict
  restrict_onto := T.onto
  forget := ι.toStab g
  forget_onto := ι.toStab_onto g
  inner := T.relative g
  centerG := ExtensionMark.order J.ambientL (ι.selected g).val.group
  centerR := ExtensionMark.order J.M.L J.D.datum.group
  centerG_pos := T.centerG_pos g
  centerR_pos := T.centerR_pos
  kernelRatio := T.kernelRatio

def actions : ι.Actions T.pair where
  position _ := Equiv.refl _
  project _ := QuotientGroup.mk' ι.inner
  onto _ := QuotientGroup.mk'_surjective ι.inner
  kernel _ x := QuotientGroup.eq_one_iff (N := ι.inner) x
  transport _ x i := (ι.action_mk x i).symm
  cover e := ⟨ι.classify e,(ι.classify_eq e _).mp rfl⟩
  separate g h x hx := ((ι.classify_eq (ι.selected h) g).mpr ⟨x,hx⟩).symm.trans
    (ι.classify_selected h)

theorem classify_eq_lookup {I : Type} (L : ι.Enumeration I) (i : I) :
    T.actions.classify L i = ι.classify (L.lookup i) :=
  (T.actions.class_iff L i _).mpr ((ι.classify_eq (L.lookup i) _).mp rfl)

end WeylData

end Langlands.Stabilization.Geometric.ArithmeticRow.Inclusion
