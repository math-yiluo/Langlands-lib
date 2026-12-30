import Langlands.Stabilization.Geometric.GlobalPairOrbits
import Langlands.Stabilization.Geometric.UnipotentWeylPositions

/-! # The outer coset of a Levi mark in a global extension -/

noncomputable section
open Langlands.Global
open scoped Classical Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Geometric.ArithmeticRow.Inclusion

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A B : CoefficientCase.{0,0,0,0} F} {q : FinitePlace F}
    {U : UnramifiedLeviSystem.{0,0,0}} {a : U.Pair} {m : U.Datum a}
    {J : ArithmeticRow A B q U a m} (ι : J.Inclusion) (g : ι.Classes)

abbrev Aut := (ι.datum g).datum.aut

private theorem move_le (x : ι.Aut g) :
    ((ι.selected g).val.move x.val).elements ⊆ (ι.selected g).val.elements := by
  rw [← ι.mark_datum]
  rintro _ ⟨_,⟨z,hz,rfl⟩,rfl⟩
  obtain ⟨hx,_,w,hw,he⟩ := x.property
  let s : ComplexGL J.ambientL.n := (ι.datum g).datum.s
  let t : ComplexGL J.ambientL.n := x.val
  let u : ComplexGL J.ambientL.n := w
  have hs : s ∈ J.ambientL.dual := by
    simpa [MatrixLGroup.untwisted] using (ι.datum g).datum.s_mem
  have hu : t * s * t⁻¹ = s * u := he.trans (Subgroup.mem_centralizer_iff.mp hw.2 _ hs).symm
  have hz' : t⁻¹ * z = z * t⁻¹ := Subgroup.mem_centralizer_iff.mp hz.2 _ (J.ambientL.dual.inv_mem hx)
  refine ⟨u*z,(center J.ambientL).mul_mem hw hz,?_⟩
  change s * (u*z) = t * (s*z) * t⁻¹
  rw [← mul_assoc,← hu,mul_assoc (t*s),hz']
  simp only [mul_assoc]

theorem fixed_by_aut (x : ι.Aut g) : (ι.selected g).val.move x.val = (ι.selected g).val := by
  have hg : ConjAct.toConjAct (MonoidHom.inl _ J.M.W (show ComplexGL J.ambientL.n from x.val)) •
      (ι.selected g).val.group = (ι.selected g).val.group := by
    rw [← ι.mark_datum]
    exact x.property.2.1
  have he : ConjAct.toConjAct (show ComplexGL J.ambientL.n from x.val) •
      (ι.selected g).val.elements = (ι.selected g).val.elements := by
    refine Set.Subset.antisymm (ι.move_le g x) ?_
    intro y hy
    refine ⟨_,ι.move_le g x⁻¹ ⟨y,hy,rfl⟩,?_⟩
    change ConjAct.toConjAct (show ComplexGL J.ambientL.n from x.val) •
      (ConjAct.toConjAct (show ComplexGL J.ambientL.n from x.val)⁻¹ • y) = y
    rw [map_inv,smul_inv_smul]
  rw [ExtensionMark.move,hg,he]

variable [Finite ι.Outer]

theorem mem_automorphism_range (x : ι.Aut g) : x ∈ (ι.automorphism g).range ↔
    ι.mark.move x.val = ι.mark := by
  constructor
  · rintro ⟨y,rfl⟩
    exact y.val.property.2
  · intro h
    let t : ι.stabilizer := ⟨x.val,x.property.1,h⟩
    have ht : t ∈ ι.both g := show ι.action (QuotientGroup.mk' ι.inner t) (ι.selected g) =
        ι.selected g from Subtype.ext (ι.fixed_by_aut g x)
    exact ⟨⟨t,ht⟩,Subtype.ext rfl⟩

abbrev π := QuotientGroup.mk' ((ι.datum g).datum.outKernel.subgroupOf (ι.Aut g))

theorem mem_forget_range (u : (ι.datum g).datum.Out) : u ∈ (ι.forget g).range ↔
    ∃ x : ι.Aut g, ι.mark.move x.val = ι.mark ∧ ι.π g x = u := by
  constructor
  · rintro ⟨v,rfl⟩
    obtain ⟨y,rfl⟩ := ι.project_onto g v
    exact ⟨ι.automorphism g y,(ι.mem_automorphism_range g _).mp ⟨y,rfl⟩,(ι.forget_project g y).symm⟩
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := (ι.mem_automorphism_range g _).mpr hx
    exact ⟨_,ι.forget_project g y⟩

variable [∀ i : ι.Classes, Finite (ι.datum i).datum.Out]

def projectAut : ι.Aut g →* (ι.outer g).group := ι.π g

def coset (x : ι.Aut g) : (ι.outer g).space := ι.projectAut g x • (ι.outer g).point

theorem coset_eq (x y : ι.Aut g) : ι.coset g x = ι.coset g y ↔
    ∃ k : ι.Aut g, k.val ∈ (ι.datum g).datum.outKernel ∧
      (ι.mark.move x.val).move k.val = ι.mark.move y.val := by
  have hh : ι.coset g x = ι.coset g y ↔ ι.π g (y⁻¹ * x) ∈ (ι.outer g).stab := by
    change _ ↔ ι.projectAut g (y⁻¹*x) • (ι.outer g).point = (ι.outer g).point
    rw [map_mul,map_inv,mul_smul,inv_smul_eq_iff]
    rfl
  rw [hh,ι.outer_stab,ι.mem_forget_range]
  constructor
  · rintro ⟨t,ht,hπ⟩
    let k := y * t * x⁻¹
    have hk : ι.π g k = 1 := by
      rw [show k = _ from rfl,map_mul,map_mul,map_inv,hπ,map_mul,map_inv,mul_inv_cancel_left,
        mul_inv_cancel]
    refine ⟨k,(QuotientGroup.eq_one_iff (N := (ι.datum g).datum.outKernel.subgroupOf (ι.Aut g)) k).mp hk,?_⟩
    rw [← ExtensionMark.move_mul]
    change ι.mark.move (show ComplexGL J.ambientL.n from (k*x).val) = _
    rw [show k*x = y*t from inv_mul_cancel_right _ _]
    change ι.mark.move ((show ComplexGL J.ambientL.n from y.val) *
      (show ComplexGL J.ambientL.n from t.val)) = _
    rw [ExtensionMark.move_mul,ht]
  · rintro ⟨k,hk,he⟩
    have hp : ι.π g k = 1 :=
      (QuotientGroup.eq_one_iff (N := (ι.datum g).datum.outKernel.subgroupOf (ι.Aut g)) k).mpr hk
    refine ⟨y⁻¹ * (k*x),?_,by rw [map_mul,map_mul,hp,one_mul,map_mul]⟩
    change ι.mark.move ((show ComplexGL J.ambientL.n from y.val)⁻¹ *
      ((show ComplexGL J.ambientL.n from k.val) * (show ComplexGL J.ambientL.n from x.val))) = _
    rw [ExtensionMark.move_mul,ExtensionMark.move_mul,he,← ExtensionMark.move_mul,inv_mul_cancel,
      ExtensionMark.move_one]

theorem coset_one : ι.coset g 1 = (ι.outer g).point := by
  rw [coset,map_one,one_smul]

theorem coset_mul (x y : ι.Aut g) :
    ι.coset g (x*y) = ι.projectAut g x • ι.coset g y := by
  rw [coset,coset,map_mul,mul_smul]

namespace WeylData

variable {ι} {ambient : LeviWeylAction.{0}} (T : ι.WeylData ambient)

/-- Levi positions in the indicated class, with their geometric conjugacy
and transport laws before taking outer quotients. -/
structure LeviMarks (g : ι.Classes) (Q : Type*) where
  index : (T.prime g).levis.space ↪ Q
  rep : (T.prime g).levis.space → ι.Aut g
  base : rep (T.prime g).levis.point = 1
  conjugate : ∀ x y,
    x ∈ MulAction.orbit (T.prime g).levis.group y ↔
    ∃ k : ι.Aut g, k.val ∈ (ι.datum g).datum.outKernel ∧
      (ι.mark.move (rep x).val).move k.val = ι.mark.move (rep y).val
  transport : ∀ u : ι.Aut g, ∃ f : Equiv.Perm (T.prime g).levis.space, ∀ x,
    ∃ k : ι.Aut g, k.val ∈ (ι.datum g).datum.outKernel ∧
      (ι.mark.move (rep (f x)).val).move k.val = ι.mark.move (u * rep x).val

namespace LeviMarks

variable {T g} {Q : Type*} (D : T.LeviMarks g Q)

theorem same (x y : (T.prime g).levis.space) :
    ι.coset g (D.rep x) = ι.coset g (D.rep y) ↔ x ∈ MulAction.orbit (T.prime g).levis.group y :=
  (ι.coset_eq g _ _).trans (D.conjugate x y).symm

theorem marked : ι.coset g (D.rep (T.prime g).levis.point) = (ι.outer g).point :=
  (congrArg (ι.coset g) D.base).trans (ι.coset_one g)

def flag : (T.pair g).FlagAction Q where
  index := D.index
  project x := ι.coset g (D.rep x)
  marked := D.marked
  invariant w x := (D.same _ _).mpr ⟨w,rfl⟩
  reflects x hx := (D.same _ _).mp (hx.trans D.marked.symm)
  lifts b := by
    obtain ⟨u,hu⟩ := QuotientGroup.mk'_surjective
      ((ι.datum g).datum.outKernel.subgroupOf (ι.Aut g)) b
    obtain ⟨f,hf⟩ := D.transport u
    refine ⟨f,fun x => ?_⟩
    change ι.coset g (D.rep (f x)) = (show (ι.outer g).group from b) • ι.coset g (D.rep x)
    rw [← show ι.projectAut g u = b from hu,← ι.coset_mul]
    exact (ι.coset_eq g _ _).mpr (hf x)

theorem range_flag : Set.range D.flag.orbit.place = Set.range D.index := by
  rw [D.flag.range_orbit]
  ext p
  constructor
  · rintro ⟨x,_,rfl⟩
    exact ⟨x,rfl⟩
  · rintro ⟨x,rfl⟩
    exact ⟨x,⟨ι.projectAut g (D.rep x),rfl⟩,rfl⟩

end LeviMarks
end WeylData
end Langlands.Stabilization.Geometric.ArithmeticRow.Inclusion
