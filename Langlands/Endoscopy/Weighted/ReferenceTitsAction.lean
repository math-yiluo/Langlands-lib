import Langlands.Endoscopy.Weighted.ReferenceTitsLength
import Langlands.LinearAlgebra.RootDatumEllipticDescent

/-! # Tits sections for the full automorphism action on the root datum -/
noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Weighted
open Group.RootBase LinearAlgebra.RootDatumEllipticDescent
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

namespace RootOrientation
variable {L I : Type*} [Group L] (o : RootOrientation L I)

theorem positive_of_ascent (g : L) (i : o.pos)
    (h : o.signs.neg g (o.signs.perm g i) = false) : o.act g i.val ∈ o.pos := by
  by_contra hn
  have he : (o.signs.perm g i).val = o.opp (o.act g i.val) := by
    change (o.select _).val = _
    simp [select,hn]
  have hx : o.signs.neg g (o.signs.perm g i) = true := by
    rw [o.neg,he,o.commute,← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one,
      Equiv.Perm.one_apply,o.flip]
    exact not_not.mpr i.property
  simp [h] at hx
end RootOrientation

namespace AbsoluteWord
namespace TitsAction
variable {I X Y L : Type} [Group L] [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  [Finite I] [P.IsReduced] (b : P.Base)

def orientation (f : L →* P.Aut) : RootOrientation L I where
  act := (RootPairing.Equiv.indexHom P).comp f
  opp i := P.reflectionPerm i i
  twice i := by let := P.indexNeg; exact neg_neg i
  commute g i := indexEquiv_reflectionPerm P (f g) i i
  pos := {i | b.IsPos i}
  flip i := isPos_reflectionPerm_self_iff b i

/-- The Weyl component is on the left of the based component. -/
def part (g : P.Aut) : P.weylGroup :=
  ⟨g * (basedProj b g)⁻¹,by
    simpa only [mul_inv_rev,inv_inv] using P.weylGroup.inv_mem (basedProj_mul_inv_mem b g)⟩

theorem decompose (g : P.Aut) : (part b g).val * basedProj b g = g :=
  inv_mul_cancel_right _ _

theorem part_mul (g h : P.Aut) : part b (g * h) = part b g * weylConj P (basedProj b g) (part b h) := by
  apply Subtype.ext
  simp only [part,map_mul,Subgroup.coe_mul,coe_weylConj]
  group

theorem part_based {g : P.Aut} (hg : g ∈ basedAutomorphisms P b) : part b g = 1 :=
  weyl_eq_one_of_mem_based b _ (mul_mem hg (inv_mem (basedProj_mem b g)))

theorem proj_weyl (w : P.weylGroup) : basedProj b w.val = 1 := by
  have h : basedProj b w.val ∈ P.weylGroup := by
    simpa only [inv_mul_cancel_right] using P.weylGroup.mul_mem (basedProj_mul_inv_mem b w.val) w.property
  exact eq_of_mem_based b (basedProj_mem b _) (one_mem _) (by simpa)

theorem part_weyl (w : P.weylGroup) : part b w.val = w := by
  apply Subtype.ext
  simpa [proj_weyl] using decompose b w.val

def starSimple (g : P.Aut) (i : b.support) : b.support :=
  ⟨(basedProj b g).indexEquiv i,(basedProj_mem b g i).mp i.property⟩

theorem part_simple (g : P.Aut) (i : b.support) :
    part b (g * (simple b i).val) = part b g * simple b (starSimple b g i) := by
  rw [part_mul,part_weyl, simple,weylConj_ofIdx]
  rfl

theorem on_index (f : L →* P.Aut) (g : L) (i : I) : (orientation b f).act g i =
    P.weylGroupToPerm (part b (f g)) ((basedProj b (f g)).indexEquiv i) := by
  exact congrArg (fun k : P.Aut => k.indexEquiv i) (decompose b (f g)).symm

variable {G U : Type} [Group G] [CommGroup U] [MulDistribMulAction L G]

/-- Tits products for the Weyl group only. The full action is tested on
the simple lifts and on the coroot labels. -/
structure Lifts (f : L →* P.Aut) where
  lift : P.weylGroup →* L
  projects : ∀ w, f (lift w) = w.val
  j : U →* G
  t : I → U
  s : b.support → G
  v : P.weylGroup → G
  reduced : ∀ l : List b.support, l.length = len b (l.map (simple b)).prod →
    v (l.map (simple b)).prod = (l.map s).prod
  square : ∀ i, s i * s i = j (t i)
  opposite : ∀ i, t (P.reflectionPerm i i) = t i
  label : ∀ i a, s i * j (t a) = j (t (P.reflectionPerm i a)) * s i
  rootAction : ∀ (g : L) i, g • s i = s (starSimple b (f g) i)
  torusAction : ∀ (g : L) i, g • j (t i) = j (t ((basedProj b (f g)).indexEquiv i))

namespace Lifts
variable {b} {f : L →* P.Aut} (d : Lifts (G := G) (U := U) b f)

def rep (g : L) : G := d.v (part b (f g))

theorem one : d.v 1 = 1 := by
  simpa using d.reduced [] (by rw [List.map_nil,List.prod_nil,len_one];rfl)

theorem simple_eq (i : b.support) : d.v (simple b i) = d.s i := by
  have he : len b (simple b i) = 1 := by
    simpa [len_one] using (len_mul_ofIdx b 1 i.property).1 (by
      rw [map_one,Equiv.Perm.one_apply]; exact RootPairing.Base.isPos_of_mem_support i.property)
  simpa using d.reduced [i] (by simp [he])

theorem ascent (w : P.weylGroup) (i : b.support) (h : b.IsPos (P.weylGroupToPerm w i)) :
    d.v (w * simple b i) = d.v w * d.s i := by
  obtain ⟨l,hl,he⟩ := exists_list_length_eq b w
  have hx := d.reduced l (by rw [hl,he])
  rw [hl] at hx
  have hm : len b (w * simple b i) = len b w + 1 := (len_mul_ofIdx b w i.property).1 h
  have hr := d.reduced (l ++ [i]) (by
    rw [List.length_append,he,List.map_append,List.prod_append,hl,List.map_singleton,
      List.prod_singleton,hm,List.length_singleton])
  rw [List.map_append,List.prod_append,hl,List.map_singleton,List.prod_singleton,
    List.map_append,List.prod_append,List.map_singleton,List.prod_singleton] at hr
  rw [hr,hx]

theorem move (w : P.weylGroup) (a : I) :
    d.v w * d.j (d.t a) = d.j (d.t (P.weylGroupToPerm w a)) * d.v w := by
  obtain ⟨l,hl,he⟩ := exists_list_length_eq b w
  rw [← hl,d.reduced l (by rw [hl,he])]
  clear he hl
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons,List.map_cons,List.prod_cons,map_mul,Equiv.Perm.mul_apply,
      mul_assoc,ih,← mul_assoc,d.label,mul_assoc]
    rfl

theorem transport (g : L) (i : (orientation b f).pos) : d.rep g * g • d.j (d.t i) =
    d.j (d.t ((orientation b f).signs.perm g i)) * d.rep g := by
  rw [rep,d.torusAction,d.move,← on_index b f]
  change _ = d.j (d.t ((orientation b f).select ((orientation b f).act g i)).val) * _
  by_cases h : (orientation b f).act g i.val ∈ (orientation b f).pos
  · simp [RootOrientation.select,h]
  · rw [RootOrientation.select,dite_eq_right h]
    exact congrArg (fun a => d.j a * d.v (part b (f g))) (d.opposite _).symm

theorem based_step {g : L} (hg : f g ∈ basedAutomorphisms P b) :
    (orientation b f).signs.Step (fun i => d.t i) d.j d.rep g := by
  left
  constructor
  · intro i
    have hg' : f g⁻¹ ∈ basedAutomorphisms P b := by rw [map_inv]; exact inv_mem hg
    have ht : (orientation b f).act g⁻¹ i.val ∈ (orientation b f).pos :=
      (isPos_indexEquiv_iff b (f g⁻¹) (fun a ha => (hg' a).mp ha) i).mpr i.property
    exact Bool.eq_false_iff.mpr (fun h => ((orientation b f).neg g i).mp h ht)
  · intro h
    simp only [rep,map_mul,part_mul,part_based b hg,d.one,smul_one,mul_one,map_one]

theorem simple_step (i : b.support) : (orientation b f).signs.Step (fun i => d.t i) d.j d.rep
    (d.lift (simple b i)) := by
  let a : (orientation b f).pos := ⟨i,RootPairing.Base.isPos_of_mem_support i.property⟩
  right
  refine ⟨a,?_,by rw [← map_mul,simple,ofIdx_mul_self,map_one],?_,?_⟩
  · intro x
    rw [RootOrientation.neg,← map_inv,simple,ofIdx_inv]
    change (¬b.IsPos ((f (d.lift (RootPairing.weylGroup.ofIdx P i))).indexEquiv x)) ↔ _
    rw [d.projects]
    change (¬b.IsPos (P.reflectionPerm i x)) ↔ x = a
    refine ⟨fun h => Subtype.ext (eq_of_isPos_of_not_isPos_reflectionPerm b i.property x.property h),?_⟩
    rintro rfl
    exact fun h => (isPos_reflectionPerm_self_iff b i).mp h a.property
  · have he : starSimple b (simple b i).val i = i := by
      apply Subtype.ext
      simp [starSimple,proj_weyl]
    rw [rep,d.projects,part_weyl,d.simple_eq,d.rootAction,d.projects,he,d.square]
  · intro h ha
    have hp := (orientation b f).positive_of_ascent h a ha
    rw [on_index] at hp
    rw [rep,rep,rep,map_mul,d.projects,part_weyl,d.simple_eq,d.rootAction,part_simple,
      d.ascent (part b (f h)) (starSimple b (f h) i) hp]

theorem law : (orientation b f).signs.Section (fun i => d.t i) d.j d.rep where
  one := by rw [rep,map_one,part_based b (one_mem _),d.one]
  transport := d.transport
  generates := by
    apply top_unique
    intro g _
    let w := part b (f g)
    have he : f ((d.lift w)⁻¹ * g) = basedProj b (f g) := by
      rw [map_mul,map_inv,d.projects,inv_mul_eq_iff_eq_mul]
      exact (decompose b (f g)).symm
    have hb : f ((d.lift w)⁻¹ * g) ∈ basedAutomorphisms P b := he.symm ▸ basedProj_mem b (f g)
    have hh := mul_inv_cancel_left (d.lift w) g
    rw [← hh]
    refine mul_mem ?_ (Submonoid.subset_closure (d.based_step hb))
    obtain ⟨l,hl⟩ := exists_list_prod b w
    rw [← hl]
    rw [map_list_prod,List.map_map]
    apply Submonoid.list_prod_mem
    intro x hx
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    exact Submonoid.subset_closure (d.simple_step i)

section Restrict
variable {Λ J : Type} [Group Λ] [Group J] [MulDistribMulAction Λ J]
  (r : Λ →* L) (m : G →* J) (hm : ∀ h x, m (r h • x) = h • m x)

def value (h : Λ) := m (d.rep (r h))

/-- A full absolute section pulled back to the action of the diagram. -/
def word : AbsoluteWord I (d.value r m) where
  L := L
  G := G
  U := U
  o := orientation b f
  j := d.j
  word := d.rep
  pull := r
  m := m
  equiv := hm
  agrees _ := rfl

theorem word_law : (d.word r m hm).Law d.t := d.law

def chamber : (d.word r m hm).Chamber b where
  e := Equiv.refl _
  positive _ := Iff.rfl
  w g := part b (f g)
  star g := (basedProj b (f g)).indexEquiv
  based g := isPos_indexEquiv_iff b _ (fun a ha => (basedProj_mem b (f g) a).mp ha)
  action := on_index b f

def titsData : (d.word r m hm).TitsData :=
  TitsData.ofReduced (d.chamber r m hm) d.s (fun k l hl he => by
    change d.v (part b (f k)) = _
    change _ = part b (f k) at hl
    rw [← hl]
    exact d.reduced l he)

variable [Fintype I]
theorem word_length : (d.word r m hm).InversionLength := (d.titsData r m hm).length
end Restrict
end Lifts
end TitsAction
end AbsoluteWord
end Langlands.Endoscopy.Weighted
