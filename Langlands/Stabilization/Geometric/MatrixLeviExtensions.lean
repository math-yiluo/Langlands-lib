import Langlands.Stabilization.Coefficient.Global

/-! # Matrix coordinates for elliptic extensions of a Levi datum -/

noncomputable section
open scoped Classical Pointwise
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric

open Endoscopy.Data Endoscopy.Generic Endoscopy.Parameter Coefficient

/-- Embedded group over the Weil group together with the allowed central
translates of its semisimple element, as in Arthur's (9.14). -/
structure ExtensionMark (W : Type u) [Group W] (n : ℕ) where
  group : Subgroup (ComplexGL n × W)
  elements : Set (ComplexGL n)

variable {W : Type u} [Group W] {n : ℕ}

namespace ExtensionMark

variable (P : ExtensionMark W n)

def move (x : ComplexGL n) : ExtensionMark W n :=
  ⟨ConjAct.toConjAct (MonoidHom.inl _ W x) • P.group, ConjAct.toConjAct x • P.elements⟩

@[simp] theorem move_one : P.move 1 = P := by simp only [move,map_one,one_smul]

theorem move_mul (x y : ComplexGL n) : P.move (x*y) = (P.move y).move x := by
  simp only [move,map_mul,mul_smul]

/-- Stabilizer inside the given dual group. -/
def stabilizer (G : Subgroup (ComplexGL n)) : Subgroup (ComplexGL n) where
  carrier := {x | x ∈ G ∧ P.move x = P}
  one_mem' := ⟨G.one_mem,P.move_one⟩
  mul_mem' {x y} hx hy := ⟨G.mul_mem hx.1 hy.1, by rw [move_mul,hy.2,hx.2]⟩
  inv_mem' {x} hx := ⟨G.inv_mem hx.1, by
    have h := P.move_mul x⁻¹ x
    rw [inv_mul_cancel,move_one,hx.2] at h
    exact h.symm⟩

/-- The dual elements centralizing the whole embedded group. -/
def fixed (H : Subgroup (ComplexGL n × W)) : Subgroup (ComplexGL n) :=
  H.comap (MonoidHom.inl _ W) ⊓
    (Subgroup.centralizer (H : Set _)).comap (MonoidHom.inl _ W)

private theorem fixed_move_le (x : ComplexGL n) (H : Subgroup (ComplexGL n × W)) :
    (fixed H).map (MulAut.conj x).toMonoidHom ≤
      fixed (ConjAct.toConjAct (MonoidHom.inl _ W x) • H) := by
  rintro _ ⟨y,⟨hy,hc⟩,rfl⟩
  let a := MonoidHom.inl (ComplexGL n) W
  have he : a ((MulAut.conj x).toMonoidHom y) = ConjAct.toConjAct (a x) • a y := by
    change a (x*y*x⁻¹) = a x * a y * (a x)⁻¹
    rw [map_mul,map_mul,map_inv]
  constructor
  · change a ((MulAut.conj x).toMonoidHom y) ∈ ConjAct.toConjAct (a x) • H
    rw [he]
    exact Subgroup.smul_mem_pointwise_smul _ _ _ hy
  · change a ((MulAut.conj x).toMonoidHom y) ∈
      Subgroup.centralizer ((ConjAct.toConjAct (a x) • H : Subgroup _) : Set _)
    rw [he, Subgroup.mem_centralizer_iff]
    rintro _ ⟨z,hz,rfl⟩
    have hz' := (Subgroup.mem_centralizer_iff.mp hc) z hz
    have h := congrArg (MulAut.conj (a x)) hz'
    rw [map_mul,map_mul] at h
    exact h

theorem fixed_move (x : ComplexGL n) (H : Subgroup (ComplexGL n × W)) :
    (fixed H).map (MulAut.conj x).toMonoidHom =
      fixed (ConjAct.toConjAct (MonoidHom.inl _ W x) • H) := by
  refine le_antisymm (fixed_move_le x H) ?_
  intro y hy
  refine ⟨MulAut.conj x⁻¹ y,?_,?_⟩
  · have h := fixed_move_le x⁻¹ _ (Subgroup.mem_map_of_mem _ hy)
    rw [map_inv,map_inv,inv_smul_smul] at h
    exact h
  · change MulAut.conj x (MulAut.conj x⁻¹ y) = y
    rw [map_inv, MulAut.apply_inv_self]

end ExtensionMark

variable [TopologicalSpace W] {G R : MatrixLGroup W}

def extensionMark (D : StandardEndoscopicDatum G) : ExtensionMark W G.n :=
  ⟨D.group, (fun z => (show ComplexGL G.n from D.s) * z) '' (center G : Set _)⟩

/-- The index of the fixed ambient centre in the fixed endoscopic centre
is independent of the representative of an extension orbit. -/
theorem barredCentreOrder_move {D E : StandardEndoscopicDatum G}
    {x : ComplexGL G.n} (hx : x ∈ G.dual) (h : (extensionMark D).move x = extensionMark E) :
    barredCentreOrder D = barredCentreOrder E := by
  have hf : (fixedG G.untwisted).map (MulAut.conj x).toMonoidHom = fixedG G.untwisted := by
    have hh : ConjAct.toConjAct (MonoidHom.inl _ W x) • G.group = G.group :=
      Subgroup.conj_smul_eq_self_of_mem (H := G.group) (h := MonoidHom.inl _ W x) hx
    exact (ExtensionMark.fixed_move x G.group).trans (congrArg ExtensionMark.fixed hh)
  have he : (fixedH D).map (MulAut.conj x).toMonoidHom = fixedH E :=
    (ExtensionMark.fixed_move x D.group).trans
      (congrArg ExtensionMark.fixed (congrArg ExtensionMark.group h))
  have hi := Subgroup.relIndex_map_map_of_injective (fixedG G.untwisted) (fixedH D)
    (f := (MulAut.conj x).toMonoidHom) (MulAut.conj x).injective
  rw [hf,he] at hi
  exact hi.symm

/-- Matrix placement of the Levi L-group together with its elliptic datum.
The inclusion is over the identity of the Weil group. -/
structure LeviPlacement (G R : MatrixLGroup W) where
  inclusion : R.group →* (ComplexGL G.n × W)
  inj : Function.Injective inclusion
  lands : ∀ x, inclusion x ∈ G.group
  projection : ∀ x, (inclusion x).2 = x.val.2
  datum : StandardEndoscopicDatum R
  elliptic : datum.IsElliptic

namespace LeviPlacement

variable (B : LeviPlacement G R)

def group := (B.datum.group.subgroupOf R.group).map B.inclusion

def dualMap : R.dual →* ComplexGL G.n :=
  (MonoidHom.fst _ _).comp (B.inclusion.comp
    (((MonoidHom.inl _ W).comp R.dual.subtype).codRestrict R.group fun x => x.property))

def element : R.dual := ⟨B.datum.s, by simpa [MatrixLGroup.untwisted] using B.datum.s_mem⟩

def fixedTorus : Subgroup (ComplexGL G.n) :=
  ((neutral (fixedH B.datum)).subgroupOf R.dual).map B.dualMap

/-- The Levi parameter is taken modulo the ambient centre and the neutral
component of the fixed endoscopic Levi centre. -/
def mark : ExtensionMark W G.n :=
  ⟨B.group, (fun z => B.dualMap B.element * z) ''
    ((center G : Set _) * (B.fixedTorus : Set _))⟩

abbrev automorphisms := B.mark.stabilizer G.dual

/-- The elliptic part of the extension set in (9.14), with the Levi datum fixed. -/
def IsExtension (D : StandardEndoscopicDatum G) : Prop :=
  D.IsElliptic ∧ (extensionMark D).elements ⊆ B.mark.elements ∧
    D.group.carrier = (MonoidHom.inl (ComplexGL G.n) W ''
      (show Subgroup (ComplexGL G.n) from D.dual).carrier) * (B.group : Set _)

/-- The dual of the embedded endoscopic Levi. -/
def inner : Subgroup (ComplexGL G.n) := B.group.comap (MonoidHom.inl _ W)

theorem inner_le {D : StandardEndoscopicDatum G} (h : B.IsExtension D) :
    B.inner ≤ D.dual := by
  intro x hx
  change MonoidHom.inl _ W x ∈ D.group.carrier
  rw [h.2.2]
  exact ⟨_,⟨1,D.dual.one_mem,rfl⟩,_,hx,by simp only [map_one,one_mul]⟩

theorem move_inner {D : StandardEndoscopicDatum G} (h : B.IsExtension D)
    {x : ComplexGL G.n} (hx : x ∈ B.inner) : (extensionMark D).move x = extensionMark D := by
  have hx' := B.inner_le h hx
  let s : ComplexGL G.n := D.s
  have hs : x*s = s*x := (D.commute_s_of_mem_dual hx').symm
  have hg : ConjAct.toConjAct (MonoidHom.inl _ W x) • (extensionMark D).group =
      (extensionMark D).group :=
    Subgroup.conj_smul_eq_self_of_mem (H := (extensionMark D).group)
      (h := MonoidHom.inl _ W x) hx'
  have he (y : ComplexGL G.n) (hy : y ∈ (extensionMark D).elements) :
      ConjAct.toConjAct x • y = y := by
    obtain ⟨z,hz,rfl⟩ := hy
    have hz' : x*z = z*x := Subgroup.mem_centralizer_iff.mp hz.2 _ (D.dual_le hx')
    change x * (s*z) * x⁻¹ = s*z
    rw [← mul_assoc,hs,mul_assoc s x z,hz',← mul_assoc,mul_inv_cancel_right]
  have ht : ConjAct.toConjAct x • (extensionMark D).elements = (extensionMark D).elements := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [he z hz] using hz
    · intro hy
      exact ⟨y,hy,he _ hy⟩
  rw [ExtensionMark.move,hg,ht]

/-- The individual elliptic extensions before quotienting by automorphisms
of the Levi datum. The central translates of the parameter count only once. -/
def extensions : Set (ExtensionMark W G.n) :=
  {m | ∃ D, B.IsExtension D ∧ extensionMark D = m}

abbrev Extension := ↥B.extensions

def ambient (e : B.Extension) : StandardEndoscopicDatum G := e.property.choose

theorem isExtension (e : B.Extension) : B.IsExtension (B.ambient e) := e.property.choose_spec.1

theorem mark_ambient (e : B.Extension) : extensionMark (B.ambient e) = e.val :=
  e.property.choose_spec.2

/-- Simultaneous dual conjugacy keeping the Levi mark fixed. -/
def related (e f : B.Extension) : Prop :=
  ∃ x : B.automorphisms, e.val.move x.val = f.val

theorem related_refl (e : B.Extension) : B.related e e := ⟨1,e.val.move_one⟩

theorem related_symm {e f : B.Extension} (h : B.related e f) : B.related f e := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x⁻¹,?_⟩
  rw [← hx,Subgroup.coe_inv,← ExtensionMark.move_mul,inv_mul_cancel,ExtensionMark.move_one]

theorem related_trans {e f g : B.Extension} (h : B.related e f) (k : B.related f g) :
    B.related e g := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := k
  exact ⟨y*x,by rw [Subgroup.coe_mul,ExtensionMark.move_mul,hx,hy]⟩

def orbits : Setoid B.Extension :=
  ⟨B.related, B.related_refl, fun h => B.related_symm h, fun h k => B.related_trans h k⟩

theorem centre_eq {e f : B.Extension} (h : B.related e f) :
    barredCentreOrder (B.ambient e) = barredCentreOrder (B.ambient f) := by
  obtain ⟨x,hx⟩ := h
  apply barredCentreOrder_move (x := x.val) x.property.1
  rw [B.mark_ambient,B.mark_ambient,hx]

def weight (e : B.Extension) : ℂ := (iLevi (B.ambient e) B.datum : ℂ)

theorem weight_eq (e : B.Extension) :
    B.weight e = (barredCentreOrder B.datum : ℂ) / barredCentreOrder (B.ambient e) := by
  simp [weight,iLevi,(B.isExtension e).1,div_eq_mul_inv,mul_comm]

theorem weight_move {e f : B.Extension} (h : B.related e f) : B.weight e = B.weight f := by
  rw [B.weight_eq,B.weight_eq,B.centre_eq h]

def orbitWeight : Quotient B.orbits → ℂ :=
  Quotient.lift B.weight fun _ _ h => B.weight_move h

end LeviPlacement
end Langlands.Stabilization.Geometric
