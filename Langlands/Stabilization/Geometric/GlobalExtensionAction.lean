import Langlands.Stabilization.Geometric.GlobalDatumConjugation
import Langlands.Stabilization.Geometric.GlobalExtensionOrbits

/-! # Conjugation on the elliptic extensions of a global Levi datum -/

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

private theorem above (w : J.M.W) : ∃ h ∈ ι.embedded, h.2 = w := by
  obtain ⟨s,_,hs⟩ := J.D.datum.split
  let y : J.M.L.group := ⟨s w,J.D.datum.le (hs w).1⟩
  exact ⟨_,⟨y,(hs w).1,rfl⟩,(ι.projection y).trans (hs w).2⟩

/-- The product condition on subgroups can be tested by containment
since the embedded Levi datum already projects onto the Weil group. -/
theorem extension_iff (d : J.AmbientDatum) : ι.IsExtension d ↔
    d.datum.IsElliptic ∧ (J.ambientMark d).elements ⊆ ι.mark.elements ∧
      ι.embedded ≤ (J.ambientMark d).group := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_,?_⟩
  · intro h y hy
    change y ∈ d.datum.group.carrier
    rw [h]
    exact ⟨_,⟨1,d.datum.dual.one_mem,rfl⟩,_,hy,by simp⟩
  · intro h
    change ((J.ambientMark d).group : Set _) = (MonoidHom.inl (ComplexGL J.ambientL.n) J.M.W ''
      ((show Subgroup (ComplexGL J.ambientL.n) from d.datum.dual) : Set _)) * (ι.embedded : Set _)
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,hzy⟩ := ι.above y.2
      have he : MonoidHom.inl _ J.M.W (y*z⁻¹).1 = y*z⁻¹ := by
        refine Prod.ext ?_ ?_
        · rfl
        simp [hzy]
      exact ⟨_,⟨(y*z⁻¹).1,show MonoidHom.inl _ J.M.W (y*z⁻¹).1 ∈ d.datum.group by
        rw [he]; exact d.datum.group.mul_mem hy (d.datum.group.inv_mem (h hz)),he⟩,
        _,hz,inv_mul_cancel_right _ _⟩
    · rintro ⟨_,⟨g,hg,rfl⟩,z,hz,rfl⟩
      exact d.datum.group.mul_mem hg (h hz)

private theorem mark_move (d : J.AmbientDatum) (x : J.ambientL.dual) :
    (J.ambientMark d).move x.val = J.ambientMark (GlobalStandardEndoscopicDatum.conjugate d x) := by
  let s : ComplexGL J.ambientL.n := d.datum.s
  have he (z : ComplexGL J.ambientL.n) (hz : z ∈ center J.ambientL) :
      ConjAct.toConjAct x.val • (s*z) = MulAut.conj x.val s * z := by
    change x.val * (s*z) * x.val⁻¹ = x.val * s * x.val⁻¹ * z
    rw [mul_assoc (x.val*s),
      Subgroup.mem_centralizer_iff.mp hz.2 _ (J.ambientL.dual.inv_mem x.property)]
    simp only [mul_assoc]
  apply congrArg (ExtensionMark.mk _)
  ext y
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨z,hz,(he z hz).symm⟩
  · rintro ⟨z,hz,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,he z hz⟩

theorem embedded_fixed (x : ι.stabilizer) :
    ConjAct.toConjAct (MonoidHom.inl _ J.M.W x.val) • ι.embedded = ι.embedded :=
  congrArg ExtensionMark.group x.property.2

theorem conjugate_extension (d : J.AmbientDatum) (hd : ι.IsExtension d) (x : ι.stabilizer) :
    ι.IsExtension (GlobalStandardEndoscopicDatum.conjugate d ⟨x.val,x.property.1⟩) := by
  obtain ⟨he,hc,hg⟩ := (ι.extension_iff d).mp hd
  rw [ι.extension_iff,← mark_move]
  refine ⟨GlobalStandardEndoscopicDatum.elliptic_conjugate d _ he,?_,?_⟩
  · have hx : ConjAct.toConjAct x.val • ι.mark.elements = ι.mark.elements :=
      congrArg ExtensionMark.elements x.property.2
    rw [← hx]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hc hz,rfl⟩
  · rw [← ι.embedded_fixed x]
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨z,hg hz,rfl⟩

def translate (x : ι.stabilizer) (e : ι.Extension) : ι.Extension :=
  ⟨e.val.move x.val,by
    obtain ⟨d,hd,he⟩ := e.property
    exact ⟨_,ι.conjugate_extension d hd x,by rw [← mark_move,he]⟩⟩

theorem translate_one (e : ι.Extension) : ι.translate 1 e = e :=
  Subtype.ext e.val.move_one

theorem translate_mul (x y : ι.stabilizer) (e : ι.Extension) :
    ι.translate (x*y) e = ι.translate x (ι.translate y e) :=
  Subtype.ext (e.val.move_mul x.val y.val)

/-- Conjugation on the actual extension marks. -/
def permutation : ι.stabilizer →* Equiv.Perm ι.Extension where
  toFun x := {
    toFun := ι.translate x
    invFun := ι.translate x⁻¹
    left_inv e := by rw [← ι.translate_mul, inv_mul_cancel,ι.translate_one]
    right_inv e := by rw [← ι.translate_mul, mul_inv_cancel,ι.translate_one] }
  map_one' := Equiv.ext ι.translate_one
  map_mul' x y := Equiv.ext (ι.translate_mul x y)

def inner : Subgroup ι.stabilizer :=
  ι.embedded.comap ((MonoidHom.inl _ J.M.W).comp ι.stabilizer.subtype)

instance inner_normal : ι.inner.Normal where
  conj_mem y hy x := by
    change MonoidHom.inl _ J.M.W (x.val * y.val * x.val⁻¹) ∈ ι.embedded
    rw [map_mul,map_mul,map_inv,← ι.embedded_fixed x]
    exact ⟨_,hy,rfl⟩

theorem inner_le : ι.inner ≤ ι.permutation.ker := by
  intro x hx
  apply Equiv.ext
  rintro ⟨_,d,hd,rfl⟩
  apply Subtype.ext
  change (J.ambientMark d).move x.val = J.ambientMark d
  have hx' : x.val ∈ d.datum.dual := ((ι.extension_iff d).mp hd).2.2 hx
  have hg : ConjAct.toConjAct (MonoidHom.inl _ J.M.W x.val) • (J.ambientMark d).group =
      (J.ambientMark d).group :=
    Subgroup.conj_smul_eq_self_of_mem (H := (J.ambientMark d).group)
      (h := MonoidHom.inl _ J.M.W x.val) hx'
  have he (y : ComplexGL J.ambientL.n) (hy : y ∈ (J.ambientMark d).elements) :
      ConjAct.toConjAct x.val • y = y := by
    obtain ⟨z,hz,rfl⟩ := hy
    let s : ComplexGL J.ambientL.n := d.datum.s
    have hs : x.val*s = s*x.val := (d.datum.commute_s_of_mem_dual hx').symm
    have hz' : x.val*z = z*x.val := Subgroup.mem_centralizer_iff.mp hz.2 _ x.property.1
    change x.val * (s*z) * x.val⁻¹ = s*z
    rw [← mul_assoc,hs,mul_assoc s x.val z,hz',← mul_assoc,mul_inv_cancel_right]
  have ht : ConjAct.toConjAct x.val • (J.ambientMark d).elements = (J.ambientMark d).elements := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      simpa only [he z hz] using hz
    · intro hy
      exact ⟨y,hy,he _ hy⟩
  rw [ExtensionMark.move,hg,ht]

/-- The outer group of the fixed Levi datum in the ambient group. -/
abbrev Outer := ι.stabilizer ⧸ ι.inner

def action : ι.Outer →* Equiv.Perm ι.Extension :=
  QuotientGroup.lift ι.inner ι.permutation ι.inner_le

theorem action_mk (x : ι.stabilizer) (e : ι.Extension) :
    (ι.action (QuotientGroup.mk' ι.inner x) e).val = e.val.move x.val := rfl

def enumeration : ι.Enumeration ι.Extension where
  datum e := e.property.choose
  incidence e := e.property.choose_spec.1
  unique := by
    intro e e' he
    exact Subtype.ext (e.property.choose_spec.2.symm.trans (he.trans e'.property.choose_spec.2))
  complete d hd := by
    let e : ι.Extension := ⟨_,d,hd,rfl⟩
    exact ⟨e,e.property.choose_spec.2⟩

theorem lookup_enumeration (e : ι.Extension) : ι.enumeration.lookup e = e :=
  Subtype.ext e.property.choose_spec.2

end Langlands.Stabilization.Geometric.ArithmeticRow.Inclusion
