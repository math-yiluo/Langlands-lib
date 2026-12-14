import Langlands.Shimura.Unitary.Similitude
import Mathlib.Algebra.Group.Pi.Units

/-! # Assembling similitudes along a product algebra embedding -/

set_option autoImplicit false
noncomputable section

universe u v w r s

namespace Langlands.Shimura.AlgebraInvolution

variable {I : Type u} {R : I → Type v} {A : I → Type w}
  [∀ i, CommRing (R i)] [∀ i, Ring (A i)] [∀ i, Algebra (R i) (A i)]
  {S : Type r} {B : Type s} [CommRing S] [Ring B] [Algebra S B]
  (σ : ∀ i, AlgebraInvolution (R i) (A i)) (τ : AlgebraInvolution S B)
  (f : (∀ i, A i) →+* B) (e : (∀ i, R i) ≃+* S)
  (hf : ∀ a : ∀ i, A i, f (fun i => σ i (a i)) = τ (f a))
  (he : ∀ t : ∀ i, R i, f (fun i => algebraMap (R i) (A i) (t i)) = algebraMap S B (e t))

/-- Assemble the underlying units and multipliers separately. -/
def assemble : (∀ i, (σ i).similitudes) →* τ.similitudes where
  toFun x := by
    let a : (∀ i, A i)ˣ := MulEquiv.piUnits.symm fun i => (x i).val.1
    let t : (∀ i, R i)ˣ := MulEquiv.piUnits.symm fun i => (x i).val.2
    refine ⟨(Units.map f.toMonoidHom a, Units.map e.toMonoidHom t), (τ.mem_similitudes_iff _).mpr ?_⟩
    change f a.val * τ (f a.val) = algebraMap S B (e t.val)
    rw [← hf, ← _root_.map_mul, ← he]
    exact congrArg f (funext fun i => ((σ i).mem_similitudes_iff _).mp (x i).property)
  map_one' := Subtype.ext (Prod.ext (Units.ext (_root_.map_one f)) (Units.ext (_root_.map_one e)))
  map_mul' x y := Subtype.ext (Prod.ext
    (Units.ext (_root_.map_mul f (fun i => (x i).val.1.val) (fun i => (y i).val.1.val)))
    (Units.ext (_root_.map_mul e (fun i => (x i).val.2.val) (fun i => (y i).val.2.val))))

variable (hi : Function.Injective f)
include hi

theorem assemble_injective : Function.Injective (assemble σ τ f e hf he) := by
  intro x y h
  have ha : f (fun i => (x i).val.1.val) = f (fun i => (y i).val.1.val) :=
    congrArg (fun z : τ.similitudes => z.val.1.val) h
  have ht : e (fun i => (x i).val.2.val) = e (fun i => (y i).val.2.val) :=
    congrArg (fun z : τ.similitudes => z.val.2.val) h
  funext i
  exact Subtype.ext (Prod.ext (Units.ext (congrFun (hi ha) i)) (Units.ext (congrFun (e.injective ht) i)))

theorem mem_range_assemble (g : τ.similitudes) :
    g ∈ (assemble σ τ f e hf he).range ↔ g.val.1.val ∈ Set.range f := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨fun i => (x i).val.1.val,rfl⟩
  rintro ⟨a,ha⟩
  let t := Units.map e.symm.toMonoidHom g.val.2
  have ht : e t.val = g.val.2.val := e.apply_symm_apply _
  have heq := (τ.mem_similitudes_iff g.val).mp g.property
  let b := fun i => σ i (a i) * algebraMap (R i) (A i) (t.inv i)
  have hb : f b = g.val.1.inv := by
    apply Units.eq_inv_of_mul_eq_one_left
    change g.val.1.val * f ((fun i => σ i (a i)) * (fun i => algebraMap (R i) (A i) (t.inv i))) = 1
    rw [_root_.map_mul, hf, he, ha, ← mul_assoc, heq, ← ht,
      ← _root_.map_mul, ← _root_.map_mul, t.val_inv, _root_.map_one, _root_.map_one]
  let u : (∀ i, A i)ˣ := ⟨a,b,hi (by rw [_root_.map_mul,ha,hb,g.val.1.val_inv,_root_.map_one]),
    hi (by rw [_root_.map_mul,hb,ha,g.val.1.inv_val,_root_.map_one])⟩
  have hall : a * (fun i => σ i (a i)) = fun i => algebraMap (R i) (A i) (t.val i) := by
    apply hi
    rw [_root_.map_mul, hf, he, ha, ht, heq]
  let x : ∀ i, (σ i).similitudes := fun i => ⟨(MulEquiv.piUnits u i, MulEquiv.piUnits t i),
    ((σ i).mem_similitudes_iff _).mpr (congrFun hall i)⟩
  exact ⟨x,Subtype.ext (Prod.ext (Units.ext ha) (Units.ext ht))⟩

end Langlands.Shimura.AlgebraInvolution
