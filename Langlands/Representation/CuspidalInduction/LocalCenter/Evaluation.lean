import Langlands.Representation.CuspidalInduction.LocalCenter.Comparison
import Langlands.Representation.CuspidalInduction.LocalCenter.Float
import Langlands.Representation.CuspidalInduction.LocalCenter.Averaging
import Langlands.Representation.CuspidalInduction.PureSystem.Propagation
import Langlands.Representation.CuspidalInduction.Carry
import Langlands.Representation.CuspidalInduction.Detection

/-! Comparison in the center and evaluation on smooth representations. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open CategoryTheory Langlands Langlands.SmoothRep Langlands.Parahoric.Coefficients
open Langlands.Compact
open scoped NNReal
universe uk u v
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {H J : Subgroup G} {g : G}
  {V W : Type (max u uk)} [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
  {π : Representation κ G V} {ρ : Representation κ G W}

section
variable [CompactSpace H] [CompactSpace J] {e : Sel κ H} {f : Sel κ J}
  (uH : InvertibleProOrder κ H) (uJ : InvertibleProOrder κ J)

theorem Sel.act_ne_zero_iff (e : Sel κ H) (N : S κ H) :
    e.act uH N ≠ 0 ↔ ∃ M, e.keep M ∧ Appears M N := by
  constructor
  · intro h
    by_contra a
    apply h
    apply Components.ext N uH
    intro M i j x
    by_cases k : e.keep M
    · rw [e.act_of_keep uH k]
      exact of_not_not fun nz => a ⟨M,k,j,x,nz⟩
    exact e.act_of_not_keep uH i k j x
  rintro ⟨M,k,j,x,nz⟩ z
  exact nz ((e.act_of_keep uH k j x).symm.trans (LinearMap.congr_fun z _))

theorem Sel.Invariant.face_center (v : e.Invariant J) (h : H ≤ J) (le : f ≤ e.up h) :
    f.center uJ * compare h v.normalizes (v.fixed uH) = f.center uJ := by
  rw [v.compare_fixed h uH uJ]
  exact (Sel.le_iff_center uJ _ _).mp le

theorem Sel.Invariant.face_act (v : e.Invariant J) (h : H ≤ J) (le : f ≤ e.up h)
    (N : S κ J) (x : N) :
    e.act uH (restr h N) (f.act uJ N x) = f.act uJ N x ∧
    f.act uJ N (e.act uH (restr h N) x) = f.act uJ N x := by
  have a := v.face_center uH uJ h le
  have comm (z w : Z κ J) : z * w = w * z :=
    CatCenter.ext _ _ fun M => CatCenter.mul_app z w M
  exact ⟨congrArg (fun z : Z κ J => value z N x) ((comm _ _).trans a),
    congrArg (fun z : Z κ J => value z N x) a⟩

theorem Sel.Moves.ambient {c : MovesGroup g H J} (m : Sel.Moves c e f) (smooth : IsSmooth π)
    (x : V) : f.act uJ (Factors.restricted J smooth) (π g x) =
      π g (e.act uH (Factors.restricted H smooth) x) := by
  have t : Conj c (Factors.restricted H smooth) (Factors.restricted J smooth)
      (translateBy π g) := by
    intro k y
    change V at y
    change π g (π k.val y) = π (g*k.val*g⁻¹) (π g y)
    rw [← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_right]
  exact (m.act uH uJ t x).symm

theorem Sel.act_natural (e : Sel κ H) (s : IsSmooth π) (t : IsSmooth ρ)
    (a : π.IntertwiningMap ρ) (x : V) : a (e.act uH (Factors.restricted H s) x) =
      e.act uH (Factors.restricted H t) (a x) := by
  let i : Factors.restricted H s ⟶ Factors.restricted H t := ofHom {
    toLinearMap := a.toLinearMap
    isIntertwining' h := a.isIntertwining' h.val }
  exact natural (e.center uH) i x
end

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem equiv_support {X : Type v} [MulAction G X] {P : X → Module.End κ V}
    (a : Equivariant π P) (g : G) (x : X) : x ∈ Function.support P ↔ g • x ∈ Function.support P := by
  have live (z : X) (h : P z ≠ 0) (t : G) : P (t • z) ≠ 0 := by
    intro e
    apply h
    apply LinearMap.ext
    intro y
    apply (translateBy π t).injective
    change π t (P z y) = π t 0
    rw [← a, e, LinearMap.zero_apply,map_zero]
  exact ⟨fun h => live x h g,fun h => by simpa using live _ h g⁻¹⟩

namespace System
variable {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s : ℝ≥0} {l m : List ℝ≥0} {x y : T}
  (E : System D κ b l) (uK : D.InvertibleLevels κ) (smooth : IsSmooth π)

def eval (x : T) : Module.End κ V :=
  (E.atPoint x).act (uK x b) (Factors.restricted (D.K x b) smooth)

theorem eval_central (x : T) : Central (π.comp (D.K x b).subtype) (E.eval uK smooth x) :=
  (E.atPoint x).central (uK x b) (Factors.restricted (D.K x b) smooth)

theorem eval_natural (t : IsSmooth ρ) (a : π.IntertwiningMap ρ) (x : T) (v : V) :
    a (E.eval uK smooth x v) = E.eval uK t x (a v) :=
  (E.atPoint x).act_natural (uK x b) smooth t a v

theorem eval_equiv : Equivariant π (E.eval uK smooth) :=
  fun g x => Sel.Moves.ambient (uK x b) (uK (g • x) b) (E.equiv g x) smooth

theorem center_face (i : (D.grid b l).A.face x y) :
    (E.atPoint y).center (uK y b) * compare (D.nested b l i)
      (E.invariant_face i).normalizes ((E.invariant_face i).fixed (uK x b)) =
        (E.atPoint y).center (uK y b) :=
  (E.invariant_face i).face_center (uK x b) (uK y b) _ (E.face i)

theorem eval_face (i : (D.grid b l).A.face x y) (v : V) :
    E.eval uK smooth x (E.eval uK smooth y v) = E.eval uK smooth y v ∧
    E.eval uK smooth y (E.eval uK smooth x v) = E.eval uK smooth y v :=
  (E.invariant_face i).face_act (uK x b) (uK y b) _ (E.face i)
    (Factors.restricted (D.K y b) smooth) v

theorem eval_constant (a : y ∈ (D.grid b l).A.cell x) : E.eval uK smooth y = E.eval uK smooth x := by
  have k : x ∈ (D.grid b l).A.cell y := by rw [(D.grid b l).A.same a]; exact (D.grid b l).A.inside _
  ext v
  exact (E.eval_face uK smooth (subset_closure a) v).1.symm.trans
    (E.eval_face uK smooth (subset_closure k) v).2 |>.symm

theorem eval_subdivide (fine : (D.grid b l).A.Refined (D.grid b m).A) :
    (E.subdivide fine).eval uK smooth = E.eval uK smooth := rfl

theorem center_float (hs : s ≤ b)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) (x : T) :
    compare (D.antitone x hs) (E.invariant (D.fixes x s)).normalizes
      ((E.invariant (D.fixes x s)).fixed (uK x b)) =
      ((E.float uK hs fine).atPoint x).center (uK x s) :=
  (E.invariant (D.fixes x s)).compare_fixed _ _ _

theorem eval_float (hs : s ≤ b) (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) :
    (E.float uK hs fine).eval uK smooth = E.eval uK smooth :=
  funext fun z => E.act_float uK hs fine z (Factors.restricted (D.K z s) smooth)

theorem eval_averaging : (averaging D κ b l).eval uK smooth =
    fun z => (D.groupAt uK b z).avg smooth := by
  funext z
  let _ : CompactSpace (D.groupAt uK b z).H := D.cp b z
  exact Sel.act_trivialClass (D.groupAt uK b z) smooth

def evalSupport : Set T := Function.support (E.eval uK smooth)

theorem mem_evalSupport : x ∈ E.evalSupport uK smooth ↔
    ∃ M, (E.atPoint x).keep M ∧ Appears M (Factors.restricted (D.K x b) smooth) :=
  (E.atPoint x).act_ne_zero_iff (uK x b) (Factors.restricted (D.K x b) smooth)

theorem evalSupport_subset : E.evalSupport uK smooth ⊆ E.support := by
  intro z h
  obtain ⟨M,k,_⟩ := (E.mem_evalSupport uK smooth).mp h
  exact ⟨M,k⟩

theorem evalSupport_saturated : (D.grid b l).A.Saturated (E.evalSupport uK smooth) :=
  fun _ h _ a z => h ((E.eval_constant uK smooth a).symm.trans z)

theorem evalSupport_face (i : (D.grid b l).A.face x y) (h : y ∈ E.evalSupport uK smooth) :
    x ∈ E.evalSupport uK smooth := by
  intro z
  apply h
  apply LinearMap.ext
  intro v
  exact (E.eval_face uK smooth i v).1.symm.trans (by rw [z]; rfl)

theorem evalSupport_equiv (g : G) : x ∈ E.evalSupport uK smooth ↔ g • x ∈ E.evalSupport uK smooth :=
  equiv_support (E.eval_equiv uK smooth) g x

theorem evalSupport_float (hs : s ≤ b)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) :
    (E.float uK hs fine).evalSupport uK smooth = E.evalSupport uK smooth :=
  congrArg Function.support (E.eval_float uK smooth hs fine)

end System
end CuspidalInduction.LocalCenter
