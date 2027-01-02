import Langlands.Representation.CuspidalInduction.LocalCenter.Evaluation
import Langlands.Representation.CuspidalInduction.CoverCenter

/-! Full inverse images on the given grid, with no choice of splitting. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients
open scoped NNReal
universe uk u v w
variable {G : Type u} [Group G] [TopologicalSpace G]
  {T : Type v} [TopologicalSpace T] [MulAction G T] {D : Geometry G T}
  {B : Type w} [Group B] [TopologicalSpace B] {κ : Type uk} [Field κ]
  {b s r : ℝ≥0} {l m n : List ℝ≥0} {x y : T}

structure Preimage (D : Geometry G T) (B : Type w) [Group B] [TopologicalSpace B] where
  q : B →* G
  proper : IsProperMap q

namespace Preimage
variable (P : Preimage D B)

def ofExtension (D : Geometry G T) [IsTopologicalGroup B] {q : B →* G} (h : Cover.Extension q) :
    Preimage D B := ⟨q,Cover.proper h⟩

def K (x : T) (b : ℝ≥0) : Subgroup B := (D.K x b).comap P.q

theorem compact (x : T) (b : ℝ≥0) : IsCompact (P.K x b : Set B) :=
  P.proper.isCompact_preimage (D.compact x b)

instance cp (x : T) (b : ℝ≥0) : CompactSpace (P.K x b) :=
  isCompact_iff_compactSpace.mp (P.compact x b)

theorem isOpen (x : T) (b : ℝ≥0) : IsOpen (P.K x b : Set B) :=
  (D.isOpen x b).preimage P.proper.continuous

theorem antitone (x : T) : Antitone (P.K x) :=
  fun _ _ h => Subgroup.comap_mono (D.antitone x h)

theorem nested (i : (D.grid b l).A.face x y) : P.K x b ≤ P.K y b :=
  Subgroup.comap_mono (D.nested b l i)

theorem conj (a : B) (x : T) (b : ℝ≥0) : MovesGroup a (P.K x b) (P.K (P.q a • x) b) := by
  intro c
  change P.q c ∈ D.K x b ↔ P.q (a*c*a⁻¹) ∈ D.K (P.q a • x) b
  rw [map_mul,map_mul,map_inv]
  exact D.conj _ _ _ _

def InvertibleLevels (κ : Type uk) [Field κ] : Prop := ∀ x b, InvertibleProOrder κ (P.K x b)

def groupAt (uK : P.InvertibleLevels κ) (b : ℝ≥0) (x : T) : CompactOpenData κ B :=
  ⟨P.K x b,P.isOpen x b,P.compact x b,uK x b⟩

structure System (κ : Type uk) [Field κ] (b : ℝ≥0) (l : List ℝ≥0) where
  atPoint : ∀ x, Sel κ (P.K x b)
  equiv : ∀ a x, Sel.Moves (P.conj a x b) (atPoint x) (atPoint (P.q a • x))
  face : ∀ {x y}, (i : (D.grid b l).A.face x y) → atPoint y ≤ (atPoint x).up (P.nested i)
  finite : ∀ x, (atPoint x).Finite

namespace System
variable {P} (E : System P κ b l)

def support : Set T := {x | ∃ N, (E.atPoint x).keep N}

theorem invariant {J : Subgroup B} (h : ∀ a ∈ J, P.q a • x = x) : (E.atPoint x).Invariant J := by
  intro a ha
  have t (z : T) (e : P.q a • x = z) : ∃ c : MovesGroup a (P.K x b) (P.K z b),
      Sel.Moves c (E.atPoint x) (E.atPoint z) := by
    subst z
    exact ⟨_, E.equiv a x⟩
  exact t x (h a ha)

theorem invariant_depth (s : ℝ≥0) : (E.atPoint x).Invariant (P.K x s) :=
  E.invariant fun _ ha => D.fixes x s ha

theorem invariant_face (i : (D.grid b l).A.face x y) : (E.atPoint x).Invariant (P.K y b) :=
  E.invariant fun _ ha => face_stabilizes i ha

def subdivide (fine : (D.grid b l).A.Refined (D.grid b m).A) : System P κ b m where
  atPoint := E.atPoint
  equiv := E.equiv
  face := fun {_ y} h => E.face (closure_mono (fine.carrier y) h)
  finite := E.finite

theorem ext {E F : System P κ b l} (h : ∀ x, E.atPoint x = F.atPoint x) : E = F := by
  cases E
  cases F
  congr
  exact funext h

theorem constant (a : y ∈ (D.grid b l).A.cell x) (h : P.K x b ≤ P.K y b) :
    E.atPoint y = (E.atPoint x).up h := by
  have k : x ∈ (D.grid b l).A.cell y := by rw [(D.grid b l).A.same a]; exact (D.grid b l).A.inside _
  exact Sel.eq_up_of_mutual h (P.nested (subset_closure a))
    (E.face (subset_closure k)) (E.face (subset_closure a))

theorem support_face (i : (D.grid b l).A.face x y) (a : y ∈ E.support) : x ∈ E.support := by
  obtain ⟨T,t⟩ := a
  obtain ⟨_,M,m,_⟩ := E.face i t
  exact ⟨M,m⟩

theorem support_saturated : (D.grid b l).A.Saturated E.support :=
  fun _ hx _ hy => E.support_face (subset_closure hy) hx

def averaging (P : Preimage D B) (κ : Type uk) [Field κ] (b : ℝ≥0) (l : List ℝ≥0) :
    System P κ b l where
  atPoint _ := Sel.trivialClass κ _
  equiv _ _ := by
    intro M N a t
    exact ⟨fun ⟨i,c⟩ => ⟨t.simple i,t.constant c⟩,fun ⟨j,d⟩ => ⟨t.symm.simple j,t.symm.constant d⟩⟩
  finite _ := Sel.finite_trivialClass
  face := by
    rintro x y h N ⟨i,c⟩
    let _ := Blocks.nontrivial i
    obtain ⟨v,nv⟩ := exists_ne (0 : N)
    exact ⟨i,unitObject κ _,⟨unit_simple,fun _ _ => rfl⟩,
      unit_appears (fun k => c (Subgroup.inclusion (P.nested h) k)) v nv⟩

theorem support_averaging (P : Preimage D B) (b : ℝ≥0) (l : List ℝ≥0) :
    (averaging P κ b l).support = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨unitObject κ _,unit_simple,fun _ _ => rfl⟩

variable [IsTopologicalGroup B]

theorem support_equiv (g : B) : x ∈ E.support ↔ P.q g • x ∈ E.support := by
  constructor
  · rintro ⟨M,m⟩
    exact ⟨_,(E.equiv g x (shift_conj _ M)).mp m⟩
  rintro ⟨N,t⟩
  exact ⟨_,(Sel.Moves.symm (E.equiv g x) (shift_conj _ N)).mp t⟩

variable (uK : P.InvertibleLevels κ)

include uK in
theorem face_square (hs : s ≤ b) (i : (D.grid b l).A.face x y)
    (j : (D.grid s m).A.face x y) :
    ((E.atPoint x).up (P.nested i)).up (P.antitone y hs) =
      ((E.atPoint x).up (P.antitone x hs)).up (P.nested j) := by
  rw [Sel.up_trans _ _ _ (uK y b), Sel.up_trans _ _ _ (uK x s)]

/-- The new grid may use any list of cuts refining the old cells. -/
def float (hs : s ≤ b) (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) :
    System P κ s m where
  atPoint z := (E.atPoint z).up (P.antitone z hs)
  equiv g z := Sel.Moves.up (E.equiv g z) _ _
  face := by
    intro x y j
    have i : (D.grid b l).A.face x y := closure_mono (fine y) j
    rw [← E.face_square uK hs i j]
    exact Sel.up_mono (E.face i) _
  finite z := (E.finite z).up _ (P.isOpen z b) (uK z s)

def floatLT (hs : s < b) : System P κ s (b :: l) :=
  E.float uK hs.le (D.refines b l s hs).carrier

theorem float_self : E.float uK (le_refl b) (m := l) (fun _ => Set.Subset.rfl) = E :=
  ext fun z => (E.atPoint z).up_self

theorem float_trans (hs : s ≤ b) (hr : r ≤ s)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z)
    (next : ∀ z, (D.grid r n).A.cell z ⊆ (D.grid s m).A.cell z) :
    (E.float uK hs fine).float uK hr next =
      E.float uK (hr.trans hs) (m := n) (fun z => (next z).trans (fine z)) :=
  ext fun z => (E.atPoint z).up_trans (P.antitone z hs) (P.antitone z hr) (uK z s)

theorem support_float (hs : s ≤ b)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) :
    (E.float uK hs fine).support = E.support := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨N,_,M,m,_⟩
    exact ⟨M,m⟩
  rintro ⟨M,t⟩
  obtain ⟨N,a,_⟩ := Sel.exists_up (P.antitone z hs) (P.isOpen z b) (uK z s) t
  exact ⟨N,a⟩

variable {V W : Type (max w uk)} [AddCommGroup V] [Module κ V] [AddCommGroup W] [Module κ W]
  {π : Representation κ B V} {ρ : Representation κ B W} (smooth : IsSmooth π)

def eval (x : T) : Module.End κ V :=
  (E.atPoint x).act (uK x b) (Factors.restricted (P.K x b) smooth)

theorem eval_central (x : T) : Central (π.comp (P.K x b).subtype) (E.eval uK smooth x) :=
  (E.atPoint x).central (uK x b) (Factors.restricted (P.K x b) smooth)

theorem eval_natural (t : IsSmooth ρ) (a : π.IntertwiningMap ρ) (x : T) (v : V) :
    a (E.eval uK smooth x v) = E.eval uK t x (a v) :=
  (E.atPoint x).act_natural (uK x b) smooth t a v

theorem eval_equiv : ∀ (g : B) x v, E.eval uK smooth (P.q g • x) (π g v) =
    π g (E.eval uK smooth x v) :=
  fun g x => Sel.Moves.ambient (uK x b) (uK (P.q g • x) b) (E.equiv g x) smooth

theorem center_face (i : (D.grid b l).A.face x y) :
    (E.atPoint y).center (uK y b) * compare (P.nested i)
      (E.invariant_face i).normalizes ((E.invariant_face i).fixed (uK x b)) =
        (E.atPoint y).center (uK y b) :=
  (E.invariant_face i).face_center (uK x b) (uK y b) _ (E.face i)

theorem eval_face (i : (D.grid b l).A.face x y) (v : V) :
    E.eval uK smooth x (E.eval uK smooth y v) = E.eval uK smooth y v ∧
    E.eval uK smooth y (E.eval uK smooth x v) = E.eval uK smooth y v :=
  (E.invariant_face i).face_act (uK x b) (uK y b) _ (E.face i)
    (Factors.restricted (P.K y b) smooth) v

theorem eval_constant (a : y ∈ (D.grid b l).A.cell x) : E.eval uK smooth y = E.eval uK smooth x := by
  have k : x ∈ (D.grid b l).A.cell y := by rw [(D.grid b l).A.same a]; exact (D.grid b l).A.inside _
  ext v
  exact (E.eval_face uK smooth (subset_closure a) v).1.symm.trans
    (E.eval_face uK smooth (subset_closure k) v).2 |>.symm

theorem eval_subdivide (fine : (D.grid b l).A.Refined (D.grid b m).A) :
    (E.subdivide fine).eval uK smooth = E.eval uK smooth := rfl

theorem center_float (hs : s ≤ b)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) (x : T) :
    compare (P.antitone x hs) (E.invariant_depth s).normalizes
      ((E.invariant_depth s).fixed (uK x b)) =
      ((E.float uK hs fine).atPoint x).center (uK x s) :=
  (E.invariant_depth s).compare_fixed _ _ _

theorem eval_float (hs : s ≤ b) (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) :
    (E.float uK hs fine).eval uK smooth = E.eval uK smooth :=
  funext fun z => Sel.act_up (P.antitone z hs) (uK z b) (uK z s) (E.invariant_depth s)
    (Factors.restricted (P.K z s) smooth)

theorem eval_averaging : (averaging P κ b l).eval uK smooth =
    fun z => (P.groupAt uK b z).avg smooth := by
  funext z
  let _ : CompactSpace (P.groupAt uK b z).H := P.cp z b
  exact Sel.act_trivialClass (P.groupAt uK b z) smooth

def evalSupport : Set T := Function.support (E.eval uK smooth)

theorem mem_evalSupport : x ∈ E.evalSupport uK smooth ↔
    ∃ M, (E.atPoint x).keep M ∧ Appears M (Factors.restricted (P.K x b) smooth) :=
  (E.atPoint x).act_ne_zero_iff (uK x b) (Factors.restricted (P.K x b) smooth)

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

theorem evalSupport_equiv (g : B) : x ∈ E.evalSupport uK smooth ↔ P.q g • x ∈ E.evalSupport uK smooth :=
  by
    let _ : MulAction B T := MulAction.compHom T P.q
    exact equiv_support (P := E.eval uK smooth) (π := π) (E.eval_equiv uK smooth) g x

theorem evalSupport_float (hs : s ≤ b)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) :
    (E.float uK hs fine).evalSupport uK smooth = E.evalSupport uK smooth :=
  congrArg Function.support (E.eval_float uK smooth hs fine)

end System
end Preimage
end CuspidalInduction.LocalCenter
