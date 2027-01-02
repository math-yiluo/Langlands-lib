import Langlands.Representation.CuspidalInduction.LocalCenter.System
import Langlands.Representation.CuspidalInduction.LocalCenter.Extension

/-! Changing depth by incidence at a fixed point. -/
noncomputable section
namespace CuspidalInduction.LocalCenter
open Langlands Langlands.Compact Langlands.Parahoric.Coefficients Filter Topology
open scoped NNReal
universe u v uk
variable {κ : Type uk} [Field κ] {G : Type u} [Group G] [TopologicalSpace G]
  {H J : Subgroup G} {T : Type v} [TopologicalSpace T] [MulAction G T]
  {D : Geometry G T} {b s r : ℝ≥0} {l m n : List ℝ≥0} {x y : T}

theorem Sel.eq_up_of_mutual {e : Sel κ H} {f : Sel κ J} (h : H ≤ J) (k : J ≤ H)
    (a : f ≤ e.up h) (d : e ≤ f.up k) : f = e.up h := by
  obtain rfl := le_antisymm h k
  rw [Sel.up_self] at a d ⊢
  exact le_antisymm a d

theorem face_stabilizes (i : (D.grid b l).A.face x y) : D.K y b ≤ MulAction.stabilizer G x := by
  have ht : Tendsto (fun t : T => (t,b)) (𝓝 x) (𝓝 (x,b)) :=
    (continuous_id.prodMk continuous_const).tendsto x
  obtain ⟨w,hw,_,fix⟩ := ((mem_closure_iff_frequently.mp i).and_eventually
    (ht.eventually (D.nearby (x,b)))).exists
  rw [← (D.grid b l).constant y w hw]
  exact fix

namespace System
variable (E : System D κ b l)

theorem ext {E F : System D κ b l} (h : ∀ x, E.atPoint x = F.atPoint x) : E = F := by
  cases E
  cases F
  congr
  exact funext h

theorem invariant (h : J ≤ MulAction.stabilizer G x) : (E.atPoint x).Invariant J := by
  intro g hg
  have a (z : T) (e : g • x = z) : ∃ c : MovesGroup g (D.K x b) (D.K z b),
      Sel.Moves c (E.atPoint x) (E.atPoint z) := by
    subst z
    exact ⟨_,E.equiv g x⟩
  exact a x (h hg)

theorem invariant_face (i : (D.grid b l).A.face x y) : (E.atPoint x).Invariant (D.K y b) :=
  E.invariant (face_stabilizes i)

theorem constant (a : y ∈ (D.grid b l).A.cell x) (h : D.K x b ≤ D.K y b) :
    E.atPoint y = (E.atPoint x).up h := by
  have k : x ∈ (D.grid b l).A.cell y := by rw [(D.grid b l).A.same a]; exact (D.grid b l).A.inside _
  exact Sel.eq_up_of_mutual h (D.nested b l (subset_closure a))
    (E.face (subset_closure k)) (E.face (subset_closure a))

theorem support_face (i : (D.grid b l).A.face x y) (a : y ∈ E.support) : x ∈ E.support := by
  obtain ⟨T,t⟩ := a
  obtain ⟨_,M,m,_⟩ := E.face i t
  exact ⟨M,m⟩

theorem support_saturated : (D.grid b l).A.Saturated E.support :=
  fun _ hx _ hy => E.support_face (subset_closure hy) hx

variable [IsTopologicalGroup G]

theorem support_equiv (g : G) : x ∈ E.support ↔ g • x ∈ E.support := by
  constructor
  · rintro ⟨M,m⟩
    exact ⟨_,(E.equiv g x (shift_conj _ M)).mp m⟩
  rintro ⟨N,t⟩
  exact ⟨_,(Sel.Moves.symm (E.equiv g x) (shift_conj _ N)).mp t⟩

variable (uK : D.InvertibleLevels κ)

include uK in
theorem face_square (hs : s ≤ b) (i : (D.grid b l).A.face x y)
    (j : (D.grid s m).A.face x y) :
    ((E.atPoint x).up (D.nested b l i)).up (D.antitone y hs) =
      ((E.atPoint x).up (D.antitone x hs)).up (D.nested s m j) := by
  rw [Sel.up_trans _ _ _ (uK y b), Sel.up_trans _ _ _ (uK x s)]

/-- The new grid may use any list of cuts refining the old cells. -/
def float (hs : s ≤ b) (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) :
    System D κ s m where
  atPoint z := (E.atPoint z).up (D.antitone z hs)
  equiv g z := Sel.Moves.up (E.equiv g z) _ _
  face := by
    intro x y j
    have i : (D.grid b l).A.face x y := closure_mono (fine y) j
    rw [← E.face_square uK hs i j]
    exact Sel.up_mono (E.face i) _
  finite z := (E.finite z).up _ (D.isOpen z b) (uK z s)

def floatLT (hs : s < b) : System D κ s (b :: l) :=
  E.float uK hs.le (D.refines b l s hs).carrier

theorem float_self : E.float uK (le_refl b) (m := l) (fun _ => Set.Subset.rfl) = E :=
  ext fun z => (E.atPoint z).up_self

theorem float_trans (hs : s ≤ b) (hr : r ≤ s)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z)
    (next : ∀ z, (D.grid r n).A.cell z ⊆ (D.grid s m).A.cell z) :
    (E.float uK hs fine).float uK hr next =
      E.float uK (hr.trans hs) (m := n) (fun z => (next z).trans (fine z)) :=
  ext fun z => (E.atPoint z).up_trans (D.antitone z hs) (D.antitone z hr) (uK z s)

theorem support_float (hs : s ≤ b)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z) :
    (E.float uK hs fine).support = E.support := by
  apply Set.ext
  intro z
  constructor
  · rintro ⟨N,_,M,m,_⟩
    exact ⟨M,m⟩
  rintro ⟨M,t⟩
  obtain ⟨N,a,_⟩ := Sel.exists_up (D.antitone z hs) (D.isOpen z b) (uK z s) t
  exact ⟨N,a⟩

theorem act_float (hs : s ≤ b)
    (fine : ∀ z, (D.grid s m).A.cell z ⊆ (D.grid b l).A.cell z)
    (z : T) (N : S κ (D.K z s)) :
    ((E.float uK hs fine).atPoint z).act (uK z s) N =
      (E.atPoint z).act (uK z b) (restr (D.antitone z hs) N) :=
  Sel.act_up _ _ _ (E.invariant (D.fixes z s)) _

end System
end CuspidalInduction.LocalCenter
