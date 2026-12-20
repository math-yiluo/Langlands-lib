import Langlands.Endoscopy.Weighted.TrivialExpansion

/-! # Restricting the stable recursion to a pair of Levi faces -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CentralProjection

universe u v
variable {I : Type u} {T : Type v} [CommGroup T] {M : Set I} {D : CorootSystem I T}

/-- A Levi root cut and the original fixed centre used to test ellipticity. -/
structure LeviFace (D : CorootSystem I T) (M : Set I) where
  roots : Node M
  Z : Subgroup T
  le : Z ≤ D.center roots.val

namespace LeviFace
open EndoscopicLifts
open scoped Classical
variable (A B : LeviFace D M)

def cut (R : Node M) : Node M :=
  ⟨R.val ∩ A.roots.val, fun _ hi => ⟨R.property hi, A.roots.property hi⟩⟩

def Zcut (R : Node M) := D.center (A.cut R).val

theorem le_cut (R : Node M) : A.Z ≤ A.Zcut R :=
  fun _ h => ⟨(A.le h).1, fun i hi => (A.le h).2 i hi.2⟩

theorem center_le (R : Node M) : D.center R.val ≤ A.Zcut R :=
  fun _ h => ⟨h.1, fun i hi => h.2 i hi.1⟩

/-- The cut spans the original face in the sense of fixed centres. -/
def Present (R : Node M) := A.Z.relIndex (A.Zcut R) ≠ 0

/-- Omit a cut which is not elliptic in the specified Levi. -/
def value (f : Node M → ℂ) (R : Node M) : ℂ :=
  if A.Present R then f (A.cut R) else 0

/-- Stable summand before multiplication by the common determinant. -/
def stableTerm (f g : Node M → ℂ) (R : Node M) : ℂ :=
  (((D.center R.val).relIndex (A.Zcut R ⊓ B.Zcut R) : ℂ)⁻¹) * A.value f R * B.value g R

theorem projects (R : Node M) : (D.parameters R).Projects (D.parameters (A.cut R)) :=
  ⟨rfl, rfl, A.center_le R⟩

variable [Finite I]
attribute [local instance] CorootSystem.ellipticFintype

theorem cut_child (R : Node M) (q : (D.parameters R).Lift) :
    A.cut (D.child R q) = D.child (A.cut R) ((A.projects R).project q) := by
  have h := (A.projects R).project_mk q _ (D.rep_class R q)
  apply Subtype.ext
  rw [((parameterTower.{u,v,0}.1 D M).2 (A.cut R)).2 _ _ h]
  ext i
  exact and_right_comm

theorem present_child (R : Node M) (q : (D.parameters R).Lift) :
    A.Present (D.child R q) ↔ A.Present R ∧
      centerIndex (D.lifts (A.cut R)).G
        ((D.lifts (A.cut R)).induced ((A.projects R).project q)) ≠ 0 := by
  have h : A.Zcut R ≤ A.Zcut (D.child R q) :=
    fun _ h => ⟨h.1, fun i hi => h.2 i ⟨hi.1.1, hi.2⟩⟩
  unfold Present
  rw [← Subgroup.relIndex_mul_relIndex _ _ _ (A.le_cut R) h, mul_ne_zero_iff]
  unfold Zcut
  rw [A.cut_child]
  rfl

/-- The fixed-centre conditions for complementary cuts at the current node. -/
structure Complementary (R : Node M) : Prop where
  product : A.Zcut R ⊔ B.Zcut R = D.center M
  finite : (D.center R.val).relIndex (A.Zcut R ⊓ B.Zcut R) ≠ 0

omit [Finite I] in
private theorem lifts_full (R : Node M) : (D.lifts R).Full :=
  ⟨rfl, rfl, fun _ _ h => ⟨h.1, fun i hi => h.2 i hi.1⟩⟩

private theorem restrict_le (R : Node M) (q : (D.parameters R).Lift) :
    (D.lifts R).induced q ≤ (D.lifts (A.cut R)).induced ((A.projects R).project q) := by
  change D.center (D.child R q).val ≤ D.center (D.child (A.cut R) _).val
  rw [← A.cut_child]
  exact A.center_le _

theorem splitPair (R : Node M) (h : A.Complementary B R) :
    (D.lifts R).SplitPair (D.lifts (A.cut R)) (D.lifts (B.cut R)) where
  full := lifts_full R
  left := lifts_full _
  right := lifts_full _
  p := A.projects R
  r := B.projects R
  baseA := rfl
  baseB := rfl
  product := h.product
  complementary := h.finite
  restrictA := A.restrict_le R
  restrictB := B.restrict_le R
  inducedProduct a b := by
    apply le_antisymm
    · exact sup_le (fun _ hx => ⟨hx.1, fun i hi => hx.2 i ((D.child (A.cut R) a.val).property hi)⟩)
        (fun _ hx => ⟨hx.1, fun i hi => hx.2 i ((D.child (B.cut R) b.val).property hi)⟩)
    · change D.center M ≤ _
      rw [← h.product]
      exact sup_le_sup ((lifts_full _).le _) ((lifts_full _).le _)

theorem stableTerm_child (R : Node M) (h : A.Complementary B R)
    (ha : A.Present R) (hb : B.Present R) (f g : Node M → ℂ)
    (q : (D.lifts R).inducedElliptic) :
    A.stableTerm B f g (D.child R q.val) =
      (A.splitPair B R h).term (fun a => f (D.child (A.cut R) a.val))
        (fun b => g (D.child (B.cut R) b.val)) q := by
  let P := A.splitPair B R h
  by_cases hv : A.Present (D.child R q.val) ∧ B.Present (D.child R q.val)
  · let a : (D.lifts (A.cut R)).inducedElliptic :=
      ⟨(A.projects R).project q.val, ((A.present_child R _).mp hv.1).2⟩
    let b : (D.lifts (B.cut R)).inducedElliptic :=
      ⟨(B.projects R).project q.val, ((B.present_child R _).mp hv.2).2⟩
    rw [P.term_eq _ _ q a b ⟨rfl,rfl⟩]
    simp only [stableTerm, value, ite_eq_left hv.1, ite_eq_left hv.2, Zcut,
      A.cut_child R q.val, B.cut_child R q.val, SplitPair.correction, Rat.cast_inv, Rat.cast_natCast]
    rfl
  · have he : ∀ a b, ¬ P.Matches q.val a b := by
      intro a b hab
      have ea : (A.projects R).project q.val = a.val := hab.1
      have eb : (B.projects R).project q.val = b.val := hab.2
      apply hv
      rw [A.present_child R q.val, B.present_child R q.val, ea, eb]
      exact ⟨⟨ha, a.property⟩, hb, b.property⟩
    rw [P.term_zero _ _ q he]
    rcases not_and_or.mp hv with hn | hn <;> simp [stableTerm, value, hn]

/-- Reconstruction of the stable summand gives the ordinary product.
If a cut is absent then the same cut is absent at every child. -/
theorem reconstruct_term (R : Node M)
    (h : A.Present R → B.Present R → A.Complementary B R) (f g : Node M → ℂ) :
    D.reconstruct (A.stableTerm B f g) R =
      A.value (D.reconstruct f) R * B.value (D.reconstruct g) R := by
  by_cases hv : A.Present R ∧ B.Present R
  · let P := A.splitPair B R (h hv.1 hv.2)
    simp only [value, ite_eq_left hv.1, ite_eq_left hv.2, CorootSystem.reconstruct]
    have he := A.stableTerm_child B R (h hv.1 hv.2) hv.1 hv.2 f g
    simp_rw [he]
    exact P.factor _ _
  · have he (q : (D.lifts R).inducedElliptic) : A.stableTerm B f g (D.child R q.val) = 0 := by
      rcases not_and_or.mp hv with hn | hn
      · have e : ¬ A.Present (D.child R q.val) := fun h => hn ((A.present_child R q.val).mp h).1
        simp [stableTerm, value, e]
      · have e : ¬ B.Present (D.child R q.val) := fun h => hn ((B.present_child R q.val).mp h).1
        simp [stableTerm, value, e]
    rcases not_and_or.mp hv with hn | hn <;>
      simp [CorootSystem.reconstruct, expand, he, value, hn]

end LeviFace
end Langlands.Endoscopy.Weighted.CentralProjection
