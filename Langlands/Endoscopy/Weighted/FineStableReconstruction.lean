import Langlands.Endoscopy.Weighted.LeviTraceExpansion
import Batteries.Tactic.OpenPrivate

/-! # The stable point-count normalization by inversion on the coroot tower -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviCoset.TraceData
open CentralProjection EndoscopicLifts
open scoped Classical
attribute [local instance] CorootSystem.ellipticFintype
universe u v

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {G : LeviSpaces ι E}
  {I : Type u} {T : Type v} [CommGroup T] {D : CorootSystem I T} {M : Set I}
  {X : StableRows G D M} {C : LeviCoset X} {L : ι} (A : C.TraceData L)

/-- Use the endoscopic Levi subgroup on both sides for the trivial datum. -/
def nodeCenters (P : Node M) : (D.lifts P).TraceCenters where
  W := A.Z.W
  U := A.Z.V
  V := A.Z.V
  original := A.Z.stable
  stable := A.Z.stable
  fixed := A.Z.fixed
  originalFinite := A.Z.stableFinite
  stableFinite := A.Z.stableFinite

/-- Nodes admitted at this Levi for which the same refining subgroup can be used. -/
def Eligible (P : Node M) : Prop := X.admits L P ∧ A.R.U ≤ D.center P.val ∧
  A.R.U.relIndex (D.center P.val) ≠ 0

def nodeRefinement (P : Node M) (h : A.Eligible P) : (D.lifts P).Refinement :=
  ⟨A.R.U, h.2.1, h.2.2⟩

open private lifts_full from
  Langlands.Endoscopy.Weighted.StableFaces

theorem eligible_initial (ha : C.Admitted) (a : (C.lifts L).inducedElliptic) :
    A.Eligible (C.node L a.val) :=
  ⟨ha L a, A.R.le.trans ((C.full L).le a.val),
    Subgroup.relIndex_ne_zero_trans A.R.finiteIndex a.property⟩

theorem eligible_child [Finite I] (P : Node M) (h : A.Eligible P) (a : (D.lifts P).inducedElliptic) :
    A.Eligible (D.child P a.val) := by
  refine ⟨?_, h.2.1.trans ((lifts_full (D := D) P).le a.val),
    Subgroup.relIndex_ne_zero_trans h.2.2 a.property⟩
  by_cases e : a.val = (D.parameters P).base
  · rw [e, ((parameterTower.{u,v,0}.1 D M).2 P).1]
    exact h.1
  exact X.closed L P h.1 ⟨a, e⟩

/-- The scalar multiplying a stable value in the fine trace. -/
def nodeScale (q d : ℕ) (P : Node M) : ℂ :=
  A.c * (q : ℂ) ^ (d * P.val.ncard) * A.Z.V.relIndex (D.center M) /
    ((A.Z.V.relIndex A.Z.W : ℂ) * A.R.U.relIndex (D.center P.val))

theorem nodeScale_ne {q : ℕ} (hq : q ≠ 0) (d : ℕ) (P : Node M) (h : A.Eligible P) :
    A.nodeScale q d P ≠ 0 := by
  have hm : A.Z.V.relIndex (D.center M) ≠ 0 := (A.nodeCenters P).original_ne_zero le_rfl
  exact div_ne_zero (mul_ne_zero (mul_ne_zero A.nonzero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)))
    (Nat.cast_ne_zero.mpr hm)) (mul_ne_zero (Nat.cast_ne_zero.mpr A.Z.stableFinite)
      (Nat.cast_ne_zero.mpr h.2.2))

/-- One fine trace for each induced subsystem, together with the coarse traces
for the central twists of the trivial endoscopic datum at that subsystem. -/
structure NodeTraces where
  refines : A.R.U ≤ A.Z.V
  fine : Node M → ℂ
  initial : ∀ s : A.R.Fine, A.fine s = fine (C.node L s.1.val)
  coarse : ∀ P, (A.nodeCenters P).Twist → ℂ

namespace NodeTraces
variable {A} (B : A.NodeTraces) [Finite I]

/-- Ordinary count with trivial character for each eligible subsystem. -/
def Ordinary (q d : ℕ) (K : Node M → ℂ) : Prop :=
  ∀ P, A.Eligible P → ∀ z, B.coarse P z =
    A.c * (q : ℂ) ^ (d * P.val.ncard) / A.Z.V.relIndex A.Z.W * K P

/-- Twisted trace decomposition for the trivial datum at each eligible node. -/
def Decomposition (q d : ℕ) : Prop :=
  ∀ P (h : A.Eligible P) (z : D.center M), B.coarse P (QuotientGroup.mk z) =
    ∑ s : {s : (A.nodeRefinement P h).Fine // ∃ u : A.Z.V,
        QuotientGroup.mk (z.val * u.val) = s.2.val.val},
      (q : ℂ) ^ (d * (P.val.ncard - (D.child P s.val.1.val).val.ncard)) *
        B.fine (D.child P s.val.1.val)

/-- Divide a single fine trace by its point-count factor. -/
def normalized (q d : ℕ) (P : Node M) : ℂ := B.fine P / A.nodeScale q d P

theorem reconstruct {q d : ℕ} {K : Node M → ℂ} (hq : q ≠ 0)
    (ho : B.Ordinary q d K) (ht : B.Decomposition q d) (P : Node M) (h : A.Eligible P) :
    D.reconstruct (B.normalized q d) P = K P := by
  let R := A.nodeRefinement P h
  let Z := A.nodeCenters P
  let k := fun a : (D.lifts P).inducedElliptic => (D.child P a.val).val.ncard
  let β := fun a => (q : ℂ) ^ (d * (P.val.ncard - k a))
  let γ := fun a => (q : ℂ) ^ (d * k a)
  have hp (a) : β a * γ a = (q : ℂ) ^ (d * P.val.ncard) := by
    have hk : k a ≤ P.val.ncard := Set.ncard_le_ncard (show (D.child P a.val).val ⊆
      P.val from fun _ hi => hi.1)
    dsimp only [β, γ]
    rw [← pow_add, ← Nat.mul_add, Nat.sub_add_cancel hk]
  symm
  refine R.comparison (lifts_full (D := D) P) le_rfl Z A.c _ β γ A.nonzero
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr hq)) hp (K P)
    (fun a => B.normalized q d (D.child P a.val)) (fun s => B.fine (D.child P s.1.val)) ?_ ?_
  · refine Z.average R le_rfl _ (B.coarse P) (fun s => β s.1 * B.fine (D.child P s.1.val))
      (ho P h) ?_
    intro z
    induction z using QuotientGroup.induction_on with
    | _ z =>
      rw [ht P h z]
      let e : {s : R.Fine // ∃ u : A.Z.V, QuotientGroup.mk (z.val * u.val) = s.2.val.val} ≃
          {s : R.Fine // Z.twist R s = QuotientGroup.mk z} :=
        Equiv.subtypeEquivRight fun s => by
          rw [Z.twist_eq_iff R B.refines s z]
          simp only [CorootSystem.lifts, CorootSystem.parameters, one_mul]
          rfl
      exact Fintype.sum_equiv e _ _ fun _ => rfl
  · intro s
    let Y := D.child P s.1.val
    change B.fine Y = A.nodeScale q d Y * (B.fine Y / A.nodeScale q d Y)
    exact (mul_div_cancel₀ _ (A.nodeScale_ne hq d Y (A.eligible_child P h s.1))).symm

/-- Inverting the ordinary counts on a closed family determines the fine
stable count, including every proper descendant needed for the recursion. -/
theorem stableCount {q d : ℕ} {K : Node M → ℂ} (ha : C.Admitted) (hq : q ≠ 0)
    (ho : B.Ordinary q d K) (ht : B.Decomposition q d) : A.StableCount q d K := by
  have he := D.stable_of_reconstruct A.Eligible (fun P h a => A.eligible_child P h a.val)
    K (B.normalized q d) (B.reconstruct hq ho ht)
  intro s
  let Y := C.node L s.1.val
  have hy : A.Eligible Y := A.eligible_initial ha s.1
  rw [B.initial s, he Y hy]
  change B.fine Y = A.nodeScale q d Y * (B.fine Y / A.nodeScale q d Y)
  exact (mul_div_cancel₀ _ (A.nodeScale_ne hq d Y hy)).symm

end NodeTraces
end Langlands.Endoscopy.Weighted.LeviCoset.TraceData
