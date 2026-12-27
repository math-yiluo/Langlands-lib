import Langlands.Endoscopy.SimultaneousTransfer.MatchingIdentification
import Langlands.Endoscopy.SimultaneousTransfer.TransitionEquivariance

/-! # Levi row permutations from the Weyl cosets of each pair -/
noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

universe u v w
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {Z : LocalFamily.{u,w} F}
  (coh : Z.X.D.Coherent) (p : Z.Proper) (M : LocalFamily.{u,w} F)

/-- The twisted Levi Weyl action in the coordinates of the elliptic list. -/
def weylOn (s : (Z.M p).tests.Q ≃ₗ[ℂ] M.X.tests.Q) :
    (Z.sourceLevi p).Weyl →* (M.X.tests.Q ≃ₗ[ℂ] M.X.tests.Q) where
  toFun w := (s.symm.trans ((Z.sourceLevi p).weylAction coh w)).trans s
  map_one' := by
    ext x
    rw [map_one]
    exact s.apply_symm_apply x
  map_mul' a b := by
    ext x
    rw [map_mul]
    simp only [LinearEquiv.mul_apply, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

private theorem weylOn_compare (s : (Z.M p).tests.Q ≃ₗ[ℂ] M.X.tests.Q)
    (w : (Z.sourceLevi p).Weyl) :
    (weylOn coh p M s w).trans s.symm = s.symm.trans ((Z.sourceLevi p).weylAction coh w) := by
  ext x
  exact s.symm_apply_apply _

private theorem weylOn_change (s : (Z.M p).tests.Q ≃ₗ[ℂ] M.X.tests.Q)
    {w t t' k : (Z.sourceLevi p).Weyl} (eq : k * t' = t * w) :
    ((s.symm.trans ((Z.sourceLevi p).weylAction coh t')).trans
      ((Z.sourceLevi p).weylAction coh k)).trans
      (s.symm.trans ((Z.sourceLevi p).weylAction coh t)).symm = weylOn coh p M s w := by
  let U := (Z.sourceLevi p).weylAction coh
  ext x
  change s ((U t).symm (U k (U t' (s.symm x)))) = s (U w (s.symm x))
  rw [← LinearEquiv.mul_apply (U k) (U t'), ← map_mul, eq, map_mul, LinearEquiv.mul_apply,
    LinearEquiv.symm_apply_apply]

namespace Transitions
variable (D : Z.Transitions.{u,v,w}) (laws : RowLaws.{u}) (ok : D.family.Compatible)

local notation "d" => laws.toDescentLaws

include ok in
/-- A lift of an element in the image supplies both a stable automorphism
and a comparison on separating rows of the proper pair. -/
theorem restricts_of_mem (i : Z.pairFiber p) {k : (Z.sourceLevi p).Weyl}
    (hk : k ∈ (D.lowerWeyl p i.val i.property).range) :
    ∃ a ∈ (D.family.diagram d).aut i.val,
      (Z.lower p i.val i.property).rows.Restricts (Z.lower p i.val i.property).rows
        ((Z.sourceLevi p).weylAction coh k).toLinearMap a.toLinearMap := by
  rcases i with ⟨i, hi⟩
  obtain ⟨e, r, rfl⟩ := occurs_of_label hi
  obtain ⟨g, rfl⟩ := hk
  let B := D.lower p _ hi
  refine ⟨B.action.stableAction B.matched d g, ?_, ?_⟩
  · change _ ∈ (D.sym (Z.pair e r)).group d
    rw [D.sym_lower p _ hi]
    exact (B.action.stableAction_range B.matched d) ▸
      (show B.action.stableAction B.matched d g ∈ (B.action.stableAction B.matched d).range
        from ⟨g, rfl⟩)
  · exact B.restricts _ laws (Z.main e) (Z.targetLevi e r) (ok.relevant e r p hi)
      (D.lifts p _ hi) g

/-- For every pair label the chosen Weyl elements meet every right coset of
its Weyl image. Comparisons refer individually to the corresponding label. -/
structure LeviCosets (D : Z.Transitions.{u,v,w}) (laws : RowLaws.{u}) (coh : Z.X.D.Coherent)
    (A : D.family.Grading) (p : Z.Proper) (M : LocalFamily.{u,w} F) where
  source : (Z.M p).tests.Q ≃ₗ[ℂ] M.X.tests.Q
  preserve : ∀ w, ∀ x ∈ (M.diagram laws.toDescentLaws).cuspidal,
    weylOn coh p M source w x ∈ (M.diagram laws.toDescentLaws).cuspidal
  invariant : ∀ x, x ∈ A.cusp p ↔ source x ∈ (M.diagram laws.toDescentLaws).cuspidal ∧
    ∀ w, (Z.sourceLevi p).weylAction coh w x = x
  orbit : M.Ell → Z.pairFiber p
  rep : M.Ell → (Z.sourceLevi p).Weyl
  cosets : ∀ i : Z.pairFiber p, ∀ w, ∃ e, orbit e = i ∧
    w * (rep e)⁻¹ ∈ (D.lowerWeyl p i.val i.property).range
  align : ∀ e, (M.upper e).tests.Q ≃ₗ[ℂ] (Z.Y (orbit e).val).tests.Q
  stable : ∀ e y,
    y ∈ A.stableCusp (orbit e).val ⊓ (D.family.diagram laws.toDescentLaws).fixed (orbit e).val →
    (align e).symm y ∈ (M.diagram laws.toDescentLaws).stableCuspidal e ⊓
      (M.diagram laws.toDescentLaws).fixed (M.top e)
  identify : ∀ e, (M.main e).rows.Identification (Z.lower p (orbit e).val (orbit e).property).rows
    (source.symm.trans ((Z.sourceLevi p).weylAction coh (rep e))) (align e)

namespace LeviCosets
variable {D laws coh p M} {A : D.family.Grading} (C : D.LeviCosets laws coh A p M)

theorem covers : Function.Surjective C.orbit := by
  intro i
  obtain ⟨e, he, _⟩ := C.cosets i 1
  exact ⟨e, he⟩

private theorem identify_at (e : M.Ell) (i : Z.pairFiber p) (h : C.orbit e = i) :
    (M.main e).rows.Identification (Z.lower p i.val i.property).rows
      (C.source.symm.trans ((Z.sourceLevi p).weylAction coh (C.rep e)))
      ((C.align e).trans (Z.relabel h)) := by
  subst i
  exact C.identify e

/-- Assemble the comparisons on the elliptic list using the action on the
chosen representative between the two individual identifications. -/
def rows (ok : D.family.Compatible) : D.family.LeviRows d A p M where
  source := C.source
  W := (weylOn coh p M C.source).range
  preserve := by
    rintro _ ⟨w, rfl⟩
    exact C.preserve w
  invariant := by
    intro x
    refine (C.invariant x).trans (and_congr Iff.rfl ?_)
    have he (w) : weylOn coh p M C.source w (C.source x) =
        C.source ((Z.sourceLevi p).weylAction coh w x) := by
      change C.source ((Z.sourceLevi p).weylAction coh w (C.source.symm (C.source x))) = _
      rw [C.source.symm_apply_apply]
    constructor
    · rintro hx _ ⟨w, rfl⟩
      exact (he w).trans (congrArg C.source (hx w))
    · intro hx w
      exact C.source.injective ((he w).symm.trans (hx _ ⟨w, rfl⟩))
  orbit := C.orbit
  covers := C.covers
  align := C.align
  stable := C.stable
  compare := by
    intro e
    refine ⟨_, ⟨C.rep e, rfl⟩, ?_⟩
    rw [weylOn_compare]
    exact (C.identify e).full
  permute := by
    rintro _ ⟨w, rfl⟩ e
    obtain ⟨e', h, hk⟩ := C.cosets (C.orbit e) (C.rep e * w)
    obtain ⟨a, ha, hr⟩ := D.restricts_of_mem coh p laws ok (C.orbit e) hk
    refine ⟨e', h, a, ha, ?_⟩
    have H := (C.identify_at e' _ h).transport (C.identify e) hr
    rw [weylOn_change coh p M C.source (w := w) (inv_mul_cancel_right _ _)] at H
    exact H

end LeviCosets
end Transitions
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily
