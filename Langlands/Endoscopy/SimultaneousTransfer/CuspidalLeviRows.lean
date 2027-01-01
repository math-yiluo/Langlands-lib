import Langlands.Endoscopy.SimultaneousTransfer.DomainImage
import Langlands.Endoscopy.SimultaneousTransfer.LeviRows

/-! # Comparing the cuspidal domains of a representative Levi and its pair coordinates -/
noncomputable section
universe u v w z
namespace Langlands.Endoscopy.SimultaneousTransfer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

/-- Equality on cuspidal classes can be tested directly on the row functionals. -/
theorem Diagram.EllipticInversion.eq_of_onClass {D : Diagram.{u,v,w}} {m : D.Rows}
    (inv : D.EllipticInversion m) {x y : D.source.Q} (hx : x ∈ D.cuspidal) (hy : y ∈ D.cuspidal)
    (he : ∀ e j, (m e).onClass j x = (m e).onClass j y) : x = y := by
  have vanish (a : D.source.Q) (ha : a ∈ D.cuspidal)
      (hz : ∀ e j, (m e).onClass j a = 0) : a = 0 := by
    obtain ⟨f, rfl⟩ := D.source.kernel.mkQ_surjective a
    obtain ⟨S, detect, recover⟩ := inv.exists_detecting
    apply detect f ha
    intro i hi
    obtain ⟨c, hc⟩ := recover i hi
    rw [hc f, Finsupp.sum]
    apply Finset.sum_eq_zero
    intro j _
    have hr : D.regularRow m j f = 0 := ((m j.1).onClass_apply j.2 f).symm.trans (hz j.1 j.2)
    rw [hr, mul_zero]
  exact sub_eq_zero.mp (vanish (x - y) (D.cuspidal.sub_mem hx hy)
    fun e j => by rw [map_sub, he e j, sub_self])

namespace LocalFamily.LeviRows
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {Z M : LocalFamily.{u,w} F} {A : Z.Grading} {p : Z.Proper} {d : DescentLaws.{u}}
  (L : Z.LeviRows d A p M)

/-- Existence on invariant cuspidal classes only. -/
def FixedDomain : Prop := ∀ a ∈ A.cusp p, L.source a ∈ M.transferDomain

/-- Stability of the cuspidal part of the domain under the prescribed group. -/
def StableDomain : Prop := ∀ x ∈ (M.diagram d).cuspidal, x ∈ M.transferDomain →
  ∀ g ∈ L.W, g x ∈ M.transferDomain

theorem domains_of_cuspidal (hc : (M.diagram d).cuspidal ≤ M.transferDomain) :
    L.FixedDomain ∧ L.StableDomain := by
  exact ⟨fun a ha => hc ((L.invariant a).mp ha).1,
    fun x hx _ g hg => hc (L.preserve g hg x hx)⟩

/-- Alignment transports any solution at a fixed class to a full lower solution. -/
theorem solves_fixed {a : (Z.M p).tests.Q} (ha : a ∈ A.cusp p) (e : M.Ell)
    {b : (M.upper e).tests.Q} (h : (M.main e).rows.Solves (L.source a) b) :
    (Z.lower p (L.orbit e).val (L.orbit e).property).rows.Solves a (L.align e b) := by
  obtain ⟨g, hg, r⟩ := L.compare e
  intro k
  obtain ⟨j, c, w, hr, hw, hn⟩ := r k
  apply h.eval_restrict a _ j k c w (hr b) _ hn
  intro i hi
  have eq : (g.trans L.source.symm) (L.source a) = a := by
    rw [LinearEquiv.trans_apply, ((L.invariant a).mp ha).2 g hg, L.source.symm_apply_apply]
  have hw' := hw i hi (L.source a)
  rw [eq] at hw'
  exact hw'

theorem detect_generic (lc : StableLocalStatement.{u}) (dom : L.FixedDomain)
    (inv : (M.diagram d).EllipticInversion (M.rows d))
    {a : (Z.M p).tests.Q} (ha : a ∈ A.cusp p)
    (hz : ∀ i (hi : Z.label i = some p), (Z.lower p i hi).GenericSolution a 0) : a = 0 := by
  apply L.source.injective
  rw [map_zero]
  apply inv.eq_of_onClass ((L.invariant a).mp ha).1 (Submodule.zero_mem _)
  intro e j
  obtain ⟨b, hb⟩ := dom a ha e
  have he := ((Z.lower p (L.orbit e).val (L.orbit e).property).generic_of_solves
    (L.solves_fixed ha e hb)).unique lc (hz _ _)
  have zero := (L.align e).injective (he.trans (map_zero _).symm)
  subst b
  exact (hb j).symm.trans ((map_zero _).trans (map_zero _).symm)

/-- Repeat the fixed pair coordinates on the elliptic list of the representative. -/
def expanded (y : ∀ i : Z.pairFiber p, (Z.Y i.val).tests.Q) : (M.diagram d).Elliptic :=
  fun e => (L.align e).symm (y (L.orbit e))

variable {y : ∀ i : Z.pairFiber p, (Z.Y i.val).tests.Q}

theorem fixed_of_solves (dom : L.StableDomain)
    (inv : (M.diagram d).EllipticInversion (M.rows d))
    (hy : ∀ i, y i ∈ (Z.diagram d).fixed i.val)
    {x : M.X.tests.Q} (hc : x ∈ (M.diagram d).cuspidal)
    (hx : ∀ e, (M.main e).rows.Solves x (L.expanded y e)) : L.source.symm x ∈ A.cusp p := by
  rw [L.invariant, L.source.apply_symm_apply]
  refine ⟨hc, fun g hg => ?_⟩
  apply inv.eq_of_onClass (L.preserve g hg x hc) hc
  intro e j
  obtain ⟨b, hb⟩ := dom x hc (fun e => ⟨_, hx e⟩) g hg e
  obtain ⟨e', h, a, ha, hr⟩ := L.permute g hg e
  have eq : (L.align e).symm (a (Z.relabel h (L.align e' (L.expanded y e')))) = b :=
    (hx e').compare hr hb
  have reindex (i k : Z.pairFiber p) (hk : i = k) : Z.relabel hk (y i) = y k := by subst k; rfl
  have eb : L.expanded y e = b := by
    simp only [expanded, LinearEquiv.apply_symm_apply, reindex, hy _ a ha] at eq
    exact eq
  rw [← eb] at hb
  exact (hb j).symm.trans (hx e j)

/-- Inverse cuspidal comparison on the representative gives full solutions on the fiber. -/
theorem lift_fixed (dom : L.StableDomain)
    (inv : (M.diagram d).EllipticInversion (M.rows d))
    {Ω : Type z} [TopologicalSpace Ω] {π : (M.diagram d).Regular (M.rows d) → Option Ω}
    (h : (M.diagram d).LocalComparison (M.rows d) π)
    (hy : ∀ i, y i ∈ A.stableCusp i.val ∧ y i ∈ (Z.diagram d).fixed i.val) :
    ∃ a : A.cusp p, ∀ i : Z.pairFiber p, (Z.lower p i.val i.property).rows.Solves a.val (y i) := by
  have ht : L.expanded y ∈ (M.diagram d).cuspidalTarget :=
    fun e _ => L.stable e _ (hy _)
  obtain ⟨f, hc, hr⟩ := h.exists_matching_test ht
  let x := M.X.tests.classOf f
  have hx (e : M.Ell) : (M.main e).rows.Solves x (L.expanded y e) :=
    fun j => (hr ⟨e, j⟩).symm.trans ((M.main e).rows.onClass_apply j f).symm
  have mem := L.fixed_of_solves dom inv (fun i => (hy i).2) hc hx
  refine ⟨⟨_, mem⟩, ?_⟩
  intro i
  obtain ⟨e, rfl⟩ := L.covers i
  have he := L.solves_fixed mem e (b := L.expanded y e) (by
    rw [L.source.apply_symm_apply]
    exact hx e)
  rw [expanded, LinearEquiv.apply_symm_apply] at he
  exact he

end LocalFamily.LeviRows
end Langlands.Endoscopy.SimultaneousTransfer
