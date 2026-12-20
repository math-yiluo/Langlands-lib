import Langlands.Endoscopy.SimultaneousTransfer.Filtration
import Langlands.Endoscopy.SimultaneousTransfer.Elliptic

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w z
namespace Layers
variable {D : Diagram.{u,v,w}} (L : Layers D) (p : D.Proper)

/-- Identify two entries in the same fiber along equality of their labels. -/
def transport {i k : L.Fiber p} (h : i = k) (x : (D.stable i.val).Q) : (D.stable k.val).Q :=
  h ▸ x

/-- Relation between the full list of elliptic data of a Levi and the pair
representatives retained by the ambient diagram, in fixed measure coordinates. -/
structure LeviAction (M : Diagram.{u,v,w}) (T : M.source.Q →ₗ[ℂ] M.Elliptic) where
  source : (D.levi p).Q ≃ₗ[ℂ] M.source.Q
  W : Subgroup (M.source.Q ≃ₗ[ℂ] M.source.Q)
  preserve : ∀ g ∈ W, ∀ x ∈ M.cuspidal, g x ∈ M.cuspidal
  invariant : ∀ x, x ∈ L.cusp p ↔ source x ∈ M.cuspidal ∧ ∀ g ∈ W, g (source x) = source x
  orbit : M.E → L.Fiber p
  covers : Function.Surjective orbit
  align : ∀ e, (M.stable (M.top e)).Q ≃ₗ[ℂ] (D.stable (orbit e).val).Q
  stable : ∀ e y, y ∈ L.stableCusp (orbit e).val ⊓ D.fixed (orbit e).val →
    (align e).symm y ∈ M.stableCuspidal e ⊓ M.fixed (M.top e)
  compare : ∀ e, ∃ g ∈ W, ∀ x, align e (T (source x) e) =
    L.transfer p (orbit e).val (orbit e).property (source.symm (g (source x)))
  equivariant : ∀ g ∈ W, ∀ e, ∃ e', ∃ h : orbit e' = orbit e, ∃ a ∈ D.aut (orbit e).val,
    ∀ x, align e (T (g x) e) = a (L.transport p h (align e' (T x e')))

namespace LeviAction
variable {L p} {M : Diagram.{u,v,w}} {T : M.source.Q →ₗ[ℂ] M.Elliptic} (A : L.LeviAction p M T)

def expand (y : ∀ i : L.Fiber p, (D.stable i.val).Q) : M.Elliptic :=
  fun e => (A.align e).symm (y (A.orbit e))

theorem expand_mem {y : ∀ i : L.Fiber p, (D.stable i.val).Q}
    (hy : ∀ i, y i ∈ L.stableCusp i.val ⊓ D.fixed i.val) : A.expand y ∈ M.cuspidalTarget :=
  fun e _ => A.stable e _ (hy (A.orbit e))

include A in
theorem compare_fixed (x : (D.levi p).Q) (hx : x ∈ L.cusp p) (e : M.E) :
    A.align e (T (A.source x) e) = L.transfer p (A.orbit e).val (A.orbit e).property x := by
  obtain ⟨g, hg, h⟩ := A.compare e
  rw [h x, ((A.invariant x).mp hx).2 g hg, A.source.symm_apply_apply]

theorem fixes {y : ∀ i : L.Fiber p, (D.stable i.val).Q}
    (hy : ∀ i, y i ∈ D.fixed i.val) {x : M.source.Q} (hx : T x = A.expand y)
    (g : M.source.Q ≃ₗ[ℂ] M.source.Q) (hg : g ∈ A.W) : T (g x) = T x := by
  have ht (i k : L.Fiber p) (h : i = k) : L.transport p h (y i) = y k := by subst k; rfl
  funext e
  obtain ⟨e', h, a, ha, he⟩ := A.equivariant g hg e
  apply (A.align e).injective
  rw [he, hx]
  simp only [expand, LinearEquiv.apply_symm_apply, ht]
  exact hy _ a ha

include A in
theorem detect (ker : ∀ x ∈ M.cuspidal, T x = 0 → x = 0)
    (x : (D.levi p).Q) (hx : x ∈ L.cusp p)
    (hz : ∀ i : L.Fiber p, L.transfer p i.val i.property x = 0) : x = 0 := by
  apply A.source.injective
  rw [map_zero]
  apply ker _ ((A.invariant x).mp hx).1
  funext e
  apply (A.align e).injective
  exact (A.compare_fixed x hx e).trans ((hz _).trans (map_zero _).symm)

include A in
theorem lift (ker : ∀ x ∈ M.cuspidal, T x = 0 → x = 0)
    (onto : M.cuspidalTarget ≤ M.cuspidal.map T)
    (y : ∀ i : L.Fiber p, (D.stable i.val).Q)
    (hy : ∀ i, y i ∈ L.stableCusp i.val ⊓ D.fixed i.val) :
    ∃ x : L.cusp p, ∀ i : L.Fiber p, L.transfer p i.val i.property x.val = y i := by
  obtain ⟨x, hc, hx⟩ := onto (A.expand_mem hy)
  have mem : A.source.symm x ∈ L.cusp p := by
    rw [A.invariant, A.source.apply_symm_apply]
    refine ⟨hc, fun g hg => sub_eq_zero.mp (ker _ (M.cuspidal.sub_mem (A.preserve g hg x hc) hc) ?_)⟩
    rw [map_sub, A.fixes (fun i => (hy i).2) hx g hg, sub_self]
  refine ⟨⟨A.source.symm x, mem⟩, ?_⟩
  intro i
  obtain ⟨e, rfl⟩ := A.covers i
  change L.transfer p _ _ (A.source.symm x) = _
  rw [← A.compare_fixed _ mem e, A.source.apply_symm_apply, hx]
  exact (A.align e).apply_symm_apply _

end LeviAction

/-- Analytic inputs for one smaller diagram, before taking Weyl invariants. -/
structure LeviData where
  M : Diagram.{u,v,w}
  m : M.Rows
  T : M.source.Q →ₗ[ℂ] M.Elliptic
  transfer : M.Transfers m T
  action : L.LeviAction p M T
  determines : ∀ e, (m e).Determines
  inverse : M.EllipticInversion m
  Ω : Type z
  [topology : TopologicalSpace Ω]
  label : M.Regular m → Option Ω
  localComparison : M.LocalComparison m label

end Layers

/-- Derive both proper-piece inputs from elliptic inversion and local
comparison for the individual Levis, with the indicated equivariance. -/
def ProperPiecesStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}) (L : Layers D),
    (∀ p ∈ L.reps, Nonempty (L.LeviData.{u,v,w,z} p)) → L.ProperDetection ∧ L.ProperLifting

end Langlands.Endoscopy.SimultaneousTransfer
