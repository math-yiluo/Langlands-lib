import Langlands.Endoscopy.GeometricTransfer.KContinuousFamily
import Langlands.Endoscopy.GeometricTransfer.KRowTransport
import Langlands.Endoscopy.SimultaneousTransfer.LeviInvariants

/-! # Weyl action and the real cuspidal pieces of proper Levis -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer KOrbital RealCusp
open scoped RealStable

variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} {G : Layers Z.diagram}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} (A : Z.ParabolicRows G R) (p : Z.Proper)
  (M : KDiagram (Z.components p)) (S : ∀ e i, (Z.components p i).Rows (M.upper e).E)

/-- Identification of the stable quotients of two equal pair indices. -/
def pairEquiv {p : Z.Proper} {i k : G.Fiber p} (h : i = k) :
    (Z.stable i.val).SI ≃ₗ[ℂ] (Z.stable k.val).SI := by
  cases h
  exact LinearEquiv.refl _ _

theorem pairEquiv_apply {p : Z.Proper} {i k : G.Fiber p} (h : i = k) (x : (Z.stable i.val).SI) :
    pairEquiv h x = G.transport p h x := by cases h; rfl

namespace ParabolicRows

/-- The full elliptic indexing of one Levi, before division by the Weyl action,
compared to the pair representatives in the ambient diagram. -/
structure WeylRows where
  W : Subgroup (I (Z.components p) ≃ₗ[ℂ] I (Z.components p))
  preserve : ∀ g ∈ W, ∀ x ∈ M.diagram.cuspidal, g x ∈ M.diagram.cuspidal
  invariant : ∀ x, x ∈ G.cusp p ↔ x ∈ M.diagram.cuspidal ∧ ∀ g ∈ W, g x = x
  orbit : M.E → G.Fiber p
  covers : Function.Surjective orbit
  align : ∀ e, (M.upper e).SI ≃ₗ[ℂ] (Z.stable (orbit e).val).SI
  stable : ∀ e y, y ∈ G.stableCusp (orbit e).val ⊓ Z.diagram.fixed (orbit e).val →
    (align e).symm y ∈ M.diagram.stableCuspidal e ⊓ M.diagram.fixed (M.top e)
  compare : ∀ e, ∃ g ∈ W, M.RowTransport (Z.leviDiagram G p) S (A.lower p) e (orbit e)
    g.toLinearMap (align e).toLinearMap
  permute : ∀ g ∈ W, ∀ e, ∃ e', ∃ h : orbit e' = orbit e, ∃ a ∈ Z.aut (orbit e).val,
    M.RowTransport M S S e' e g.toLinearMap
      ((((align e').trans (pairEquiv h)).trans a).trans (align e).symm).toLinearMap

namespace WeylRows
variable {A p M S} (W : A.WeylRows p M S)
  {L : ∀ e, I (Z.components p) →L[ℂ] (M.upper e).SI}

/-- Compare transfers and prove their equivariance from the two row comparisons. -/
def action (ht : ∀ e, (M.rows S e).IsTransfer (L e).toLinearMap) :
    G.LeviAction p M.diagram (M.tests L).toLinearMap where
  source := LinearEquiv.refl _ _
  W := W.W
  preserve := W.preserve
  invariant := W.invariant
  orbit := W.orbit
  covers := W.covers
  align := W.align
  stable := W.stable
  compare e := by
    obtain ⟨g, hg, h⟩ := W.compare e
    exact ⟨g, hg, h.commute (ht e) (A.lowerTransfer p (W.orbit e))⟩
  equivariant g hg e := by
    obtain ⟨e', h, a, ha, hrow⟩ := W.permute g hg e
    refine ⟨e', h, a, ha, fun x => ?_⟩
    have he : (W.align e).symm (a (pairEquiv h (W.align e' (L e' x)))) = L e (g x) :=
      hrow.commute (ht e') (ht e) x
    change W.align e (L e (g x)) = a (G.transport p h (W.align e' (L e' x)))
    rw [← he, LinearEquiv.apply_symm_apply, pairEquiv_apply]

universe t
variable (ht : ∀ e, (M.rows S e).IsTransfer (L e).toLinearMap)
  {F : Layers M.diagram} (D : M.ParabolicRows F S)
  {X : Coordinates.{0,0,0,t} M.diagram (M.rows S)} {B : X.Tori} {patches : Set X.Patch}
  (hd : X.Descent B patches) (hr : X.Rows)

include W ht hd hr in
/-- Cuspidal detection on the full Levi implies detection on the pair representatives. -/
theorem detect (x : I (Z.components p)) (hx : x ∈ G.cusp p)
    (hz : ∀ i : G.Fiber p, G.transfer p i.val i.property x = 0) : x = 0 :=
  (W.action ht).detect (Coordinates.detect hd hr (T := (M.tests L).toLinearMap) (fun e => ht e))
    x hx hz

include W ht D hd hr in
/-- Lift all the invariant pair coordinates together. Cuspidal injectivity forces
the resulting full Levi class to be fixed by the Weyl action. -/
theorem lift (y : ∀ i : G.Fiber p, (Z.stable i.val).SI)
    (hy : ∀ i, y i ∈ G.stableCusp i.val ⊓ Z.diagram.fixed i.val) :
    ∃ x : G.cusp p, ∀ i : G.Fiber p, G.transfer p i.val i.property x.val = y i := by
  have ht' : M.diagram.Transfers (M.rows S) (M.tests L).toLinearMap := fun e => ht e
  apply (W.action ht).lift (Coordinates.detect hd hr ht') _ y hy
  apply Coordinates.lift hd hr ht'
  intro x hx
  have hx' : (KOrbital.testCoord (Z.components p) (I (Z.components p))).symm x ∈
      M.measuredCuspidal := by
    rw [M.mem_measuredCuspidal, LinearEquiv.apply_symm_apply]
    exact (M.mem_cuspidal x).mp hx
  have h := D.measured_cusp ht (Submodule.mem_map.mpr ⟨_, hx', rfl⟩)
  change M.ellipticCoord (M.measuredTests L _) ∈ M.diagram.cuspidalTarget at h
  rw [M.measured_coord, LinearEquiv.apply_symm_apply] at h
  exact h

end WeylRows
end ParabolicRows
end Langlands.Endoscopy.GeometricTransfer.KDiagram
