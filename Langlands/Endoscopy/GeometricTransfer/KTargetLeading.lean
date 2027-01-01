import Langlands.Endoscopy.GeometricTransfer.KLeviAction

/-! # Stable leading terms on real K-spaces from nested regular rows -/

noncomputable section
open AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Transfer.Archimedean KOrbital
open scoped RealStable SimultaneousTransfer.PointInstances Transfer.Archimedean

namespace RealStable
variable {Y U V : RealStable}

/-- The output evaluation is a nonzero multiple of one input evaluation. -/
def Reads (r : Y.SI →ₗ[ℂ] V.SI) (p : Regular V.φ) (q : Regular Y.φ) : Prop :=
  ∃ b : ℂˣ, ∀ y, V.orbital.tests.eval p (r y) = (b : ℂ) * Y.orbital.tests.eval q y

theorem Reads.comp {r : Y.SI →ₗ[ℂ] U.SI} {s : U.SI →ₗ[ℂ] V.SI}
    {p : Regular V.φ} {u : Regular U.φ} {q : Regular Y.φ}
    (hs : Reads s p u) (hr : Reads r u q) : Reads (s.comp r) p q := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := hr
  refine ⟨a * b, fun y => ?_⟩
  rw [LinearMap.comp_apply, ha, hb, Units.val_mul, mul_assoc]

theorem LeviTerm.reads [IsAffineHom Y.J.X.hom] [IsAffineHom V.J.X.hom]
    {Q : AuxiliaryParabolic Y.E V.E} (D : LeviTerm Y V Q)
    (hd : Dense (common Y V Q)) (hz : V.ClosedZeros)
    {p : Regular V.φ} {q : Regular Y.φ} (h : Linked Y V Q q p) :
    Reads (D.restrict hd hz).toLinearMap p q :=
  ⟨1, fun y => (D.restrict_eval hd hz h y).trans (one_mul _).symm⟩

end RealStable

namespace KDiagram
open RealStable
variable {K : MW.KSpace} {C : Data K} (Z : KDiagram C) (G : Layers Z.diagram)

/-- An ambient evaluation seen by an irrelevant or higher-degree restriction. -/
def boundary (n : ℕ) (e : Z.E) (q : Regular (Z.upper e).φ) : Prop :=
  (∃ r p, Reads (Z.auxRestrict e r).toLinearMap p q) ∨
    ∃ r l, G.label (Z.pair e r) = some l ∧ n < G.degree l ∧
      ∃ p, Reads (Z.restrict e r).toLinearMap p q

/-- Rows of a further restriction, possibly after a Weyl identification, that
factor through some occurrence of the pair and a boundary evaluation. -/
def nested (n : ℕ) (i : Z.Plus) {V : RealStable}
    (w : (Z.stable i).SI →ₗ[ℂ] V.SI) : Set (Regular V.φ) := {p |
  ∃ e r, ∃ (h : Z.pair e r = i) (q : Regular (Z.upper e).φ), Z.boundary G n e q ∧
    Reads ((h.symm ▸ w : (Z.stable (Z.pair e r)).SI →ₗ[ℂ] V.SI).comp
      (Z.restrict e r).toLinearMap) p q}

variable {Z G} {n : ℕ} {y : Z.diagram.Extended} (hy : y ∈ Z.diagram.simultaneous)
  (below : G.targetBelow (n+1) y)

include hy below in
theorem boundary_zero {e : Z.E} {q : Regular (Z.upper e).φ} (h : Z.boundary G n e q) :
    (Z.upper e).orbital.tests.eval q (y (Z.top e)) = 0 := by
  rcases h with ⟨r, p, b, hb⟩ | ⟨r, l, hl, hn, p, b, hb⟩
  · have h0 : Z.auxRestrict e r (y (Z.top e)) = 0 := hy.2.2 e r
    apply (mul_eq_zero.mp (show (b : ℂ) * _ = 0 from
      (hb (y (Z.top e))).symm.trans ?_)).resolve_left b.ne_zero
    rw [ContinuousLinearMap.coe_coe, h0, map_zero]
  · have h0 : Z.restrict e r (y (Z.top e)) = 0 := (hy.2.1 e r).trans (below l _ hl hn)
    apply (mul_eq_zero.mp (show (b : ℂ) * _ = 0 from
      (hb (y (Z.top e))).symm.trans ?_)).resolve_left b.ne_zero
    rw [ContinuousLinearMap.coe_coe, h0, map_zero]

include hy below in
theorem nested_zero {i : Z.Plus} {V : RealStable} {w : (Z.stable i).SI →ₗ[ℂ] V.SI}
    (hz : V.ClosedZeros) (hd : Dense (Z.nested G n i w)) : w (y i) = 0 := by
  apply V.eq_of_dense hz hd
  rintro p ⟨e, r, h, q, hq, b, hb⟩
  subst i
  have he : Z.restrict e r (y (Z.top e)) = y (Z.pair e r) := hy.2.1 e r
  rw [← he, map_zero]
  exact (hb (y (Z.top e))).trans (by rw [boundary_zero hy below hq, mul_zero])

namespace ParabolicRows.WeylRows
variable {R : ∀ e i, (C i).Rows (Z.upper e).E} {A : Z.ParabolicRows G R} {p : Z.Proper}
  {M : KDiagram (Z.components p)} {S : ∀ e i, (Z.components p i).Rows (M.upper e).E}
  (W : A.WeylRows p M S)

/-- For each pair choose one datum above it on the full Levi diagram.
All proper restrictions at that datum admit dense nested rows. -/
def BoundaryRows : Prop :=
  ∀ i, ∃ d, W.orbit d = i ∧
    (∀ x, x ∈ Z.diagram.fixed (W.orbit d).val →
      (W.align d).symm x ∈ M.diagram.stableCuspidal d → x ∈ G.stableCusp (W.orbit d).val) ∧
    (∀ r, Dense (Z.nested G (G.degree p) (W.orbit d).val
      ((M.restrict d r).toLinearMap.comp (W.align d).symm.toLinearMap))) ∧
    (∀ r, Dense (Z.nested G (G.degree p) (W.orbit d).val
      ((M.auxRestrict d r).toLinearMap.comp (W.align d).symm.toLinearMap)))

include hy in
theorem leading {F : Layers M.diagram} (D : M.ParabolicRows F S) (h : W.BoundaryRows)
    (hb : G.targetBelow (G.degree p + 1) y) (i : G.Fiber p) : y i.val ∈ G.stableCusp i.val := by
  obtain ⟨d, rfl, hc, hr, ha⟩ := h i
  apply hc _ (hy.1 _)
  rw [M.mem_stableCuspidal]
  constructor
  · intro r
    obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (F.proper d r)
    exact nested_zero hy hb (D.proper l ⟨_, hl⟩).1 (hr r)
  · intro r
    obtain ⟨_, _, _, hz, _⟩ := D.irrelevant d r
    exact nested_zero hy hb hz (ha r)

end ParabolicRows.WeylRows

namespace ParabolicRows
variable {R : ∀ e i, (C i).Rows (Z.upper e).E} (A : Z.ParabolicRows G R)

/-- The full diagram on the smaller K-space, with its own parabolic rows
and the Weyl comparison with the ambient pair family. -/
structure LeviModel (p : Z.Proper) where
  M : KDiagram (Z.components p)
  S : ∀ e i, (Z.components p i).Rows (M.upper e).E
  F : Layers M.diagram
  D : M.ParabolicRows F S
  W : A.WeylRows p M S

theorem targetLeading (models : ∀ p ∈ G.reps, ∃ N : A.LeviModel p, N.W.BoundaryRows) :
    G.TargetLeading := by
  intro k z hz hbelow l i
  obtain ⟨N, h⟩ := models l.val l.property.1
  exact N.W.leading hz N.D h (by rw [l.property.2]; exact hbelow) i

end ParabolicRows
end KDiagram
end Langlands.Endoscopy.GeometricTransfer
