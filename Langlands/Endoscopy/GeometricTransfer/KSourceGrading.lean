import Langlands.Endoscopy.GeometricTransfer.KSourceLifts
import Langlands.Endoscopy.GeometricTransfer.KTargetLeading

/-! # Detecting the source graded pieces on real K-spaces -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer KOrbital
open scoped RealStable

variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} {G : Layers Z.diagram}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {A : Z.ParabolicRows G R}

namespace SourceRows
variable (D : Z.SourceRows)

/-- Levi columns admitting a common regular realization in the specified ambient set. -/
def pull (p : Z.Proper) (s : Set (Column K)) : Set (Column (Z.levi p)) :=
  {q | ∃ z : D.Pair p, z.val.2 = q ∧ z.val.1 ∈ s}

/-- Ambient evaluations proportional to one coming from the specified Levis. -/
def fromLevis (s : Set Z.Proper) : Set (Column K) := {q |
  ∃ p ∈ s, ∃ (z : D.Pair p) (b : ℂ), ∀ x : I C,
    (KOrbital.invariant C).tests.eval q x = b * (KOrbital.invariant C).tests.eval z.val.1 x}

variable {D}

theorem pull_zero {p : Z.Proper} {s : Set (Column K)} {x : I C}
    (h : ∀ q ∈ s, (KOrbital.invariant C).tests.eval q x = 0) :
    ∀ q ∈ D.pull p s, (KOrbital.invariant (Z.components p)).tests.eval q (Z.constant p x) = 0 := by
  rintro _ ⟨z, rfl, hz⟩
  rw [D.eval p z x, h _ hz]

theorem constant_zero {p : Z.Proper} {s : Set (Column K)} {x : I C}
    (hd : DenseColumns (Z.components p) (D.pull p s))
    (h : ∀ q ∈ s, (KOrbital.invariant C).tests.eval q x = 0) : Z.constant p x = 0 := by
  apply KOrbital.eq_of_dense _ (D.closed p) hd
  intro q hq
  rw [map_zero]
  exact pull_zero h q hq

theorem fromLevis_zero {s : Set Z.Proper} {x : I C} (h : ∀ p ∈ s, Z.constant p x = 0) :
    ∀ q ∈ D.fromLevis s, (KOrbital.invariant C).tests.eval q x = 0 := by
  rintro q ⟨p, hp, z, b, hb⟩
  rw [hb x, ← D.eval p z x, h p hp, map_zero, mul_zero]

/-- At each degree, the representatives see a dense set in each Levi. -/
def Covers (D : Z.SourceRows) (G : Layers Z.diagram) : Prop :=
  ∀ r, DenseColumns (Z.components r)
    (D.pull r (D.fromLevis {p | p ∈ G.reps ∧ G.degree p = G.degree r}))

theorem Covers.detect (h : D.Covers G) (n : ℕ) (x : I C) (hb : G.sourceBelow (n+1) x)
    (hz : ∀ p : G.AtDegree n, Z.constant p.val x = 0) : G.sourceBelow n x := by
  intro r hr
  rcases hr.eq_or_lt with he | hl
  · apply constant_zero (h r)
    apply fromLevis_zero
    rintro p ⟨hp, hd⟩
    exact hz ⟨p, hp, hd.trans he.symm⟩
  · exact hb r hl

variable (D) (p : Z.Proper)

/-- Transport on the Levi and on the ambient space with the same scalar. -/
def compatible (g : I (Z.components p) ≃ₗ[ℂ] I (Z.components p)) : Set (Column (Z.levi p)) :=
  {q | ∃ (z w : D.Pair p) (b : ℂ), z.val.2 = q ∧
    (∀ a, (KOrbital.invariant (Z.components p)).tests.eval q (g a) =
      b * (KOrbital.invariant (Z.components p)).tests.eval w.val.2 a) ∧
    ∀ x : I C, (KOrbital.invariant C).tests.eval z.val.1 x =
      b * (KOrbital.invariant C).tests.eval w.val.1 x}

variable {D p}

theorem fixed {g : I (Z.components p) ≃ₗ[ℂ] I (Z.components p)}
    (hd : DenseColumns (Z.components p) (D.compatible p g)) (x : I C) :
    g (Z.constant p x) = Z.constant p x := by
  apply KOrbital.eq_of_dense _ (D.closed p) hd
  rintro _ ⟨z, w, b, rfl, hg, ha⟩
  rw [hg, D.eval p w, D.eval p z, ha]

end SourceRows

namespace ParabolicRows.LeviModel
variable {p : Z.Proper} (N : A.LeviModel p) (D : Z.SourceRows)

/-- Further Levi rows come from higher degrees, and Weyl operators respect
ambient columns. Both comparisons are required only on dense sets. -/
def SourceComparison : Prop :=
  (∃ E : N.M.SourceRows, ∀ r, DenseColumns (N.M.components r)
    (E.pull r (D.pull p (D.fromLevis {s | G.degree p < G.degree s})))) ∧
  ∀ g ∈ N.W.W, DenseColumns (Z.components p) (D.compatible p g)

variable {N D}

theorem SourceComparison.leading (h : N.SourceComparison D) {x : I C}
    (hb : G.sourceBelow (G.degree p + 1) x) : Z.constant p x ∈ G.cusp p := by
  apply (N.W.invariant _).mpr
  refine ⟨(N.M.mem_cuspidal _).mpr ?_, fun g hg => SourceRows.fixed (h.2 g hg) x⟩
  obtain ⟨E, he⟩ := h.1
  intro r
  apply SourceRows.constant_zero (he r)
  apply SourceRows.pull_zero
  exact SourceRows.fromLevis_zero (fun s hs => hb s hs)

end ParabolicRows.LeviModel

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {τ : SmoothInvariant C P} {D : Z.SourceRows}

theorem ParabolicRows.sourceGrading (A : Z.ParabolicRows G R)
    (models : ∀ p ∈ G.reps, ∃ N : A.LeviModel p, N.SourceComparison D)
    (cover : D.Covers G) (hf : G.reps.Finite) (H : D.Germs G τ) : G.SourceGrading where
  leading n x hb p := by
    obtain ⟨N, h⟩ := models p.val p.property.1
    exact h.leading (by rw [p.property.2]; exact hb)
  detect := cover.detect
  lift := H.lift hf

end Langlands.Endoscopy.GeometricTransfer.KDiagram
