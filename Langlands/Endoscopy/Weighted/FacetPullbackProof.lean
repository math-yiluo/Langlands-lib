import Langlands.Endoscopy.Weighted.FacetPullback

/-! # Lattice pullbacks along a closed cell and a positive cocharacter step -/

namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r u

section Coordinate

variable {K L : Type*} [Field K] [Field L] (G : GradedField K L)
  {e : ℕ} {a b : ℚ} (h : CutClosure e a b) {z : K}
  (hz : ∀ q : ℚ, G.val z = q → OnGrid e q)

include h hz

private theorem bound_iff_vanishing (hb : z ∈ G.piece b) :
    (a : WithTop ℚ) ≤ G.val z ↔ (b < a → G.reduce b ⟨z, hb⟩ = 0) := by
  rw [h.val_iff hz, and_iff_right ((G.mem_piece b z).mp hb), G.ker_reduce]

private theorem project_coordinate (ha : z ∈ G.piece a) (hb : z ∈ G.piece b) :
    (if b = a then G.reduce b ⟨z, hb⟩ else 0) = G.reduce a ⟨z, ha⟩ := by
  split
  · next he => subst b; rfl
  · next hn =>
      exact ((G.ker_reduce a _).mpr (h.strict_of_ne hn hz ((G.mem_piece a z).mp ha))).symm

end Coordinate

namespace Chart.Coordinates

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {f : C.Coordinates} {e : ℕ}
  {t : Transport R k} {v w : ToralPoint D ℚ} {d s : ℚ}

/-- The bounds at the starting point are read from the reduction at the closure point. -/
theorem Gridded.closureAt (hg : f.Gridded e) (hv : t.Position v) (hw : t.Position w)
    (hd : (f.leading v d).range ≤ t.grade v d) (hs : (f.leading w s).range ≤ t.grade w s)
    (hc : CellClosure (cuts R) e (v, d) (w, s)) : f.ClosureAt t v d w s hv hw hd hs := by
  have ht : CutClosure e d s := hc none
  have hr (a : R) : CutClosure e (rootDepth v d a) (rootDepth w s a) := hc (some a)
  have hle : f.lattice v d ≤ f.lattice w s := by
    intro X hX
    obtain ⟨h₁, h₂⟩ := (f.mem_lattice v d X).mp hX
    exact (f.mem_lattice w s X).mpr
      ⟨fun χ => ((ht.val_iff (hg.1 X χ)).mp (h₁ χ)).1,
       fun a => (((hr a).val_iff (hg.2 X a)).mp (h₂ a)).1⟩
  refine ⟨hle, ?_, ?_⟩
  · intro X
    have tor (χ : D.X) := bound_iff_vanishing P.graded ht (hg.1 X.val χ) (X.property.1 χ)
    have root (a : R) := bound_iff_vanishing P.graded (hr a) (hg.2 X.val a) (X.property.2 a)
    rw [f.mem_lattice]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun χ => (tor χ).mpr fun h => DFunLike.congr_fun (h₁ h) χ,
        fun a => (root a).mpr (h₂ a)⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun h => LinearMap.ext fun χ => (tor χ).mp (h₁ χ) h,
        fun a => (root a).mp (h₂ a)⟩
  · intro X
    have hX := hle X.property
    apply Subtype.ext
    apply Prod.ext
    · apply LinearMap.ext
      intro χ
      change (if s = d then (f.leading w s ⟨X.val, hX⟩).1 else 0) χ = (f.leading v d X).1 χ
      rw [apply_ite (fun H : ToralPoint D (AlgebraicClosure k) => H χ)]
      exact project_coordinate P.graded ht (hg.1 X.val χ) (X.property.1 χ) (hX.1 χ)
    · funext a
      exact project_coordinate P.graded (hr a) (hg.2 X.val a) (X.property.2 a) (hX.2 a)

end Chart.Coordinates

/-- Closed incidence gives the lattice comparison and, for a positive step, the
reduction fibre of the weight-two translate. -/
theorem pullback : PullbackStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C f e hg t v d w s hv hw hd hs hc
  have h := hg.closureAt hv hw hd hs hc
  refine ⟨h, ?_⟩
  intro μ δ hδ he hd' X hX
  subst v d
  obtain ⟨hle, hmem, hproj⟩ := h
  refine ⟨hle, ?_⟩
  intro Y
  rw [Transport.step_fibre hδ hw hv hX, hmem]
  constructor
  · rintro ⟨hY, hEq⟩
    exact ⟨hY, (hproj ⟨Y.val, hY⟩).symm.trans hEq⟩
  · rintro ⟨hY, hEq⟩
    exact ⟨hY, (hproj ⟨Y.val, hY⟩).trans hEq⟩

end Langlands.Endoscopy.Weighted.Facet
