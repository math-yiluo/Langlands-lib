import Langlands.Endoscopy.Cover.AdmissibleSet

/-! # Comparison of admissible root data with the field-valued transfer factor data -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Endoscopy.Cover
open TransferFactor
open scoped Classical

universe u

/-- Restricting a family to the finite subtype preserves the field conditions. -/
theorem admissibleRoots : AdmissibleRootsStatement.{u} := by
  intro F K _ _ _ _ G _ T i hG hi hT D ρ
  have fixed (a b : ↥(rootFinset K i)) (s : K ≃ₐ[F] K) :
      D.act s a = b ↔ ρ s a.val = b.val := Subtype.ext_iff
  have sy (a : ↥(rootFinset K i)) : D.Symmetric a ↔ IsSymmetric ρ a.val :=
    exists_congr (fun s => fixed a (D.neg a) s)
  have field (a : ↥(rootFinset K i)) : D.fieldUnits a = rootFieldUnits ρ a.val := by
    ext x
    exact forall_congr' fun s => imp_congr (fixed a a s) Iff.rfl
  have pair (a : ↥(rootFinset K i)) : D.pairUnits a = pmRootFieldUnits ρ a.val := by
    ext x
    exact forall_congr' fun s => imp_congr (or_congr (fixed a a s) (fixed a (D.neg a) s)) Iff.rfl
  have norm (a : ↥(rootFinset K i)) (x : Kˣ) : D.IsNorm a x ↔ IsRootNorm ρ a.val x := by
    unfold CoverDatum.IsNorm IsRootNorm
    rw [field]
    exact exists_congr fun _ => and_congr_right fun _ => exists_congr fun s =>
      and_congr (fixed a (D.neg a) s) Iff.rfl
  have sign (a : ↥(rootFinset K i)) (x : Kˣ) :
      (if D.IsNorm a x then (1 : ℂˣ) else -1) = (if IsRootNorm ρ a.val x then 1 else -1) := by
    by_cases h : D.IsNorm a x
    · rw [ite_eq_left h, ite_eq_left ((norm a x).mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt (norm a x).mpr h)]
  refine ⟨fun a => ⟨sy a, field a, pair a, norm a⟩, fun χ => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩
  · intro h
    have m := h.map_mul
    have g := h.galois
    have n := h.neg
    have q := h.quadratic
    simp only [field, pair, sy, sign] at m g n q
    exact ⟨fun a ha => m ⟨a, ha⟩, fun s a ha => g s ⟨a, ha⟩,
      fun a ha => n ⟨a, ha⟩, fun a ha => q ⟨a, ha⟩⟩
  · intro h
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> simp only [field, pair, sy, sign]
    · exact fun a => h.map_mul a.val a.property
    · exact fun s a => h.galois s a.val a.property
    · exact fun a => h.neg a.val a.property
    · exact fun a => h.quadratic a.val a.property
  · intro h a ha
    have c := h ⟨a, ha⟩
    rw [field] at c
    exact c
  · intro h a
    rw [field]
    exact h a.val a.property

end Langlands.Endoscopy.Cover
