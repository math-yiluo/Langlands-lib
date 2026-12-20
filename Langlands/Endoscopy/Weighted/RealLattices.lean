import Langlands.Endoscopy.Weighted.PairedSplitting
import Langlands.Endoscopy.Nonstandard.AnnihilatorSaturation
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

/-! # Complementary real spaces and integral projected lattices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.CenterPresentation
open Nonstandard TensorProduct

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] {X W : Type*} [AddCommGroup X]
  [AddCommGroup W] [Module ℚ W] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem clear (A : AddSubgroup W) {w : W} (h : w ∈ Submodule.span ℚ (A : Set W)) :
    w ∈ latticeSaturation A := by
  induction h using Submodule.span_induction with
  | mem x hx => exact le_latticeSaturation A hx
  | zero => exact (latticeSaturation A).zero_mem
  | add _ _ _ _ hx hy => exact (latticeSaturation A).add_mem hx hy
  | smul r x _ hx =>
    obtain ⟨n, hn, hn'⟩ := hx
    refine ⟨r.den * n, Nat.mul_pos r.den_pos hn, ?_⟩
    rw [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ n, smul_comm (n : ℚ) r,
      ← Nat.cast_smul_eq_nsmul ℚ r.den, smul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul, Nat.cast_smul_eq_nsmul]
    exact A.zsmul_mem hn' _

variable (P : CenterPresentation ι X W)

/-- Pull the denominator calculation back to the finitely generated source. -/
theorem finite_of_span [Module.Finite ℤ X] (A : AddSubgroup W) (L : ι)
    (h : Submodule.span ℚ (P.lattice L : Set W) ≤ Submodule.span ℚ (A : Set W)) :
    A.IsFiniteRelIndex (P.lattice L) := by
  have hh : P.relations L ≤ latticeSaturation (A.comap P.q) := by
    intro x hx
    have hm : P.q x ∈ P.lattice L := ⟨x, hx, rfl⟩
    obtain ⟨n, hn, hn'⟩ := clear A (h (Submodule.subset_span hm))
    exact ⟨n, hn, show P.q (n • x) ∈ A by rwa [map_nsmul]⟩
  have := isFiniteRelIndex_latticeSaturation (A.comap P.q)
  constructor
  rw [lattice, ← AddSubgroup.relIndex_comap]
  exact mt (AddSubgroup.relIndex_eq_zero_of_le_right hh) this.relIndex_ne_zero

/-- A common real realization of the rational span of each projected lattice. -/
structure Realization (G : LeviSpaces ι V) where
  f : ℝ ⊗[ℚ] W →ₗ[ℝ] V
  inj : Function.Injective f
  image : ∀ L, ((Submodule.span ℚ (P.lattice L : Set W)).baseChange ℝ).map f = G.relative L

namespace Realization
variable {P} {G : LeviSpaces ι V} (R : P.Realization G)

/-- Scalar extension followed by the given embedding reflects inclusion. -/
theorem le_iff {A B : Submodule ℚ W} :
    (A.baseChange ℝ).map R.f ≤ (B.baseChange ℝ).map R.f ↔ A ≤ B := by
  rw [Submodule.map_le_map_iff_of_injective R.inj, Submodule.baseChange_le_iff]

include R in
theorem disjoint {A B : ι} (h : Disjoint (G.relative A) (G.relative B)) :
    Disjoint (P.lattice A) (P.lattice B) := by
  let U := Submodule.span ℚ (P.lattice A : Set W)
  let Z := Submodule.span ℚ (P.lattice B : Set W)
  have he : U ⊓ Z ≤ ⊥ := by
    apply R.le_iff.mp
    rw [Submodule.baseChange_bot, Submodule.map_bot, ← disjoint_iff.mp h,
      ← R.image A, ← R.image B]
    exact le_inf (Submodule.map_mono (Submodule.baseChange_mono ℝ inf_le_left))
      (Submodule.map_mono (Submodule.baseChange_mono ℝ inf_le_right))
  exact disjoint_iff.mpr (bot_unique fun _ hx => he ⟨Submodule.subset_span hx.1,
    Submodule.subset_span hx.2⟩)

include R in
theorem span_le {L A B : ι} (h : G.relative L ≤ G.relative A ⊔ G.relative B) :
    Submodule.span ℚ (P.lattice L : Set W) ≤
      Submodule.span ℚ ((P.lattice A ⊔ P.lattice B : AddSubgroup W) : Set W) := by
  apply R.le_iff.mp
  rw [R.image]
  refine h.trans (sup_le ?_ ?_)
  · rw [← R.image]
    exact R.le_iff.mpr (Submodule.span_mono (show P.lattice A ≤ P.lattice A ⊔ P.lattice B from le_sup_left))
  · rw [← R.image]
    exact R.le_iff.mpr (Submodule.span_mono (show P.lattice B ≤ P.lattice A ⊔ P.lattice B from le_sup_right))

include R in
/-- Nonzero real determinants supply the two lattice hypotheses for splitting. -/
theorem complements [FiniteDimensional ℝ V] [Module.Finite ℤ X] (L A B : ι)
    (hd : G.d L A B ≠ 0) : P.Complements L A B := by
  obtain ⟨_, _, hdj, hs⟩ := (G.d_ne_zero_iff L A B).mp hd
  exact ⟨R.disjoint hdj, P.finite_of_span _ L (R.span_le hs.ge)⟩

end Realization
end Langlands.Endoscopy.Weighted.CenterPresentation
