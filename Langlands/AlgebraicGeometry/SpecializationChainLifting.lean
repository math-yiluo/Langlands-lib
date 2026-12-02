import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # Lifting specialization chains along generalizing maps -/

open CategoryTheory CategoryTheory.Limits Topology AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.SpecializationChain

/-- A chain of generizations `y 0 ⤳ ⋯` (with `y (i + 1) ⤳ y i`) lifts along a generalizing map,
starting from any preimage of `y 0`. -/
theorem exists_lift_of_generalizingMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : GeneralizingMap f) {m : ℕ} (y : Fin (m + 1) → Y)
    (hspec : ∀ i : Fin m, y i.succ ⤳ y i.castSucc) (x₀ : X) (hx₀ : f x₀ = y 0) :
    ∃ x : Fin (m + 1) → X, x 0 = x₀ ∧ (∀ i, f (x i) = y i) ∧
      ∀ i : Fin m, x i.succ ⤳ x i.castSucc := by
  induction m with
  | zero =>
    refine ⟨fun _ => x₀, rfl, fun i => ?_, fun i => i.elim0⟩
    rw [Fin.fin_one_eq_zero i]
    exact hx₀
  | succ m ih =>
    obtain ⟨x, hx0, hxy, hxs⟩ := ih (fun i => y i.castSucc)
      (fun i => by simpa only [Fin.succ_castSucc] using hspec i.castSucc) hx₀
    have hlast : y (Fin.last (m + 1)) ⤳ f (x (Fin.last m)) := by
      rw [hxy, ← Fin.succ_last]
      exact hspec (Fin.last m)
    obtain ⟨x', hx's, hx'y⟩ := hf hlast
    refine ⟨Fin.snoc x x', ?_, fun i => ?_, fun i => ?_⟩
    · rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      exact hx0
    · induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hx'y
      | cast i => rw [Fin.snoc_castSucc]; exact hxy i
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact hx's
      | cast i =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hxs i

/-- Let `f : X ⟶ S`, let `g : S' ⟶ S` be a preimmersion (for instance the inclusion of a closed
point) and `h : T ⟶ S'` flat. A chain of generizations in `X` lying over the image of `g`
lifts along the projection `X ×_S T ⟶ X` (for the composite `h ≫ g`), starting from any
preimage of its first point. -/
theorem exists_lift_pullback_fst {X S S' T : Scheme} (f : X ⟶ S) (g : S' ⟶ S) (h : T ⟶ S')
    [IsPreimmersion g] [Flat h] {m : ℕ} (y : Fin (m + 1) → X)
    (hy : ∀ i, f (y i) ∈ Set.range g) (hspec : ∀ i : Fin m, y i.succ ⤳ y i.castSucc)
    (x₀ : ↑(pullback f (h ≫ g))) (hx₀ : pullback.fst f (h ≫ g) x₀ = y 0) :
    ∃ x : Fin (m + 1) → ↑(pullback f (h ≫ g)), x 0 = x₀ ∧
      (∀ i, pullback.fst f (h ≫ g) (x i) = y i) ∧ ∀ i : Fin m, x i.succ ⤳ x i.castSucc := by
  set ι := pullback.fst f g
  set q := (pullbackLeftPullbackSndIso f g h).inv ≫ pullback.fst (pullback.snd f g) h
  have hq : q ≫ ι = pullback.fst f (h ≫ g) := by
    simp only [q, ι, Category.assoc, pullbackLeftPullbackSndIso_inv_fst]
  have hemb : IsEmbedding ι := ι.isEmbedding
  have hrange : ∀ i, ∃ w, ι w = y i := by
    intro i
    have : y i ∈ Set.range ι := by
      rw [Scheme.Pullback.range_fst]
      exact hy i
    exact this
  choose w hw using hrange
  have hwspec : ∀ i : Fin m, w i.succ ⤳ w i.castSucc := by
    intro i
    rw [← hemb.specializes_iff, hw, hw]
    exact hspec i
  have hqx₀ : q x₀ = w 0 := by
    apply hemb.injective
    rw [hw, ← hx₀, ← hq]
    rfl
  obtain ⟨x, hx0, hxw, hxs⟩ := exists_lift_of_generalizingMap (Flat.generalizingMap q) w hwspec
    x₀ hqx₀
  refine ⟨x, hx0, fun i => ?_, hxs⟩
  rw [← hq, Scheme.Hom.comp_apply, hxw, hw]

end Langlands.AlgebraicGeometry.SpecializationChain
