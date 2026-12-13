import Mathlib.RingTheory.TensorProduct.Finite
import Langlands.Analysis.SmoothCartesianSection
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Invariant.Basic

/-! # Real directional words over the invariant symbols -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.CartanRadial

open scoped TensorProduct

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
local notation "V" => ℂ ⊗[ℝ] F
local notation "S" => SymmetricAlgebra ℂ (ℂ ⊗[ℝ] F)

/-- The constant-coefficient symbol of a real directional word. -/
def wordSymbol (w : List F) : S :=
  (w.map fun v => SymmetricAlgebra.ι ℂ V ((1 : ℂ) ⊗ₜ[ℝ] v)).prod

omit [FiniteDimensional ℝ F] in
private theorem span_wordSymbol (B : Subalgebra ℂ S) :
    Submodule.span B (Set.range (wordSymbol (F := F))) = ⊤ := by
  let N := Submodule.span B (Set.range (wordSymbol (F := F)))
  have main (p : S) : ∀ q ∈ N, p * q ∈ N := by
    induction p using SymmetricAlgebra.induction with
    | algebraMap c =>
      intro q hq
      exact N.smul_mem (algebraMap ℂ B c) hq
    | add x y hx hy =>
      intro q hq
      rw [add_mul]
      exact N.add_mem (hx q hq) (hy q hq)
    | mul x y hx hy =>
      intro q hq
      rw [mul_assoc]
      exact hx _ (hy q hq)
    | ι x =>
      induction x using TensorProduct.inductionOn with
      | add x y hx hy =>
        intro q hq
        rw [map_add, add_mul]
        exact N.add_mem (hx q hq) (hy q hq)
      | tmul c v =>
        intro q hq
        induction hq using Submodule.span_induction with
        | mem q h =>
          obtain ⟨w, rfl⟩ := h
          rw [show c ⊗ₜ[ℝ] v = c • ((1 : ℂ) ⊗ₜ[ℝ] v) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one], map_smul, smul_mul_assoc]
          exact N.smul_mem (algebraMap ℂ B c) (Submodule.subset_span (Set.mem_range_self (v :: w)))
        | zero => rw [mul_zero]; exact N.zero_mem
        | add x y _ _ hx hy => rw [mul_add]; exact N.add_mem hx hy
        | smul b x _ hx => rw [mul_smul_comm]; exact N.smul_mem b hx
  refine eq_top_iff.mpr fun p _ => ?_
  have h : (1 : S) ∈ N := Submodule.subset_span (Set.mem_range_self ([] : List F))
  simpa only [mul_one] using main p 1 h

/-- One finite list of real words suffices for every symbol, with coefficients
lifted through any map whose image contains the Weyl invariants. -/
theorem exists_residual_words {W Z : Type*} [Group W] [Finite W]
    (action : W →* S ≃ₐ[ℂ] S) (r : Z → S)
    (hr : ∀ p : S, (∀ j, action j p = p) → ∃ z, r z = p) :
    ∃ (l : ℕ) (u : Fin l → List F), ∀ p : S, ∃ z : Fin l → Z,
      p = ∑ j, wordSymbol (u j) * r (z j) := by
  classical
  let iso := SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℂ V)
  let : Algebra.FiniteType ℂ S := Algebra.FiniteType.of_surjective iso.symm.toAlgHom iso.symm.surjective
  let : MulSemiringAction W S :=
    { smul := fun w a => action w a
      one_smul := fun a => DFunLike.congr_fun (map_one action) a
      mul_smul := fun w v a => DFunLike.congr_fun (map_mul action w v) a
      smul_zero := fun w => map_zero (action w)
      smul_add := fun w => map_add (action w)
      smul_one := fun w => map_one (action w)
      smul_mul := fun w => map_mul (action w) }
  let : SMulCommClass W ℂ S := ⟨fun w c a => map_smul (action w) c a⟩
  let B := FixedPoints.subalgebra ℂ S W
  let : Algebra.FiniteType B S := Algebra.FiniteType.of_restrictScalars_finiteType ℂ _ _
  let : Module.Finite B S := (Algebra.IsInvariant.isIntegral B S W).finite
  have hfg : (Submodule.span B (Set.range (wordSymbol (F := F)))).FG := by
    rw [span_wordSymbol]
    exact Module.Finite.fg_top
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hfg
  rw [span_wordSymbol] at hspan
  let e := s.equivFin.symm
  have hw (j : Fin s.card) : ∃ w : List F, wordSymbol w = (e j).val := hs (e j).property
  choose u hu using hw
  refine ⟨s.card, u, fun p => ?_⟩
  have hp : p ∈ Submodule.span B (Set.range fun j => wordSymbol (u j)) := by
    simp only [hu]
    have he : Set.range (fun j => (e j).val) = (s : Set S) := by
      rw [show (fun j => (e j).val) = Subtype.val ∘ e from rfl, e.surjective.range_comp,
        Subtype.range_coe]
    rw [he, ← hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hp
  choose z hz using fun j => hr (c j).val (c j).property
  refine ⟨z, hc.symm.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [hz, mul_comm]
  rfl

end Langlands.RealReductive.CartanRadial
