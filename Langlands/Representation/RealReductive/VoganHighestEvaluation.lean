import Langlands.Representation.RealReductive.VoganLieHighest
import Langlands.Algebra.HarishChandra.HighestWeightNegativeWords

/-! # Detection of highest vectors by a Cartan covariant functional -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra Langlands.Archimedean LieModule
attribute [local instance 100] LieRing.ofAssociativeRing
variable {Q V : Type*} [LieRing Q] [LieAlgebra ℂ Q] [FiniteDimensional ℂ Q]
  [AddCommGroup V] [Module ℂ V] {H : LieSubalgebra ℂ Q}
  {π : Q →ₗ⁅ℂ⁆ Module.End ℂ V} {Y Z : H} {μ δ : Module.Dual ℂ H}
  {v : V} {f : Module.Dual ℂ V}

private theorem sum_re_nonpos {n : ℕ} (a : Fin n → ℂ) (l : List (Fin n))
    (hl : ∀ i ∈ l, (a i).re ≤ 0) : (l.map a).sum.re ≤ 0 := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.sum_cons, Complex.add_re]
    exact add_nonpos (hl i (by simp)) (ih fun j hj => hl j (List.mem_cons_of_mem _ hj))

omit [FiniteDimensional ℂ Q] in
private theorem detected_weight {x : V} (hf : ∀ (t : H) (w : V), f (π (t : Q) w) = δ t * f w)
    (hx : f x ≠ 0) (t : H) {a : ℂ} (ha : π (t : Q) x = a • x) : δ t = a := by
  apply mul_right_cancel₀ hx
  rw [← hf, ha, map_smul, smul_eq_mul]

/-- If `Y` refines the weak ordering given by `Z` and `μ` satisfies the
indicated comparison, a separating covariant functional detects the highest
line itself. In particular its character is the highest weight. -/
theorem IsHighest.detected (hv : IsHighest π Y μ v)
    (hC : IsSplitCartan H) (hY : IsRealRegular H Y)
    (href : ∀ χ : H → ℂ, weightSpace Q χ ≠ ⊥ → (χ Y).re < 0 → (χ Z).re ≤ 0)
    (hcmp : (δ Z).re ≤ (μ Z).re → (μ Y).re ≤ (δ Y).re)
    (hf : ∀ (t : H) (w : V), f (π (t : Q) w) = δ t * f w)
    (hsep : ∀ w : V, cyclicLieSubmodule π w ≤ LinearMap.ker f → w = 0) :
    f v ≠ 0 ∧ μ = δ := by
  suffices hn : f v ≠ 0 from ⟨hn, LinearMap.ext fun t =>
    (detected_weight hf hn t (hv.2.1 t)).symm⟩
  obtain ⟨B⟩ := hC.nonempty_sortedWeightBasis hY
  let b := B.b.reindex Fin.revPerm
  let a (t : H) (i : Fin B.n) := B.w i.rev t
  have he (t : H) (i : Fin B.n) : ⁅(t : Q), b i⁆ = a t i • b i := by
    simpa [b, a, Module.Basis.reindex_apply] using B.lie_eq i.rev t
  let grade (i : Fin B.n) := (a Y i).re
  have hm : Monotone grade := fun _ _ hij => B.antitone (Fin.rev_le_rev.mpr hij)
  have hline (i : Fin B.n) (hi : 0 ≤ grade i) : π (b i) v ∈ ℂ ∙ v := by
    have hb : b i = B.b i.rev := by simp [b, Module.Basis.reindex_apply]
    rw [hb]
    rcases hi.eq_or_lt with hi|hi
    · let t : H := ⟨_, (B.zero i.rev hi.symm).1⟩
      exact Submodule.mem_span_singleton.mpr ⟨μ t, (hv.2.1 t).symm⟩
    · rw [hv.2.2 _ (le_iSup₂ (f := fun χ : H → ℂ => fun _ : 0 < (χ Y).re =>
        (weightSpace Q χ : Submodule ℂ Q)) (B.w i.rev) hi (B.mem i.rev))]
      exact Submodule.zero_mem _
  intro h0
  apply hv.1
  apply hsep
  rw [cyclicLieSubmodule_eq_span_negativeWords b π v grade hm hline]
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨l, hl⟩, rfl⟩
  change f (basisWordVector b π v l) = 0
  by_contra hne
  have h (t : H) : (δ t).re = (μ t).re + (l.map (a t)).sum.re := by
    rw [detected_weight hf hne t (basisWordVector_eigen b π v t _ (hv.2.1 t) (a t) (he t) l),
      Complex.add_re]
  have hz := sum_re_nonpos (a Z) l fun i hi =>
    href _ (B.weightSpace_ne_bot i.rev) (hl i hi)
  have hy := hcmp (by linarith [h Z])
  have hn : (l.map (a Y)).sum.re < 0 := by
    cases l with
    | nil => exact False.elim (hne (by simpa using h0))
    | cons i l =>
      rw [List.map_cons, List.sum_cons, Complex.add_re]
      exact add_neg_of_neg_of_nonpos (hl i (by simp)) (sum_re_nonpos _ _ fun j hj =>
        (hl j (List.mem_cons_of_mem _ hj)).le)
  linarith [h Y]

/-- If both weights satisfy the comparison with `δ`, the two highest
vectors agree after accounting for their evaluations. -/
theorem IsHighest.proportional {ν : Module.Dual ℂ H} {w : V}
    (hv : IsHighest π Y μ v) (hw : IsHighest π Y ν w)
    (hC : IsSplitCartan H) (hY : IsRealRegular H Y)
    (href : ∀ χ : H → ℂ, weightSpace Q χ ≠ ⊥ → (χ Y).re < 0 → (χ Z).re ≤ 0)
    (hμ : (δ Z).re ≤ (μ Z).re → (μ Y).re ≤ (δ Y).re)
    (hν : (δ Z).re ≤ (ν Z).re → (ν Y).re ≤ (δ Y).re)
    (hf : ∀ (t : H) (x : V), f (π (t : Q) x) = δ t * f x)
    (hsep : ∀ x : V, cyclicLieSubmodule π x ≤ LinearMap.ker f → x = 0) :
    f v ≠ 0 ∧ f v • w = f w • v := by
  obtain ⟨hne,h₁⟩ := hv.detected hC hY href hμ hf hsep
  have h₂ := (hw.detected hC hY href hν hf hsep).2
  subst μ ν
  refine ⟨hne, sub_eq_zero.mp ?_⟩
  by_contra hc
  have hx : IsHighest π Y δ (f v • w - f w • v) := by
    refine ⟨hc, fun t => ?_, fun x hx => ?_⟩
    · rw [map_sub, map_smul, map_smul, hw.2.1, hv.2.1, smul_sub, smul_comm (f v),
        smul_comm (f w)]
    · simp [hw.2.2 x hx, hv.2.2 x hx]
  exact (hx.detected hC hY href hμ hf hsep).1 (by simp [mul_comm])

end Langlands.RealReductive.VoganLieResolution
