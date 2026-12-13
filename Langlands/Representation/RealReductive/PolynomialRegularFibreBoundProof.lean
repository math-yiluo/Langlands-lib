import Langlands.Representation.RealReductive.PolynomialRegularFibreBoundStatement
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finite

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

private theorem scalarDifference {p : E → ℝ} (hp : p ∈ polynomialFunctions E) :
    ∃ (A : E → E → E →L[ℝ] ℝ) (W : Submodule ℝ (E → ℝ)), W.FG ∧
      (∀ x y, A x y (y - x) = p y - p x) ∧ (∀ x, HasFDerivAt p (A x x) x) ∧
      ∀ x v, (fun y => A x y v) ∈ W := by
  induction hp using Algebra.adjoin_induction with
  | mem p hp =>
    obtain ⟨l, rfl⟩ := hp
    refine ⟨fun _ _ => l.toContinuousLinearMap, 1, ?_, fun x y => map_sub l y x,
      fun x => l.toContinuousLinearMap.hasFDerivAt, fun x v => ?_⟩
    · rw [Submodule.one_eq_span]
      exact Submodule.fg_span_singleton _
    · rw [Submodule.one_eq_span]
      exact Submodule.mem_span_singleton.mpr ⟨l v, by ext; simp⟩
  | algebraMap c =>
    exact ⟨fun _ _ => 0, ⊥, Submodule.fg_bot, fun x y => (sub_self c).symm,
      fun x => hasFDerivAt_const c x, fun x v => Submodule.zero_mem _⟩
  | add p q _ _ hp hq =>
    obtain ⟨A, U, hu, ha, da, ma⟩ := hp
    obtain ⟨B, V, hv, hb, db, mb⟩ := hq
    refine ⟨fun x y => A x y + B x y, U ⊔ V, hu.sup hv, ?_,
      fun x => (da x).add (db x), fun x v => Submodule.add_mem_sup (ma x v) (mb x v)⟩
    intro x y
    simp only [add_apply, Pi.add_apply, ha, hb]
    ring
  | mul p q _ _ hp hq =>
    obtain ⟨A, U, hu, ha, da, ma⟩ := hp
    obtain ⟨B, V, hv, hb, db, mb⟩ := hq
    refine ⟨fun x y => p x • B x y + q y • A x y, V ⊔ Submodule.span ℝ {q} * U,
      hv.sup ((Submodule.fg_span_singleton q).mul hu), ?_, fun x => (da x).mul (db x), ?_⟩
    · intro x y
      simp only [add_apply, smul_apply, smul_eq_mul,
        Pi.mul_apply, ha, hb]
      ring
    · intro x v
      exact Submodule.add_mem_sup (V.smul_mem (p x) (mb x v))
        (Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton q)) (ma x v))

private theorem vectorDifference {f : E → F}
    (hf : ∀ l : Module.Dual ℝ F, (fun x => l (f x)) ∈ polynomialFunctions E) :
    ∃ (A : E → E → E →L[ℝ] F) (W : Submodule ℝ (E → ℝ)), W.FG ∧
      (∀ x y, A x y (y - x) = f y - f x) ∧ (∀ x, A x x = fderiv ℝ f x) ∧
      ∀ (x v : E) (l : Module.Dual ℝ F), (fun y => l (A x y v)) ∈ W := by
  classical
  let b := Module.finBasis ℝ F
  choose a W hw ha da ma using fun i => scalarDifference (hf (b.coord i))
  let A := fun x y => b.equivFunL.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => a i x y)
  refine ⟨A, ⨆ i, W i, Submodule.fg_iSup W hw, ?_, ?_, ?_⟩
  · intro x y
    apply b.equivFunL.injective
    rw [map_sub b.equivFunL]
    change b.equivFunL (b.equivFunL.symm _) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact funext fun i => ha i x y
  · intro x
    have h : HasFDerivAt (fun y => b.equivFunL (f y))
        (ContinuousLinearMap.pi fun i => a i x x) x :=
      hasFDerivAt_pi.mpr (fun i => da i x)
    have h' : HasFDerivAt f (A x x) x := by
      simpa only [Function.comp_def, ContinuousLinearEquiv.symm_apply_apply] using
        b.equivFunL.symm.hasFDerivAt.comp x h
    exact h'.fderiv.symm
  · intro x v l
    have he : (fun y => l (A x y v)) = ∑ i, l (b i) • (fun y => a i x y v) := by
      funext y
      change l (b.equivFun.symm (fun i => a i x y v)) = _
      rw [b.equivFun_symm_apply, map_sum, Finset.sum_apply]
      simp only [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [he]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.mem_iSup_of_mem i (ma i x v))

private theorem prodMemPower {E : Type u} {ι : Type*} (s : Finset ι) {W : Submodule ℝ (E → ℝ)}
    (g : ι → E → ℝ) (hg : ∀ i, g i ∈ W) : (∏ i ∈ s, g i) ∈ W ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.card_empty, pow_zero, Submodule.one_eq_span]
    exact Submodule.subset_span (Set.mem_singleton _)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact Submodule.mul_mem_mul (hg i) ih

private theorem detMemPower (D : E → E →ₗ[ℝ] E) {W : Submodule ℝ (E → ℝ)}
    (hD : ∀ (v : E) (l : Module.Dual ℝ E), (fun y => l (D y v)) ∈ W) :
    (fun y => LinearMap.det (D y)) ∈ W ^ Module.finrank ℝ E := by
  classical
  let b := Module.finBasis ℝ E
  let m := fun y => LinearMap.toMatrix b b (D y)
  have he : (fun y => LinearMap.det (D y)) =
      ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ E)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) • ∏ i, (fun y => m y (σ i) i) := by
    funext y
    rw [← LinearMap.det_toMatrix b, Matrix.det_apply']
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.prod_apply, m]
  rw [he]
  apply Submodule.sum_mem
  intro σ _
  apply Submodule.smul_mem
  have h := prodMemPower Finset.univ (fun i y => m y (σ i) i)
    (W := W) (fun i => by
      simp only [m, LinearMap.toMatrix_apply]
      exact hD (b i) (b.coord (σ i)))
  simpa only [Finset.card_univ, Fintype.card_fin] using h

private theorem fibreCardBound {E : Type u} {W : Submodule ℝ (E → ℝ)} (hw : W.FG) (S : Set E)
    (g : S → W) (hg : ∀ x : S, (g x : E → ℝ) x = 1)
    (hz : ∀ x y : S, y ≠ x → (g x : E → ℝ) y = 0) :
    S.Finite ∧ S.ncard ≤ Module.finrank ℝ W := by
  classical
  have : Module.Finite ℝ W := Module.Finite.iff_fg.mpr hw
  have hli : LinearIndependent ℝ g := by
    rw [linearIndependent_iff']
    intro s c h x hx
    have he := congrArg (fun t : W => (t : E → ℝ) x) h
    change (↑(∑ y ∈ s, c y • g y) : E → ℝ) x = 0 at he
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_eq_single_of_mem x hx] at he
    · change c x * (g x : E → ℝ) x = 0 at he
      rwa [hg, mul_one] at he
    · intro y _ hne
      change c y * (g y : E → ℝ) x = 0
      rw [hz y x (Ne.symm hne), mul_zero]
  have : Finite S := hli.finite
  let := Fintype.ofFinite S
  refine ⟨Set.toFinite S, ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hli.fintype_card_le_finrank

/-- Interpolation by determinants of divided differences bounds regular fibre size. -/
theorem polynomialRegularFibreBound
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Type v) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] :
    PolynomialRegularFibreBoundStatement E F := by
  classical
  intro f hf
  obtain ⟨A, W, hw, ha, da, ma⟩ := vectorDifference hf
  refine ⟨Module.finrank ℝ ↥(W ^ Module.finrank ℝ E), fun L z => ?_⟩
  let S := {x | L (f x) = z ∧ Function.Injective (L ∘ fderiv ℝ f x)}
  choose B hB using fun x : S => LinearMap.exists_leftInverse_of_injective
    (L.comp (fderiv ℝ f x).toLinearMap) (LinearMap.ker_eq_bot.mpr x.property.2)
  let D := fun (x : S) (y : E) => (B x).comp (L.comp (A x y).toLinearMap)
  have hm (x : S) : (fun y => LinearMap.det (D x y)) ∈ W ^ Module.finrank ℝ E :=
    detMemPower (D x) (fun v l => ma x v (l.comp ((B x).comp L)))
  apply fibreCardBound (hw.pow _) S (fun x => ⟨_, hm x⟩)
  · intro x
    change LinearMap.det (D x x) = 1
    unfold D
    rw [da, hB, LinearMap.det_id]
  · intro x y hne
    change LinearMap.det (D x y) = 0
    rw [LinearMap.det_eq_zero_iff_ker_ne_bot, Ne, LinearMap.ker_eq_bot]
    intro hi
    apply hne
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply hi
    rw [map_zero]
    change B x (L (A x y (y.val - x.val))) = 0
    rw [ha, map_sub, y.property.1, x.property.1, sub_self, map_zero]

end Langlands.RealReductive
