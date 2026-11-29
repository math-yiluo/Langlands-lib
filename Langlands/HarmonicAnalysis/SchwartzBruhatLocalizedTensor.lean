import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor
import Langlands.HarmonicAnalysis.Distribution.TensorProductProof

/-! # Pure tensor tests with support in a prescribed set -/

noncomputable section

universe u v w

namespace Langlands.HarmonicAnalysis.SchwartzBruhat

open Langlands.Hecke.TestFunction
open Distribution.TensorProductProof (exists_rectangle_expansion characteristic_prod)

private theorem exists_tensor_ne_zero_within_support
    {X : Type v} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X]
    (D : SchwartzBruhat (X × Y) →ₗ[ℂ] ℂ) (f : SchwartzBruhat (X × Y)) (h : D f ≠ 0) :
    ∃ (a : SchwartzBruhat X) (b : SchwartzBruhat Y),
      Function.support (a.tensor b) ⊆ Function.support f ∧ D (a.tensor b) ≠ 0 := by
  classical
  obtain ⟨m, U, V, c, hU, hV, hdisj, hc, hval, hcover⟩ := exists_rectangle_expansion f
  let a (j : Fin m) := characteristic (hU j).1 (hU j).2
  let b (j : Fin m) := characteristic (hV j).1 (hV j).2
  have hcoef (j : Fin m) (x : X × Y) :
      (a j).tensor (b j) x = (U j ×ˢ V j).indicator 1 x := by
    rw [← characteristic_prod (hU j).1 (hU j).2 (hV j).1 (hV j).2]
    rfl
  have hsum : f = ∑ j, c j • (a j).tensor (b j) := by
    ext x
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      hcoef]
    by_cases hx : f x = 0
    · rw [hx]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [Set.indicator_of_notMem (fun hj => hc j ((hval j x hj).symm.trans hx)), mul_zero]
    · obtain ⟨j, hj⟩ := hcover x hx
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), Set.indicator_of_mem hj,
        Pi.one_apply, mul_one, hval j x hj]
      intro k _ hkj
      rw [Set.indicator_of_notMem (fun hk => Set.disjoint_left.mp (hdisj hkj) hk hj), mul_zero]
  have hdetect : ∃ j, D ((a j).tensor (b j)) ≠ 0 := by
    by_contra! hz
    apply h
    rw [hsum, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hz j, smul_zero]
  obtain ⟨j, hne⟩ := hdetect
  refine ⟨a j, b j, ?_, hne⟩
  intro x hx
  have hj : x ∈ U j ×ˢ V j := by
    by_contra hnot
    exact hx (by rw [hcoef, Set.indicator_of_notMem hnot])
  exact fun hz => hc j ((hval j x hj).symm.trans hz)

private def optionCoordinates {I : Type u} (Y : Option I → Type v)
    [∀ i, TopologicalSpace (Y i)] : (∀ i, Y i) ≃ₜ Y none × (∀ i : I, Y (some i)) where
  toEquiv := Equiv.piOptionEquivProd
  continuous_toFun := (continuous_apply none).prodMk (continuous_pi fun i => continuous_apply (some i))
  continuous_invFun := continuous_pi fun i => by
    cases i with
    | none => exact continuous_fst
    | some i => exact (continuous_apply i).comp continuous_snd

/-- If a linear functional detects a test on a finite product, it detects a pure tensor
supported inside that test's support. -/
def SchwartzBruhatLocalizedTensorStatement : Prop :=
  ∀ {I : Type u} [Fintype I] {X : I → Type v} [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
    (D : SchwartzBruhat (∀ i, X i) →ₗ[ℂ] ℂ) (f : SchwartzBruhat (∀ i, X i)),
    D f ≠ 0 → ∃ a : ∀ i, SchwartzBruhat (X i),
      Function.support (piTensor a) ⊆ Function.support f ∧ D (piTensor a) ≠ 0

theorem schwartzBruhatLocalizedTensor : SchwartzBruhatLocalizedTensorStatement.{u, v} := by
  classical
  intro I _ X _ _
  refine Fintype.induction_empty_option (P := fun I _ =>
    ∀ (X : I → Type v) [∀ i, TopologicalSpace (X i)] [∀ i, T2Space (X i)]
      (D : SchwartzBruhat (∀ i, X i) →ₗ[ℂ] ℂ) (f : SchwartzBruhat (∀ i, X i)),
      D f ≠ 0 → ∃ a : ∀ i, SchwartzBruhat (X i),
        Function.support (piTensor a) ⊆ Function.support f ∧ D (piTensor a) ≠ 0) ?_ ?_ ?_ I X
  · intro α β _ e ih Y _ _ D f hf
    let : Fintype α := Fintype.ofEquiv β e.symm
    let c := Homeomorph.piCongrLeft (Y := Y) e
    let p := pullback c.symm
    let g := pullback c f
    have hp : p g = f := by
      ext x
      exact congrArg f (c.apply_symm_apply x)
    obtain ⟨a, hsub, hne⟩ := ih (fun i => Y (e i)) (D.comp p.toLinearMap) g (by
      change D (p g) ≠ 0
      rwa [hp])
    let b := Equiv.piCongrLeft (fun i => SchwartzBruhat (Y i)) e a
    have hb : p (piTensor a) = piTensor b := by
      ext x
      simp only [p, pullback_apply, piTensor_apply, c, Homeomorph.piCongrLeft_symm_apply]
      exact Fintype.prod_equiv e (fun i => a i (x (e i))) (fun i => b i (x i))
        (fun i => by
          dsimp only [b]
          rw [Equiv.piCongrLeft_apply_apply])
    refine ⟨b, ?_, ?_⟩
    · intro x hx
      change piTensor b x ≠ 0 at hx
      rw [← hb] at hx
      have hx' : piTensor a (c.symm x) ≠ 0 := hx
      have hg : pullback c f (c.symm x) ≠ 0 := hsub hx'
      change f x ≠ 0
      simpa only [pullback_apply, c.apply_symm_apply] using hg
    · change D (p (piTensor a)) ≠ 0 at hne
      rwa [hb] at hne
  · intro Y _ _ D f hf
    let x : ∀ i, Y i := fun i => isEmptyElim i
    let a : ∀ i, SchwartzBruhat (Y i) := fun i => isEmptyElim i
    have hrep : f = f x • piTensor a := by
      ext y
      obtain rfl := Subsingleton.elim y x
      simp [piTensor_apply]
    have hfx : f x ≠ 0 := by
      intro hz
      apply hf
      rw [hrep, hz, zero_smul, map_zero]
    refine ⟨a, ?_, ?_⟩
    · intro y _
      obtain rfl := Subsingleton.elim y x
      exact hfx
    · intro hz
      apply hf
      rw [hrep, map_smul, hz, smul_zero]
  · intro α _ ih Y _ _ D f hf
    let c := optionCoordinates Y
    let p := pullback c
    let g := pullback c.symm f
    have hp : p g = f := by
      ext x
      exact congrArg f (c.symm_apply_apply x)
    obtain ⟨a, b, hsub, hab⟩ := exists_tensor_ne_zero_within_support (D.comp p.toLinearMap) g (by
      change D (p g) ≠ 0
      rwa [hp])
    let L : SchwartzBruhat (∀ i : α, Y (some i)) →ₗ[ℂ] SchwartzBruhat (Y none × (∀ i : α, Y (some i))) :=
      { toFun := a.tensor
        map_add' := by
          intro b₁ b₂
          ext x
          exact mul_add _ _ _
        map_smul' := by
          intro z b₁
          ext x
          exact mul_left_comm _ _ _ }
    obtain ⟨b', hsub', hne⟩ := ih (fun i => Y (some i)) ((D.comp p.toLinearMap).comp L) b hab
    let A (i : Option α) : SchwartzBruhat (Y i) := Option.rec a b' i
    have hA : piTensor A = p (a.tensor (piTensor b')) := by
      ext x
      change (∏ i, A i (x i)) = a (x none) * ∏ i, b' i (x (some i))
      rw [Fintype.prod_option]
    refine ⟨A, ?_, ?_⟩
    · intro x hx
      have hz : a (c x).1 * piTensor b' (c x).2 ≠ 0 := by
        change piTensor A x ≠ 0 at hx
        rw [hA] at hx
        exact hx
      have h₁ : a (c x).1 ≠ 0 := fun h => hz (by rw [h, zero_mul])
      have h₂ : piTensor b' (c x).2 ≠ 0 := fun h => hz (by rw [h, mul_zero])
      have hprod : (a.tensor b) (c x) ≠ 0 := mul_ne_zero h₁ (hsub' h₂)
      have hg : pullback c.symm f (c x) ≠ 0 := hsub hprod
      change f x ≠ 0
      simpa only [pullback_apply, c.symm_apply_apply] using hg
    · rw [hA]
      exact hne

end Langlands.HarmonicAnalysis.SchwartzBruhat
