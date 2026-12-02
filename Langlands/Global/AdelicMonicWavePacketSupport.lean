import Langlands.Analysis.DistributionSymbolSupport
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # Wave-packet support from a monic central relation -/

noncomputable section

open Polynomial Set TopologicalSpace
open scoped ContDiff Distributions Topology

set_option autoImplicit false

namespace Langlands.Global

private theorem exists_monic_annihilator_of_recurrence {B V : Type*}
    [AddCommGroup B] [Module ℂ B] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (r : ℕ) (D : Fin r → Module.End ℂ V) (M : Module.End ℂ B)
    (L : B →ₗ[ℂ] Module.Dual ℂ V)
    (h : ∀ a v, L ((M ^ r) a) v + ∑ j : Fin r, L ((M ^ j.val) a) (D j v) = 0) :
    ∃ p : Polynomial ℂ, p.Monic ∧ ∀ a, L (aeval M p a) = 0 := by
  let W := Fin (r + 1) → Module.Dual ℂ V
  let J : B →ₗ[ℂ] W := LinearMap.pi (fun i : Fin (r + 1) => L.comp (M ^ i.val))
  let row : Fin (r + 1) → W →ₗ[ℂ] Module.Dual ℂ V := Fin.lastCases
    (-∑ j : Fin r, (D j).dualMap.comp (LinearMap.proj j.succ))
    (fun j => LinearMap.proj j.succ)
  let C : Module.End ℂ W := LinearMap.pi row
  have hJ (a : B) (i : Fin (r + 1)) : J a i = L ((M ^ i.val) a) := rfl
  have hCapply (w : W) (i : Fin (r + 1)) : C w i = row i w := rfl
  have hC : C.comp J = J.comp M := by
    apply LinearMap.ext
    intro a
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · apply LinearMap.ext
      intro v
      simp only [LinearMap.comp_apply, hCapply, row, Fin.lastCases_last,
        LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.dualMap_apply, hJ, Fin.val_last]
      exact (eq_neg_of_add_eq_zero_left (h (M a) v)).symm
    · simp only [LinearMap.comp_apply, hCapply, row, Fin.lastCases_castSucc, hJ, Fin.val_castSucc]
      change J a j.succ = L ((M ^ j.val) (M a))
      rw [hJ, Fin.val_succ, pow_succ, Module.End.mul_apply]
  refine ⟨C.charpoly, C.charpoly_monic, fun a => ?_⟩
  have hz := LinearMap.congr_fun
    (Langlands.LinearAlgebra.aeval_intertwines J hC C.charpoly) a
  rw [C.aeval_self_charpoly, LinearMap.comp_apply, LinearMap.zero_apply, LinearMap.comp_apply] at hz
  have hcoord := (congrFun hz (0 : Fin (r + 1))).symm
  change J (aeval M C.charpoly a) 0 = (0 : Module.Dual ℂ V) at hcoord
  simpa only [hJ, Fin.val_zero, pow_zero, Module.End.one_apply] using hcoord

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem exists_test_division (b : X → ℂ) (hb : ContDiff ℝ ∞ b) (a : 𝓓(⊤, ℂ))
    (hnz : ∀ x ∈ tsupport a, b x ≠ 0) :
    ∃ c : 𝓓(⊤, ℂ), ∀ x, b x * c x = a x := by
  let c (x : X) := a x / b x
  have hsub : tsupport c ⊆ tsupport a := by
    simp only [c, div_eq_mul_inv]
    exact tsupport_mul_subset_left
  have hc : ContDiff ℝ ∞ c := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ tsupport a
    · simpa only [c, div_eq_mul_inv] using
        a.contDiff.contDiffAt.mul (hb.contDiffAt.fun_inv (hnz x hx))
    · have hzero : c =ᶠ[𝓝 x] fun _ => (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport a).isOpen_compl.mem_nhds
          (show x ∈ (tsupport a)ᶜ from hx)] with y hy
        simp only [c, image_eq_zero_of_notMem_tsupport hy, zero_div]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  refine ⟨⟨c, hc, a.hasCompactSupport.of_isClosed_subset isClosed_closure hsub,
    subset_univ _⟩, fun x => ?_⟩
  change b x * (a x / b x) = a x
  by_cases hx : x ∈ tsupport a
  · rw [mul_comm, div_mul_cancel₀ _ (hnz x hx)]
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_div, mul_zero]

/-- A monic recurrence for a pairing with a finite-dimensional test space implies vanishing
on spectral tests supported off finitely many values of a nonconstant affine multiplier.
This yields the open dense region used in Delorme's Lemma 7.5. -/
def MonicWavePacketSupportStatement : Prop :=
  ∀ {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (c : ℂ) (ell : X →L[ℝ] ℂ), (∃ d : X, ell d ≠ 0) →
  let κ (x : X) := c + ell x
  let hκ : ContDiff ℝ ∞ κ := contDiff_const.add ell.contDiff
  ∀ (r : ℕ) (D : Fin r → Module.End ℂ V) (L : 𝓓((⊤ : Opens X), ℂ) →ₗ[ℂ] Module.Dual ℂ V),
    (∀ a v, L (Langlands.Analysis.multiplyTest (κ ^ r) (hκ.pow r) a) v +
      ∑ j : Fin r, L (Langlands.Analysis.multiplyTest (κ ^ j.val) (hκ.pow j.val) a) (D j v) = 0) →
    ∃ S : Set ℂ, S.Finite ∧ IsOpen (κ ⁻¹' Sᶜ) ∧ Dense (κ ⁻¹' Sᶜ) ∧
      ∀ a : 𝓓((⊤ : Opens X), ℂ), tsupport a ⊆ κ ⁻¹' Sᶜ → L a = 0

/-- The companion endomorphism gives a scalar annihilator by Cayley–Hamilton.
Division by that polynomial in the spectral multiplier gives local vanishing. -/
theorem monicWavePacketSupport : MonicWavePacketSupportStatement (X := X) := by
  intro V _ _ _ c ell hnon κ hκ r D L h
  let B := 𝓓((⊤ : Opens X), ℂ)
  let M : Module.End ℂ B :=
    { toFun := Langlands.Analysis.multiplyTest κ hκ
      map_add' := fun a b => TestFunction.ext (fun x => by
        change κ x * (a x + b x) = κ x * a x + κ x * b x
        rw [mul_add])
      map_smul' := fun z a => TestFunction.ext (fun x => by
        change κ x * (z * a x) = z * (κ x * a x)
        rw [mul_left_comm]) }
  have hPow (j : ℕ) (a : B) (x : X) : ((M ^ j) a) x = κ x ^ j * a x := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply]
      change κ x * ((M ^ j) a) x = κ x ^ (j + 1) * a x
      rw [ih, pow_succ', mul_assoc]
  have hMul (j : ℕ) (a : B) :
      (M ^ j) a = Langlands.Analysis.multiplyTest (κ ^ j) (hκ.pow j) a :=
    TestFunction.ext (hPow j a)
  obtain ⟨p, hp, hzero⟩ := exists_monic_annihilator_of_recurrence r D M L (by simpa only [hMul] using h)
  let S := {z : ℂ | p.IsRoot z}
  have hS : S.Finite := Polynomial.finite_setOfPred_isRoot hp.ne_zero
  let b (x : X) := p.eval (κ x)
  have hb : ContDiff ℝ ∞ b := by
    simp only [b, Polynomial.eval_eq_sum_range]
    exact ContDiff.sum (fun j _ => contDiff_const.mul (hκ.pow j))
  refine ⟨S, hS, (isClosed_singleton.preimage hb.continuous).isOpen_compl, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hnon
    intro x
    let line (t : ℝ) := x + t • d
    have hl : Continuous line := continuous_const.add (continuous_id.smul continuous_const)
    have hinj : Function.Injective (κ ∘ line) := by
      intro s t hst
      change c + ell (x + s • d) = c + ell (x + t • d) at hst
      simp only [map_add, map_smul] at hst
      have heq : s • ell d = t • ell d := add_left_cancel (add_left_cancel hst)
      have hz : (s - t) • ell d = 0 := by rw [sub_smul, heq, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hd)
    have hDense : Dense (((κ ∘ line) ⁻¹' S)ᶜ) :=
      (hS.preimage hinj.injOn).countable.dense_compl ℝ
    have hsub : line '' (((κ ∘ line) ⁻¹' S)ᶜ) ⊆ κ ⁻¹' Sᶜ := by
      rintro _ ⟨t, ht, rfl⟩
      exact ht
    simpa only [line, zero_smul, add_zero] using
      closure_mono hsub (mem_closure_image hl.continuousAt (hDense (0 : ℝ)))
  · intro a ha
    obtain ⟨a', ha'⟩ := exists_test_division b hb a (fun x hx => ha hx)
    have he : aeval M p a' = a := by
      apply TestFunction.ext
      intro x
      rw [← ha' x, show b x = p.eval (κ x) from rfl, Polynomial.aeval_eq_sum_range,
        Polynomial.eval_eq_sum_range, Finset.sum_mul]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      let ev : B →+ ℂ :=
        { toFun := fun f => f x
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      change ev (∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j • (M ^ j) a') = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change p.coeff j * ((M ^ j) a') x = p.coeff j * κ x ^ j * a' x
      rw [hPow, mul_assoc]
    rw [← he, hzero]

end Langlands.Global
