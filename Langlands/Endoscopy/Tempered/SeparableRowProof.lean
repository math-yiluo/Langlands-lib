import Langlands.Endoscopy.Tempered.SeparableRowStatement
import Langlands.Endoscopy.Tempered.SelfDualFrameProof
import Langlands.Endoscopy.Tempered.NormalizeFrameProof

/-! # Separable commutators and simultaneous normalization of the orbital measures -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory Weighted HarmonicAnalysis HarmonicAnalysis.UnitConjugation MulAction Filter
open scoped NNReal

namespace SeparableRow
section
open Polynomial
variable {F R : Type*} [Field F] [Ring R] [Algebra F R]

private theorem commutator (x y : R) (h : x * (x*y-y*x) = (x*y-y*x) * x)
    (p : Polynomial F) :
    aeval x p * y - y * aeval x p = aeval x (derivative p) * (x*y-y*x) := by
  induction p using Polynomial.induction_on with
  | C a => rw [derivative_C, map_zero, zero_mul, aeval_C, Algebra.commutes, sub_self]
  | add p q hp hq =>
    rw [map_add, map_add, map_add, add_mul, mul_add, add_mul, ← hp, ← hq]
    abel
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, derivative_mul, derivative_X, mul_one, map_add,
      map_mul (aeval x) _ X, map_mul (aeval x) _ X, aeval_X, add_mul,
      mul_assoc _ x (x*y-y*x), h, ← mul_assoc _ (x*y-y*x) x, ← ih]
    noncomm_ring

/-- The square of the commutator has the same kernel when the element admits
an annihilating polynomial coprime to its derivative. -/
theorem determinant {Y : Type*} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    (ι : Y →ₗ[F] R) (x : R) (d : Y →ₗ[F] Y) (hi : Function.Injective ι)
    (hd : ∀ z, ι (d z) = x * ι z - ι z * x)
    (p : Polynomial F) (hp : p.Separable) (hx : aeval x p = 0) :
    detModuloKernel d ≠ 0 := by
  obtain ⟨u, v, h⟩ := hp
  have hinv := congrArg (aeval x) h
  rw [map_add, map_mul, map_mul, hx, mul_zero, zero_add, map_one] at hinv
  unfold detModuloKernel
  apply IsUnit.ne_zero
  apply LinearMap.isUnit_det
  refine (LinearMap.isUnit_iff_ker_eq_bot _).mpr (LinearMap.ker_eq_bot'.mpr ?_)
  intro z hz
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective d.ker z
  rw [Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker] at hz
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  have hc : x * ι (d y) = ι (d y) * x := sub_eq_zero.mp (by rw [← hd, hz, map_zero])
  rw [hd] at hc
  have hzero := commutator x (ι y) hc p
  rw [hx, zero_mul, mul_zero, sub_self, ← hd] at hzero
  apply hi
  rw [map_zero, ← one_mul (ι (d y)), ← hinv, mul_assoc, ← hzero, mul_zero]
end

section
variable {F : Type*} [Field F] {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    [MulAction G Y]

/-- Multiplying the quotient measure scales every dilated slice volume. -/
theorem scale (T U : OrbitTerm μ Y) (a : ℝ≥0) (hx : U.x = T.x)
    (hq : letI := T.space
          U.quotientMeasure = ⟨stabilizer G T.x, T.space, a • T.ν⟩)
    (s : Fˣ) (n : ℕ) (V : Set Y) : U.slice s n V = (a : ℂ) * T.slice s n V := by
  obtain ⟨x, w, m, b, ν, hc, hi⟩ := T
  obtain ⟨x', w', m', b', ν', hc', hi'⟩ := U
  change x' = x at hx
  subst x'
  have h := Sigma.mk.inj (eq_of_heq (Sigma.mk.inj hq).2)
  have hm : m' = m := h.1
  subst m'
  have hn : ν' = a • ν := eq_of_heq h.2
  subst ν'
  unfold OrbitTerm.slice
  dsimp only
  rw [measureReal_nnreal_smul_apply, Complex.ofReal_mul]

/-- Transport regular slices by reciprocal changes of weights and slice volumes. -/
theorem transfer [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} {I O : Type*} (A B : Fin n → OrbitTerm μ Y)
    (a : Fin n → ℂ) (D : CharacterGerm I Y O) (s : Fˣ) (Δ : O → ℂ)
    (hx : ∀ j, (B j).x = (A j).x) (hw : ∀ j, (B j).weight = (A j).weight * a j)
    (hs : ∀ j l V, (A j).slice s l V = a j * (B j).slice s l V)
    (h : (OrbitRow.mk n A).RegularSlices D s Δ) :
    (OrbitRow.mk n B).RegularSlices D s Δ := by
  intro r
  obtain ⟨V, ho, hk, j, t, m, hm, ht, hn, he, hf⟩ := h r
  refine ⟨V, ho, hk, j, t * a j, m, hm, ht, hn, ?_, ?_⟩
  · exact (hw j).trans ((congrArg (· * a j) he).trans (mul_assoc _ _ _))
  · filter_upwards [hf] with l hl
    refine ⟨?_, fun p hp g => ?_⟩
    · rw [← hl.1]
      rw [hs]
      ring
    · rw [hx]
      exact hl.2 p hp g
end
end SeparableRow

set_option maxHeartbeats 1200000 in
theorem separableRow : SeparableRowStatement := by
  intro F _ _ _ _ _ _ G _ _ _ _ _ μ Y _ _ _ _ _ _ _ R _ _ _ _ A ι ρ e ψ β d X
    hi he he0 hex ha hd hs hn hsk hp
  have hdet (j) : detModuloKernel (d (X j)) ≠ 0 := by
    obtain ⟨p, hsep, hx⟩ := hp j
    exact SeparableRow.determinant ι.toLinearMap (ι (X j)) _ hi.injective (hd j) p hsep hx
  have hmass (j) : ∃ a : ℝ≥0, a ≠ 0 ∧ (A.term j).SelfDualMass ψ β e (d (X j)) (a : ℂ) := by
    obtain ⟨a, hpos, hm⟩ := (selfDualFrame.{_,_,0,0,_} (A.term j) ι ρ e ψ β (d (X j)) hi he he0 hex
      (ha j) (hd j) hs hn (hsk j) (hdet j)).1
    exact ⟨⟨a, hpos.le⟩, ne_of_gt (show (0 : ℝ) < a from hpos) ∘ congrArg Subtype.val, hm⟩
  choose a ha0 hm using hmass
  have hnorm (j) := normalizeFrame (A.term j) e (LinearMap.ker (d (X j))).subtype
    (pairingSelfDualMeasure ψ (β.comp (LinearMap.ker (d (X j))).subtype
      (LinearMap.ker (d (X j))).subtype)) (a j) (ha0 j) (hm j)
  choose U hx hq hu hw hint hval using hnorm
  refine ⟨hdet, a, U, fun j => ⟨ha0 j, hm j, hx j, hu j, hq j, hw j, hint j⟩, ?_, ?_⟩
  · exact Finset.sum_congr rfl (fun j _ => hval j)
  · intro I O D s Δ
    have hscale := fun j => SeparableRow.scale (A.term j) (U j) (a j) (hx j) (hq j) s
    have hne (j) : (a j : ℂ) ≠ 0 := by exact_mod_cast ha0 j
    constructor
    · exact SeparableRow.transfer U A.term (fun j => (a j : ℂ)) D s Δ (fun j => (hx j).symm)
        (fun j => by rw [hw, div_mul_cancel₀ _ (hne j)]) hscale
    · refine SeparableRow.transfer A.term U (fun j => (a j : ℂ)⁻¹) D s Δ hx
        (fun j => by rw [hw, div_eq_mul_inv]) ?_
      intro j l V
      rw [hscale, inv_mul_cancel_left₀ (hne j)]

end Langlands.Endoscopy.Tempered
