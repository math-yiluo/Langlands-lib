import Langlands.Algebra.LocalDivisionTraceComparisonStatement
import Langlands.Algebra.CyclicTraceIsometry
import Langlands.Algebra.CyclicFieldNormCommutator
import Langlands.Algebra.LocalDivisionCyclicBasis

/-! # Trace forms for division algebras over local fields -/

noncomputable section
universe u
namespace Langlands.CentralDivision
namespace CyclicTrace
open CentralSimple
open scoped TensorProduct

variable {K L D : Type u} [Field K] [Field L] [Algebra K L]
  [DivisionRing D] [Algebra K D] {σ : L ≃ₐ[K] L} {d : ℕ} {c : Kˣ}

private theorem not_norm [CharZero K] [FiniteDimensional K L] (A : Model D σ d c)
    {m : ℕ} (hm : 2 * m = d) (hτ : σ ^ m ≠ 1) :
    ¬ ∃ y : L, y * (σ ^ m) y = algebraMap K L (c : K) := by
  rintro ⟨y, hy⟩
  have he : (A.ι y⁻¹ * A.j ^ m) ^ 2 = 1 := by
    rw [sq, mul_assoc, ← mul_assoc (A.j ^ _), A.twist_pow,
      mul_assoc (A.ι ((σ ^ _) _)), ← pow_add, ← mul_assoc,
      show m + m = d by omega, A.param, ← map_mul A.ι, map_inv₀ (σ ^ m),
      ← mul_inv, hy, map_inv₀, A.ι.commutes, inv_mul_cancel₀]
    exact (map_ne_zero_iff _ (algebraMap K D).injective).mpr c.ne_zero
  have ht := A.trace_zero m hτ y⁻¹
  have hne : (d : K) ≠ 0 := Nat.cast_ne_zero.mpr A.pos.ne'
  rcases sq_eq_one_iff.mp he with h | h
  · rw [h, A.one] at ht
    exact hne ht
  · rw [h, map_neg, A.one, neg_eq_zero] at ht
    exact hne ht

variable [FiniteDimensional K L]

private def splitModel (σ : L ≃ₐ[K] L) (hdeg : Module.finrank K L = d)
    (hord : orderOf σ = d) : Model (Module.End K L) σ d 1 where
  ι := Algebra.lmul K L
  j := σ.toLinearEquiv.toLinearMap
  T := LinearMap.trace K L
  degree := hdeg
  period := hord
  twist x := by
    ext y
    exact map_mul σ x y
  param := by
    have hp (n : ℕ) (x : L) : (σ.toLinearEquiv.toLinearMap ^ n) x = (σ ^ n) x := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ' σ]; rfl
    have hd : σ ^ d = 1 := hord ▸ pow_orderOf_eq_one σ
    rw [Units.val_one, map_one]
    ext x
    rw [hp, hd]
    rfl
  cyclic := LinearMap.trace_mul_comm K
  one := by rw [LinearMap.trace_one, hdeg]
  dim := by
    change Module.finrank K (L →ₗ[K] L) = _
    rw [Module.finrank_linearMap K K L L, hdeg]

variable [IsGalois K L] [FiniteDimensional K D] [Algebra.IsCentral K D]

private def divisionModel (ι : L →ₐ[K] D) {j : Dˣ}
    (hconj : ∀ x, (j : D) * ι x = ι (σ x) * (j : D))
    (hdeg : Module.finrank K L = reducedDegree K D)
    (hord : orderOf σ = reducedDegree K D) :
    Model D σ (reducedDegree K D) (cyclicParameter K D ι hconj hdeg hord) where
  ι := ι
  j := j
  T := reducedTraceLinear K D
  degree := hdeg
  period := hord
  twist := hconj
  param := (algebraMap_cyclicParameter K D ι hconj hdeg hord).symm
  cyclic x y := by
    let e := finiteGaloisSplittingChart K D
    apply (algebraMap K (finiteGaloisSplittingField K D)).injective
    rw [algebraMap_reducedTraceLinear K D e, algebraMap_reducedTraceLinear K D e]
    have h (a b : D) : e (1 ⊗ₜ[K] (a*b)) = e (1 ⊗ₜ[K] a) * e (1 ⊗ₜ[K] b) := by
      rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    rw [h, h, Matrix.trace_mul_comm]
  one := by
    let e := finiteGaloisSplittingChart K D
    apply (algebraMap K (finiteGaloisSplittingField K D)).injective
    rw [algebraMap_reducedTraceLinear K D e, ← Algebra.TensorProduct.one_def,
      map_one, Matrix.trace_one, Fintype.card_fin, map_natCast]
  dim := finrank_eq_reducedDegree_mul_self K D

end CyclicTrace

open CyclicTrace in
/-- The split and division trace forms agree up to the norm pair in even degree. -/
theorem localDivisionTraceComparison : LocalDivisionTraceComparisonStatement.{u} := by
  intro K D _ _ _ _ _ _ _ _ _ d T
  obtain ⟨b, -, -, hdeg, hgal, hcyc⟩ :=
    exists_localDivision_fullResidue_reducedDegree_cyclic_subfield K D
  let L := residueGeneratorSubalgebra K D (b : D)
  let := residueGeneratorField K D (b : D)
  let : FiniteDimensional K L :=
    FiniteDimensional.of_injective L.val.toLinearMap Subtype.val_injective
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := L ≃ₐ[K] L)
  have hord : orderOf σ = d := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, IsGalois.card_aut_eq_finrank]
    exact hdeg
  let j := implementingUnit L.val σ
  have hconj (x : L) : (j : D) * L.val x = L.val (σ x) * (j : D) := by
    unfold j
    rw [← implementingUnit_conj L.val σ, Units.inv_mul_cancel_right]
  let A := divisionModel L.val hconj hdeg hord
  let S := splitModel σ hdeg hord
  refine ⟨L, inferInstance, inferInstance, inferInstance, hgal, hdeg, odd_isometry A S, ?_⟩
  rintro ⟨m, hm⟩
  have hd : 0 < d := CentralSimple.reducedDegree_pos K D
  have hm' : 2 * m = d := by omega
  have hτ : σ ^ m ≠ 1 := by
    intro h
    have := orderOf_le_of_pow_eq_one (by omega : 0 < m) h
    omega
  refine ⟨σ ^ m, cyclicParameter K D L.val hconj hdeg hord, hτ, ?_,
    not_norm A hm' hτ, even_isometry A S ⟨m, by omega⟩ hm'⟩
  rw [← pow_mul, mul_comm, hm', ← hord, pow_orderOf_eq_one]

end Langlands.CentralDivision
