import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.LinearAlgebra.Trace

/-! # Nonvanishing of the Killing form on an embedded special linear algebra -/

noncomputable section
open Module Matrix
namespace Langlands.GroupScheme.KottwitzHilbert

variable {K E V A : Type*} [Field K] [CharZero K] [Field E] [Algebra K E]
  [AddCommGroup V] [Module E V] [FiniteDimensional E V] [Module K V] [IsScalarTower K E V]
  [LieRing A] [LieAlgebra K A] [FiniteDimensional K A]

omit [Module K V] [IsScalarTower K E V] in
private theorem opposite_pair (hd : 1 < finrank E V) :
    ∃ x y : LinearMap.ker (LinearMap.trace E V), x ≠ 0 ∧
      (x.val * y.val - y.val * x.val) * x.val - x.val * (x.val * y.val - y.val * x.val) =
        x.val + x.val := by
  have : Nontrivial (Fin (finrank E V)) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rwa [Fintype.card_fin])
  obtain ⟨p, q, hpq⟩ := exists_pair_ne (Fin (finrank E V))
  let b := finBasis E V
  let e := LinearMap.toMatrixAlgEquiv b
  have ht (X : End E V) : LinearMap.trace E V X = (e X).trace :=
    LinearMap.trace_eq_matrix_trace E b X
  refine ⟨⟨e.symm (single p q 1), ?_⟩, ⟨e.symm (single q p 1), ?_⟩, ?_, ?_⟩
  · rw [LinearMap.mem_ker, ht, e.apply_symm_apply, trace_single_eq_of_ne _ _ _ hpq]
  · rw [LinearMap.mem_ker, ht, e.apply_symm_apply, trace_single_eq_of_ne _ _ _ hpq.symm]
  · intro h
    have hz := congrArg (fun z : LinearMap.ker (LinearMap.trace E V) => e z.val p q) h
    change e (e.symm (single p q 1)) p q = e 0 p q at hz
    rw [e.apply_symm_apply, single_apply_same, map_zero, Matrix.zero_apply] at hz
    exact one_ne_zero hz
  · apply e.injective
    simp only [map_sub, map_mul, map_add, e.apply_symm_apply, single_mul_single_same,
      one_mul, sub_mul, mul_sub]
    rw [single_mul_single_of_ne (h := hpq.symm), single_mul_single_of_ne (h := hpq.symm),
      sub_zero, zero_sub, sub_neg_eq_add]

private theorem trace_nonzero (H : LieSubalgebra K A) (x y : H) (hx : x.val ≠ 0)
    (h : ⁅⁅x.val, y.val⁆, x.val⁆ = x.val + x.val) : LieModule.traceForm K H A ≠ 0 := by
  intro hz
  have hn := LieModule.isNilpotent_derivedSeries_of_traceForm_eq_zero hz
  have hxy : ⁅x, y⁆ ∈ LieAlgebra.derivedSeries K H 1 := by
    change ⁅x, y⁆ ∈ (LieAlgebra.derivedSeries K H 1 : Submodule K H)
    rw [LieAlgebra.coe_derivedSeries_one_eq]
    exact Submodule.subset_span ⟨x, y, rfl⟩
  let u : LieAlgebra.derivedSeries K H 1 := ⟨⁅x, y⁆, hxy⟩
  let T : End K A := LieModule.toEnd K (LieAlgebra.derivedSeries K H 1) A u
  have hT : IsNilpotent T := (LieModule.isNilpotent_iff_forall' (R := K)).mp hn u
  have he : T x.val = (2 : K) • x.val := h.trans (two_smul K x.val).symm
  have hp (n : ℕ) : (T ^ n) x.val = (2 : K) ^ n • x.val := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, Module.End.mul_apply, he, map_smul, ih, smul_smul, pow_succ']
  obtain ⟨n, hn⟩ := hT
  have hp' := hp n
  rw [hn, LinearMap.zero_apply] at hp'
  exact (smul_ne_zero (pow_ne_zero n (two_ne_zero : (2 : K) ≠ 0)) hx) hp'.symm

/-- Any commutator-preserving embedding of the trace-zero endomorphisms
in dimension at least two has nonzero pullback of the Killing form. -/
theorem specialLinear_killing_ne_zero (hd : 1 < finrank E V)
    (i : (LinearMap.ker (LinearMap.trace E V)) →ₗ[K] A) (hi : Function.Injective i)
    (hb : ∀ x y z : LinearMap.ker (LinearMap.trace E V),
      z.val = x.val * y.val - y.val * x.val → i z = ⁅i x, i y⁆) :
    (killingForm K A).compl₁₂ i i ≠ 0 := by
  let S := LinearMap.ker (LinearMap.trace E V)
  let c (x y : S) : S := ⟨x.val * y.val - y.val * x.val, by
    dsimp only [S]
    rw [LinearMap.mem_ker, map_sub, LinearMap.trace_mul_comm, sub_self]⟩
  let H : LieSubalgebra K A := { LinearMap.range i with
    lie_mem' := by
      rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨c x y, hb _ _ _ rfl⟩ }
  obtain ⟨x, y, hx, he⟩ := opposite_pair hd
  have hx' : i x ≠ 0 := fun h => hx (hi (h.trans (map_zero i).symm))
  have he' : ⁅⁅i x, i y⁆, i x⁆ = i x + i x := by
    rw [← hb _ _ (c x y) rfl, ← map_add]
    exact (hb _ _ (x + x) he.symm).symm
  intro hz
  apply trace_nonzero H ⟨i x, x, rfl⟩ ⟨i y, y, rfl⟩ hx' he'
  ext ⟨_, s, rfl⟩ ⟨_, t, rfl⟩
  change (killingForm K A).compl₁₂ i i s t = 0
  rw [hz, LinearMap.zero_apply, LinearMap.zero_apply]

end Langlands.GroupScheme.KottwitzHilbert
