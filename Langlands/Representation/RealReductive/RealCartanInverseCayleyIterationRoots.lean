import Langlands.Representation.RealReductive.RealCartanInverseCayleyIteration

/-! # The noncompact roots in the iterated inverse Cayley Cartan -/

set_option autoImplicit false

noncomputable section

open scoped BigOperators TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

open private lie_sum_compactDirection from Langlands.Representation.RealReductive.RealCartanRootCayley
open private lie_cartan_compactDirection coroot_ne_zero
  from Langlands.Representation.RealReductive.RealCartanInverseCayley
open private lie_coroot_sum trace_compactDirection_neg trace_compactDirection_cartan
  from Langlands.Representation.RealReductive.RealCartanInverseCayleyRoot
open private lie_compactDirection_dagger_eq_zero
  from Langlands.Representation.RealReductive.RealCartanInverseCayleyTransport
open private imaginaryRootPlane_bracket
  from Langlands.Representation.RealReductive.CompactCartanRootPlane

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {h C : LieSubalgebra ℝ R.lieAlgebra} {α β : h →ₗ[ℝ] ℂ}

namespace RealCartanRootTriple

private theorem lie_compactDirection_coroot_eq_zero
    (P : R.RealCartanRootTriple h α) (Q : R.RealCartanRootTriple h β)
    (hPQ : ⁅P.compactDirection, Q.positive⁆ = 0) :
    ⁅P.compactDirection, (Q.coroot : R.lieAlgebra)⁆ = 0 := by
  rw [← Q.bracket, leibniz_lie, hPQ, lie_compactDirection_dagger_eq_zero P hPQ, zero_lie,
    lie_zero, add_zero]

private theorem trace_compactDirection_eq_zero_of_commute
    (P : R.RealCartanRootTriple h α) (Q : R.RealCartanRootTriple h β)
    (hQP : ⁅Q.compactDirection, P.positive⁆ = 0) :
    R.lieAlgebraTraceForm P.compactDirection Q.compactDirection = 0 := by
  have ht := R.lieAlgebraTraceForm_lie_left (P.coroot : R.lieAlgebra)
    (P.positive + R.daggerLie P.positive) Q.compactDirection
  rw [lie_coroot_sum P, ← lie_skew (P.coroot : R.lieAlgebra) Q.compactDirection,
    Q.lie_compactDirection_coroot_eq_zero P hQP, neg_zero, map_zero, neg_zero, map_smul,
    LinearMap.smul_apply, smul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

/-- The imaginary linear form on a transformed Cartan read by the trace
pairing with the compact direction of the original triple. -/
def iteratedInverseCayleyRoot (P : R.RealCartanRootTriple h α)
    (C : LieSubalgebra ℝ R.lieAlgebra) : C →ₗ[ℝ] ℂ :=
  ((R.lieAlgebraTraceForm P.compactDirection).comp C.incl.toLinearMap).smulRight
    (2 * Complex.I / (R.lieAlgebraTraceForm P.compactDirection P.compactDirection : ℂ))

variable {n : ℕ} {a : Fin n → h →ₗ[ℝ] ℂ} (P : ∀ i, R.RealCartanRootTriple h (a i))
  (hcommute : ∀ ⦃i j⦄, i ≠ j → ⁅(P i).compactDirection, (P j).positive⁆ = 0)

include hcommute

theorem iteratedInverseCayleyRoot_apply (hh : R.IsCartanSubalgebra h)
    (i : Fin n) (X : C) (Z : h) (r : Fin n → ℝ)
    (hX : (X : R.lieAlgebra) = (Z : R.lieAlgebra) + ∑ j, r j • (P j).compactDirection) :
    (P i).iteratedInverseCayleyRoot C X = (2 * (r i : ℂ)) * Complex.I := by
  let d := R.lieAlgebraTraceForm (P i).compactDirection (P i).compactDirection
  have hd : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (trace_compactDirection_neg (P i)).ne
  have ht : R.lieAlgebraTraceForm (P i).compactDirection (X : R.lieAlgebra) = r i * d := by
    rw [hX, map_add, trace_compactDirection_cartan (P i) hh Z, zero_add, map_sum,
      Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul]
    · intro j _ hji
      rw [map_smul, (P i).trace_compactDirection_eq_zero_of_commute (P j) (hcommute hji),
        smul_zero]
    · simp
  change R.lieAlgebraTraceForm (P i).compactDirection (X : R.lieAlgebra) •
      (2 * Complex.I / (d : ℂ)) = _
  rw [ht, Complex.real_smul, Complex.ofReal_mul]
  field_simp [hd]

/-- Each original triple supplies a normalized noncompact imaginary root
plane in the Cartan obtained by the iterated inverse Cayley transforms. -/
theorem iteratedInverseCayleyRoot_isNoncompact (hh : R.IsThetaStableCartan h)
    (hC : R.IsThetaStableCartan C)
    (hmem : ∀ X : R.lieAlgebra, X ∈ C ↔
      ∃ Z : h, (∀ j, (a j Z).re = 0) ∧ ∃ r : Fin n → ℝ,
        X = (Z : R.lieAlgebra) + ∑ j, r j • (P j).compactDirection) (i : Fin n) :
    R.IsNoncompactImaginaryCartanRoot C ((P i).iteratedInverseCayleyRoot C) ∧
      ∃ T : C, R.IsNoncompactCartanRootPlane ((P i).iteratedInverseCayleyRoot C)
          ((2 : ℝ)⁻¹ • (P i).coroot : R.lieAlgebra)
          ((2 : ℝ)⁻¹ • ((P i).positive + R.daggerLie (P i).positive)) ∧
        (((P i).iteratedInverseCayleyRoot C T).im = 1) ∧
        ((T : R.lieAlgebra) = (2 : ℝ)⁻¹ • (P i).compactDirection) ∧
        ⁅(2 : ℝ)⁻¹ • ((P i).coroot : R.lieAlgebra),
          (2 : ℝ)⁻¹ • ((P i).positive + R.daggerLie (P i).positive)⁆ = (T : R.lieAlgebra) := by
  let b := (P i).iteratedInverseCayleyRoot C
  let L := (P i).compactDirection
  let W := (P i).positive + R.daggerLie (P i).positive
  let U : R.lieAlgebra := (2 : ℝ)⁻¹ • ((P i).coroot : R.lieAlgebra)
  let V : R.lieAlgebra := (2 : ℝ)⁻¹ • W
  let r : Fin n → ℝ := Pi.single i (2 : ℝ)⁻¹
  have hrepr : (2 : ℝ)⁻¹ • L =
      ((0 : h) : R.lieAlgebra) + ∑ j, r j • (P j).compactDirection := by
    simp [r, Pi.single_apply, Finset.sum_ite_eq', ite_smul, L]
  let T : C := ⟨(2 : ℝ)⁻¹ • L, (hmem _).mpr ⟨0, by simp, r, hrepr⟩⟩
  have hT : (b T).im = 1 := by
    rw [show b T = _ from iteratedInverseCayleyRoot_apply P hcommute hh.1 i T 0 r hrepr]
    norm_num [r, Complex.mul_im]
  have hU : U ∈ R.pSpace := R.pSpace.smul_mem _
    (R.mem_pSpace.mpr (congrArg Subtype.val (P i).daggerLie_coroot))
  have hV : V ∈ R.pSpace := by
    have hW : R.daggerLie W = W := by
      dsimp only [W]
      rw [map_add, R.daggerLie_daggerLie, add_comm]
    exact R.pSpace.smul_mem _ (R.mem_pSpace.mpr (congrArg Subtype.val hW))
  have hU0 : U ≠ 0 := smul_ne_zero (by norm_num) (coroot_ne_zero (P i))
  have hbr : ⁅U, V⁆ = (T : R.lieAlgebra) := by
    change ⁅(2 : ℝ)⁻¹ • ((P i).coroot : R.lieAlgebra), (2 : ℝ)⁻¹ • W⁆ = (2 : ℝ)⁻¹ • L
    rw [smul_lie, lie_smul, lie_coroot_sum (P i)]
    module
  have hre (X : C) : (b X).re = 0 := by
    obtain ⟨Z, _, c, hX⟩ := (hmem X).mp X.property
    rw [show b X = _ from iteratedInverseCayleyRoot_apply P hcommute hh.1 i X Z c hX]
    simp [Complex.mul_re, Complex.mul_im]
  have hrot (X : C) : ⁅(X : R.lieAlgebra), U⁆ = -(b X).im • V ∧
      ⁅(X : R.lieAlgebra), V⁆ = (b X).im • U := by
    obtain ⟨Z, hZ, c, hX⟩ := (hmem X).mp X.property
    have hc : (b X).im = 2 * c i := by
      rw [show b X = _ from iteratedInverseCayleyRoot_apply P hcommute hh.1 i X Z c hX]
      simp [Complex.mul_re, Complex.mul_im]
    have hLZ (Y : R.lieAlgebra) (hZY : ⁅(Z : R.lieAlgebra), Y⁆ = 0)
        (hLY : ∀ j, j ≠ i → ⁅(P j).compactDirection, Y⁆ = 0) :
        ⁅(X : R.lieAlgebra), Y⁆ = c i • ⁅L, Y⁆ := by
      rw [hX, add_lie, hZY, zero_add, sum_lie, Finset.sum_eq_single i, smul_lie]
      · intro j _ hji
        rw [smul_lie, hLY j hji, smul_zero]
      · simp
    have hLH : ⁅L, ((P i).coroot : R.lieAlgebra)⁆ = -(2 : ℝ) • W := by
      rw [← lie_skew, lie_cartan_compactDirection (P i) (P i).coroot, (P i).coroot_value, neg_smul]
    have hLW : ⁅L, W⁆ = (2 : ℝ) • ((P i).coroot : R.lieAlgebra) := by
      rw [← lie_skew, lie_sum_compactDirection (P i), neg_smul, neg_neg]
    have hZW : ⁅(Z : R.lieAlgebra), W⁆ = 0 := by
      dsimp only [W]
      rw [lie_add, (P i).positive_bracket, (P i).negative_bracket, hZ i, neg_zero,
        zero_smul, zero_smul, add_zero]
    constructor
    · dsimp only [U, V]
      rw [lie_smul, hLZ _ (lie_eq_zero_of_isCartanSubalgebra hh.1 Z.property (P i).coroot.property)
        (fun j hj => (P j).lie_compactDirection_coroot_eq_zero (P i) (hcommute hj)), hLH, hc]
      module
    · dsimp only [U, V]
      rw [lie_smul, hLZ _ hZW (fun j hj => ?_), hLW, hc]
      · module
      · dsimp only [W]
        rw [lie_add, hcommute hj, lie_compactDirection_dagger_eq_zero (P j) (hcommute hj), add_zero]
  let E : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] U + Complex.I ⊗ₜ[ℝ] V
  have hE0 : E ≠ 0 := by
    intro he
    exact hU0 (by simpa only [E, map_add, R.complexLieAlgebraCoefficient_tmul, Complex.reLm_coe,
      Complex.one_re, Complex.I_re, one_smul, zero_smul, add_zero, map_zero]
      using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) he)
  have hE : E ∈ R.cartanRootSpace C b := by
    apply (R.mem_cartanRootSpace C).mpr
    intro X
    let c := (b X).im
    have hbc : b X = (c : ℂ) * Complex.I := by
      apply Complex.ext
      · simpa [Complex.mul_re] using hre X
      · simp [c, Complex.mul_im]
    have hleft : (1 : ℂ) ⊗ₜ[ℝ] (-c • V) = (-(c : ℂ)) ⊗ₜ[ℝ] V := by
      rw [← TensorProduct.smul_tmul, Complex.real_smul, mul_one, Complex.ofReal_neg]
    have hright : Complex.I ⊗ₜ[ℝ] (c • U) = ((c : ℂ) * Complex.I) ⊗ₜ[ℝ] U := by
      rw [← TensorProduct.smul_tmul, Complex.real_smul]
    let Xc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)
    change ⁅Xc, E⁆ = b X • E
    dsimp only [E]
    rw [lie_add Xc]
    dsimp only [Xc]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      one_mul, one_mul, (hrot X).1, (hrot X).2, hleft, hright, hbc, smul_add,
      TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, mul_one,
      mul_assoc, Complex.I_mul_I, mul_neg, mul_one, add_comm]
  have hb : R.IsCartanRoot C b := by
    refine ⟨?_, (Submodule.ne_bot_iff _).mpr ⟨E, hE, hE0⟩⟩
    intro he
    simp [he] at hT
  refine ⟨⟨⟨hb, hre⟩, ?_⟩, T, ⟨hU, hV, hU0, hrot, imaginaryRootPlane_bracket R hC.1 b hrot⟩,
    hT, rfl, hbr⟩
  have hdim := R.finrank_cartanRootSpace_eq_one hC hb
  rw [eq_span_singleton_of_mem_of_finrank_eq_one hdim hE hE0, Submodule.span_le]
  rintro X rfl
  let S := Submodule.span ℂ (Set.range fun Y : R.pSpace => (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra))
  have hUt : (1 : ℂ) ⊗ₜ[ℝ] U ∈ S := Submodule.subset_span ⟨⟨U, hU⟩, rfl⟩
  have hVt : (1 : ℂ) ⊗ₜ[ℝ] V ∈ S := Submodule.subset_span ⟨⟨V, hV⟩, rfl⟩
  have hVi := S.smul_mem Complex.I hVt
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one] at hVi
  exact S.add_mem hUt hVi

end RealCartanRootTriple

end Langlands.RealReductive.RealReductiveGroup
