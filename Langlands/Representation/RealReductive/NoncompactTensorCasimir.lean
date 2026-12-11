import Langlands.Representation.RealReductive.CartanInvolutionQuotient
import Langlands.Representation.RealReductive.CompactCartanTensorCasimir
import Langlands.Representation.RealReductive.CompactCartanTensorWeights

/-! # Cancellation of the noncompact mixed tensor term -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra

/-- The compact summands in the trace Casimir for a basis adapted to the
Cartan decomposition. -/
def compactTraceCasimirSummand {N : ℕ} (Y : Fin N → R.lieAlgebra) (sgn : Fin N → ℝ) : U :=
  (2 : ℂ) • R.casimir Y (fun i => if sgn i = -1 then -1 else 0)

/-- An operator from the enveloping centre preserves compact highest weight
spaces. -/
theorem envelopingCenter_apply_mem_compactCartanHighestWeightSpace
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (z : R.envelopingCenter) {P : Set (𝔱 →ₗ[ℝ] ℂ)} {ν : 𝔱 →ₗ[ℝ] ℂ} {x : V}
    (hx : x ∈ R.compactCartanHighestWeightSpace P d ν) :
    UniversalEnvelopingAlgebra.lift ℂ d z x ∈ R.compactCartanHighestWeightSpace P d ν := by
  let T := UniversalEnvelopingAlgebra.lift ℂ d z
  have hcomm (Y : R.complexLieAlgebra) (y : V) : d Y (T y) = T (d Y y) := by
    have h := congrArg (UniversalEnvelopingAlgebra.lift ℂ d)
      ((Subalgebra.mem_center_iff.mp z.property) (UniversalEnvelopingAlgebra.ι ℂ Y))
    rw [map_mul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] at h
    exact LinearMap.congr_fun h y
  rcases R.mem_compactCartanHighestWeightSpace.mp hx with ⟨hw, hn⟩
  apply R.mem_compactCartanHighestWeightSpace.mpr
  refine ⟨R.mem_compactCartanWeightSpace.mpr (fun X => ?_), fun α hα Y hY => ?_⟩
  · rw [show (UniversalEnvelopingAlgebra.lift ℂ d) ↑z x = T x from rfl, hcomm,
      R.mem_compactCartanWeightSpace.mp hw X, map_smul]
  · rw [show (UniversalEnvelopingAlgebra.lift ℂ d) ↑z x = T x from rfl, hcomm, hn α hα Y hY,
      map_zero]

variable (dV : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (dF : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ F)
  (J : Module.End ℂ F)

private theorem secondCartan_apply_tensorLieAction_of_compact
    (hJ : R.IsCartanInvolutionOn dF J) {X : R.lieAlgebra} (hX : X ∈ R.realKAlgebra)
    (x : V ⊗[ℂ] F) :
    TensorProduct.map LinearMap.id J (tensorLieAction dV dF ((1 : ℂ) ⊗ₜ[ℝ] X) x) =
      tensorLieAction dV dF ((1 : ℂ) ⊗ₜ[ℝ] X) (TensorProduct.map LinearMap.id J x) := by
  let K := TensorProduct.map (LinearMap.id : Module.End ℂ V) J
  let D := tensorLieAction dV dF ((1 : ℂ) ⊗ₜ[ℝ] X)
  have h : K.comp D = D.comp K := by
    apply TensorProduct.ext'
    intro v f
    simp only [K, D, LinearMap.comp_apply, tensorLieAction_tmul, map_add,
      TensorProduct.map_tmul, LinearMap.id_apply, hJ.2, complexLieCartan_tmul,
      R.mem_realKAlgebra_iff_lieCartan.mp hX]
  exact LinearMap.congr_fun h x

private theorem cartan_apply_lieAction_of_noncompact (hJ : R.IsCartanInvolutionOn dF J)
    {X : R.lieAlgebra} (hX : X ∈ R.pSpace) (f : F) :
    J (dF ((1 : ℂ) ⊗ₜ[ℝ] X) f) = -dF ((1 : ℂ) ⊗ₜ[ℝ] X) (J f) := by
  rw [hJ.2, complexLieCartan_tmul, R.mem_pSpace_iff_lieCartan.mp hX,
    TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply]

/-- On a compact highest weight line in a Cartan eigenspace of the second
factor involution, the mixed part of the noncompact Casimir action vanishes. -/
theorem casimirMixedTensorAction_apply_eq_zero_of_highestWeightLine {N : ℕ}
    (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (sgn : Fin N → ℝ)
    (hY : ∀ i j, R.lieTraceForm (Y i) (Y j) = if i = j then 1 else 0)
    (hsgn : ∀ i, (sgn i = 1 ∧ Y i ∈ R.pSpace) ∨ (sgn i = -1 ∧ Y i ∈ R.realKAlgebra))
    (hJ : R.IsCartanInvolutionOn dF J)
    {P : Set (𝔱 →ₗ[ℝ] ℂ)} {ν : 𝔱 →ₗ[ℝ] ℂ} {x : V ⊗[ℂ] F} {ε : ℂ}
    (hline : R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) ν = ℂ ∙ x)
    (hε : ε ≠ 0) (hx : TensorProduct.map LinearMap.id J x = ε • x) :
    R.casimirMixedTensorAction Y (fun i => if sgn i = 1 then 1 else 0) dV dF x = 0 := by
  let K := TensorProduct.map (LinearMap.id : Module.End ℂ V) J
  let n (i : Fin N) : ℝ := if sgn i = 1 then 1 else 0
  let k (i : Fin N) : ℝ := if sgn i = -1 then -1 else 0
  let L := UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF)
  let Ω := L R.traceCasimir
  let C := L (R.casimir Y k)
  let D := L (R.casimir Y n)
  let M := R.casimirMixedTensorAction Y n dV dF
  have hp (i : Fin N) (hi : sgn i = 1) : Y i ∈ R.pSpace := by
    rcases hsgn i with h | h
    · exact h.2
    · have h' := hi.symm.trans h.1
      norm_num at h'
  have hk (i : Fin N) (hi : sgn i = -1) : Y i ∈ R.realKAlgebra := by
    rcases hsgn i with h | h
    · have h' := hi.symm.trans h.1
      norm_num at h'
    · exact h.2
  have hΩ : K (Ω x) = ε • Ω x := by
    have hw : x ∈ R.compactCartanHighestWeightSpace P (tensorLieAction dV dF) ν := by
      rw [hline]
      exact Submodule.mem_span_singleton_self _
    have hmem := R.envelopingCenter_apply_mem_compactCartanHighestWeightSpace
      (tensorLieAction dV dF) R.traceCasimir hw
    rw [hline] at hmem
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
    change c • x = Ω x at hc
    rw [← hc, map_smul, show K x = ε • x from hx, smul_comm]
  have hC (y : V ⊗[ℂ] F) : K (C y) = C (K y) := by
    simp only [C, L, R.lift_casimir, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
      map_smul, Module.End.mul_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : sgn i = -1
    · simp only [K, R.secondCartan_apply_tensorLieAction_of_compact dV dF J hJ (hk i hi)]
    · simp [k, hi]
  have hD (y : V ⊗[ℂ] F) : (2 : ℂ) • D y = Ω y - (2 : ℂ) • C y := by
    have h := congrArg (fun z : U => L z y) (R.traceCasimir_sub_compact_sum_eq Y sgn hY hsgn)
    simpa only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply] using h.symm
  have hDparity : K (D x) = ε • D x := by
    apply smul_right_injective (V ⊗[ℂ] F) (by norm_num : (2 : ℂ) ≠ 0)
    calc
      (2 : ℂ) • K (D x) = K ((2 : ℂ) • D x) := (K.map_smul _ _).symm
      _ = ε • (Ω x - (2 : ℂ) • C x) := by
        rw [hD, map_sub, map_smul, hΩ, hC, show K x = ε • x from hx, map_smul,
          smul_comm (2 : ℂ) ε, smul_sub]
      _ = (2 : ℂ) • (ε • D x) := by rw [← hD, smul_comm]
  let B₁ := TensorProduct.map (UniversalEnvelopingAlgebra.lift ℂ dV (R.casimir Y n))
    (LinearMap.id : Module.End ℂ F)
  let B₂ := TensorProduct.map (LinearMap.id : Module.End ℂ V)
    (UniversalEnvelopingAlgebra.lift ℂ dF (R.casimir Y n))
  have hB₁ (y : V ⊗[ℂ] F) : K (B₁ y) = B₁ (K y) := by
    have h : K.comp B₁ = B₁.comp K := by
      apply TensorProduct.ext'
      intro v f
      simp only [K, B₁, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
    exact LinearMap.congr_fun h y
  have hB₂ (y : V ⊗[ℂ] F) : K (B₂ y) = B₂ (K y) := by
    have h : K.comp B₂ = B₂.comp K := by
      apply TensorProduct.ext'
      intro v f
      simp only [K, B₂, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply]
      congr 1
      simp only [R.lift_casimir, LinearMap.sum_apply, map_sum, LinearMap.smul_apply,
        map_smul, Module.End.mul_apply]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : sgn i = 1
      · rw [R.cartan_apply_lieAction_of_noncompact dF J hJ (hp i hi),
          R.cartan_apply_lieAction_of_noncompact dF J hJ (hp i hi), map_neg, neg_neg]
      · simp [n, hi]
    exact LinearMap.congr_fun h y
  have hM (y : V ⊗[ℂ] F) : K (M y) = -M (K y) := by
    have h : K.comp M = -(M.comp K) := by
      apply TensorProduct.ext'
      intro v f
      simp only [K, M, casimirMixedTensorAction, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.id_apply, LinearMap.sum_apply, map_sum, LinearMap.smul_apply, map_smul,
        LinearMap.neg_apply, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : sgn i = 1
      · rw [R.cartan_apply_lieAction_of_noncompact dF J hJ (hp i hi),
          TensorProduct.tmul_neg, smul_neg]
      · simp [n, hi]
    exact LinearMap.congr_fun h y
  have hsplit (y : V ⊗[ℂ] F) : D y = B₁ y + B₂ y + (2 : ℂ) • M y := by
    have h := R.lift_casimir_tensor_eq Y n dV dF
    simpa only [LinearMap.add_apply, LinearMap.smul_apply] using LinearMap.congr_fun h y
  have hOpp : (2 : ℂ) • (ε • M x) = -((2 : ℂ) • (ε • M x)) := by
    have h := hDparity
    rw [hsplit, map_add, map_add, map_smul, hB₁, hB₂, hM, show K x = ε • x from hx,
      map_smul, map_smul, map_smul, smul_neg, smul_add, smul_add, smul_comm ε (2 : ℂ)] at h
    exact (add_left_cancel h).symm
  have hzero : (2 : ℂ) • ((2 : ℂ) • (ε • M x)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hOpp]
    exact neg_add_cancel _
  by_contra hn
  exact (smul_ne_zero two_ne_zero (smul_ne_zero two_ne_zero (smul_ne_zero hε hn))) hzero

end Langlands.RealReductive.RealReductiveGroup
