import Langlands.Endoscopy.LieKernel.RootWeil
import Mathlib.Algebra.Lie.BaseChange

/-! # Root coordinates of adjoint operators -/

noncomputable section

open TensorProduct Langlands.Endoscopy.TransferFactor

universe u v w

namespace Langlands.Endoscopy.LieKernel.RootWeil

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {V : Type v} [LieRing V] [LieAlgebra F V]
  {X : Type w} [AddCommGroup X] [DecidableEq X]
  {ρ : Representation ℤ (K ≃ₐ[F] K) X} {R : Finset X}

theorem skew_extension {B : LinearMap.BilinForm F V}
    (h : ∀ t x y : V, B ⁅t, x⁆ y = -B x ⁅t, y⁆) (t x y : K ⊗[F] V) :
    B.baseChange K ⁅t, x⁆ y = -B.baseChange K x ⁅t, y⁆ := by
  induction t using TensorProduct.inductionOn with
  | add a b ha hb => simp only [add_lie, map_add, LinearMap.add_apply, ha, hb, neg_add]
  | tmul a u =>
    induction x using TensorProduct.inductionOn with
    | add b c hb hc => simp only [lie_add, map_add, LinearMap.add_apply, hb, hc, neg_add]
    | tmul b v =>
      induction y using TensorProduct.inductionOn with
      | add c d hc hd => simp only [lie_add, map_add, hc, hd, neg_add]
      | tmul c w =>
        simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.BilinForm.baseChange_tmul,
          h, neg_smul, mul_assoc, mul_left_comm]

namespace Splitting

variable (D : Splitting V ρ R) {x : V} {d : X → K}

/-- Diagonal action after extension of scalars. -/
def Eigen (x : V) (d : X → K) : Prop :=
  ∀ i z, z ∈ D.W i → ⁅(1 : K) ⊗ₜ[F] x, z⁆ = d i • z

theorem coord_lie (h : D.Eigen x d) (i : X) (v : V) :
    D.coord i ⁅x, v⁆ = d i • D.coord i v := by
  have hp (z : K ⊗[F] V) :
      D.proj i ⁅(1 : K) ⊗ₜ[F] x, z⁆ = d i • D.proj i z := by
    have hz : z ∈ iSup D.W := D.internal.submodule_iSup_eq_top ▸ Submodule.mem_top
    refine Submodule.iSup_induction D.W (motive := fun y =>
      D.proj i ⁅(1 : K) ⊗ₜ[F] x, y⁆ = d i • D.proj i y) hz ?_ (by simp) ?_
    · intro j y hy
      rw [h j y hy, map_smul, D.proj_of_mem hy]
      split
      · subst j; rfl
      · simp
    · intro a b ha hb
      rw [lie_add, map_add, ha, hb, map_add, smul_add]
  have he := hp ((1 : K) ⊗ₜ[F] v)
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul] at he
  exact he

theorem cartan_iff (h : D.Eigen x d) (h0 : d 0 = 0) (hn : ∀ i ∈ R, d i ≠ 0) (v : V) :
    ⁅x, v⁆ = 0 ↔ ∀ i ∈ R, D.coord i v = 0 := by
  constructor
  · intro he i hi
    have hv := D.coord_lie h i v
    rw [he, map_zero] at hv
    exact (smul_eq_zero.mp hv.symm).resolve_left (hn i hi)
  · intro hv
    apply D.coord_ext
    intro i
    rw [D.coord_lie h, map_zero]
    by_cases hi : i ∈ R
    · simp [hv i hi]
    · by_cases h' : i = 0
      · simp [h', h0]
      · rw [D.vanish (by simp [h', hi]) (D.coord_mem i v), smul_zero]

theorem datum (h : D.Eigen x d) (hn : ∀ i ∈ R, d i ≠ 0) (hneg : ∀ i, d (-i) = -d i) :
    ∃ a : X → Kˣ, IsADatum ρ R a ∧ ∀ i ∈ R, (a i : K) = d i := by
  let a := fun i => if hi : i ∈ R then Units.mk0 (d i) (hn i hi) else 1
  have ha (i) (hi : i ∈ R) : (a i : K) = d i := by simp [a, hi]
  refine ⟨a, ⟨?_, fun i hi => by rw [ha _ (D.stable.neg_mem _ hi), ha i hi, hneg]⟩, ha⟩
  intro σ i hi
  obtain ⟨v, hv⟩ := D.coord_nonzero (D.stable.galois_mem σ _ hi)
  rw [ha _ (D.stable.galois_mem _ _ hi), ha i hi]
  apply smul_left_injective K hv
  have he := congrArg (act σ) (D.coord_lie h i v)
  rwa [D.act_coord, D.coord_lie h, act_smul, D.act_coord] at he

theorem ratio (h : D.Eigen x d) (hn : ∀ i ∈ R, d i ≠ 0)
    (τ : V ≃ₗ[F] V) (ht : ∀ v, ⁅x, τ v⁆ = ⁅τ x, v⁆)
    {d' : X → K} (h' : D.Eigen (τ x) d') :
    (∀ i ∈ R, d' i ≠ 0) ∧ ∀ i ∈ R, ∀ v, D.coord i (τ v) = (d' i / d i) • D.coord i v := by
  have he (i : X) (v : V) : d i • D.coord i (τ v) = d' i • D.coord i v := by
    rw [← D.coord_lie h, ht, D.coord_lie h']
  constructor
  · intro i hi hz
    obtain ⟨v, hv⟩ := D.coord_nonzero hi
    have hb := he i (τ.symm v)
    rw [LinearEquiv.apply_symm_apply, hz, zero_smul] at hb
    exact hv ((smul_eq_zero.mp hb).resolve_left (hn i hi))
  · intro i hi v
    apply smul_right_injective _ (hn i hi)
    dsimp only
    rw [he, ← mul_smul, mul_div_cancel₀ _ (hn i hi)]

end Splitting
end Langlands.Endoscopy.LieKernel.RootWeil
