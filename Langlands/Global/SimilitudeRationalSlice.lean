import Langlands.Global.SimilitudeSliceNormOne
import Langlands.Shimura.Unitary.PositiveArithmeticFinite

/-! # The discrete rational subgroup of the adelic similitude slice -/

noncomputable section

open Langlands.Global Set
open scoped TensorProduct Topology

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)

local notation "Af" => FiniteAdeles ℚ

/-- Diagonal rational points, viewed in the adelic multiplier-norm-one subgroup. -/
def adelicNormOneDiagonal : σ.similitudes →* σ.adelicNormOne where
  toFun x := ⟨_, σ.diagonal_mem_adelicNormOne x⟩
  map_one' := Subtype.ext (Prod.ext (_root_.map_one _) (_root_.map_one _))
  map_mul' x y := Subtype.ext (Prod.ext (_root_.map_mul _ x y) (_root_.map_mul _ x y))

variable [Module.Finite ℚ B] [Nontrivial B]

private theorem discreteTopology_adelicNormOneDiagonal_range :
    DiscreteTopology σ.adelicNormOneDiagonal.range := by
  let b := Module.finBasis ℚ B
  let I := Fin (Module.finrank ℚ B)
  let : TopologicalSpace (ℝ ⊗[ℚ] B) := moduleTopology ℝ _
  let : TopologicalSpace (Af ⊗[ℚ] B) := moduleTopology Af _
  let eR := coordinateEquiv ℝ b
  let eF := coordinateEquiv Af b
  let xR (x : σ.adelicNormOne) : ℝ ⊗[ℚ] B := x.val.1.val.1
  let xF (x : σ.adelicNormOne) : Af ⊗[ℚ] B := x.val.2.val.1
  let fR (i : I) (x : σ.adelicNormOne) := eR (xR x) i - eR 1 i
  let fF (i : I) (x : σ.adelicNormOne) := eF (xF x) i - eF 1 i
  have hR : Continuous xR := Units.continuous_val.comp
    (continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))
  have hF : Continuous xF := Units.continuous_val.comp
    (continuous_fst.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  let U := ⋂ i : I, (fR i) ⁻¹' Metric.ball 0 1 ∩ (fF i) ⁻¹' (integralFiniteAdeles ℚ : Set Af)
  have hU : IsOpen U := by
    refine isOpen_iInter_of_finite fun i => ?_
    exact (Metric.isOpen_ball.preimage (((continuous_apply i).comp
      (eR.continuous.comp hR)).sub continuous_const)).inter
      ((isOpen_integralFiniteAdeles ℚ).preimage (((continuous_apply i).comp
        (eF.continuous.comp hF)).sub continuous_const))
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.mpr ⟨U, hU, ?_⟩)
  ext x
  constructor
  · intro hx
    obtain ⟨γ, hγ⟩ := x.property
    have hγU : σ.adelicNormOneDiagonal γ ∈ U := by
      rw [hγ]
      exact hx
    let c : B := (σ.underlyingUnit γ : B) - 1
    have hz (i : I) : b.repr c i = 0 := by
      have h := Set.mem_iInter.mp hγU i
      have hr : fR i (σ.adelicNormOneDiagonal γ) = (b.repr c i : ℝ) := by
        change eR ((1 : ℝ) ⊗ₜ[ℚ] (σ.underlyingUnit γ : B)) i - eR 1 i = _
        rw [← Pi.sub_apply, ← map_sub, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub]
        simp [eR, coordinateEquiv, Algebra.TensorProduct.equivPiOfFiniteBasis_apply, c]
      have hf : fF i (σ.adelicNormOneDiagonal γ) = algebraMap ℚ Af (b.repr c i) := by
        change eF ((1 : Af) ⊗ₜ[ℚ] (σ.underlyingUnit γ : B)) i - eF 1 i = _
        rw [← Pi.sub_apply, ← map_sub, Algebra.TensorProduct.one_def, ← TensorProduct.tmul_sub]
        simp [eF, coordinateEquiv, Algebra.TensorProduct.equivPiOfFiniteBasis_apply, c,
          Algebra.algebraMap_eq_smul_one]
      have hfi : fF i (σ.adelicNormOneDiagonal γ) ∈ integralFiniteAdeles ℚ := h.2
      rw [hf] at hfi
      obtain ⟨n, hn⟩ := exists_intCast_eq_of_mem_integralFiniteAdeles hfi
      have hnR : (n : ℝ) = (b.repr c i : ℝ) := by exact_mod_cast hn
      have hlt : |(n : ℝ)| < 1 := by
        rw [hnR, ← hr]
        exact mem_ball_zero_iff.mp h.1
      have hlt' : |n| < 1 := by exact_mod_cast hlt
      have hn₀ : n = 0 := by
        obtain ⟨h₁, h₂⟩ := abs_lt.mp hlt'
        omega
      simpa only [hn₀, Int.cast_zero] using hn.symm
    have hc : c = 0 := by
      apply b.repr.injective
      ext i
      simpa only [_root_.map_zero, Finsupp.zero_apply] using hz i
    have hγ₁ : γ = 1 := σ.underlyingUnit_injective (algebraMap ℚ B).injective
      (Units.ext (sub_eq_zero.mp hc))
    apply Set.mem_singleton_iff.mpr
    apply Subtype.ext
    change x.val = 1
    rw [← hγ, hγ₁, _root_.map_one]
  · rintro rfl
    change (1 : σ.adelicNormOne) ∈ U
    refine Set.mem_iInter.mpr fun i => ⟨?_, ?_⟩
    · change eR 1 i - eR 1 i ∈ Metric.ball 0 1
      rw [sub_self]
      exact Metric.mem_ball_self zero_lt_one
    · change eF 1 i - eF 1 i ∈ integralFiniteAdeles ℚ
      rw [sub_self]
      exact (integralFiniteAdeles ℚ).zero_mem

/-- Rational points in the adelic slice form a discrete subgroup. -/
theorem isDiscrete_rationalSliceSubgroup : IsDiscrete (σ.rationalSliceSubgroup : Set σ.SlicePoints) := by
  let e := σ.adelicNormOneSliceEquiv
  have h : e '' (σ.adelicNormOneDiagonal.range : Set σ.adelicNormOne) =
      (σ.rationalSliceSubgroup : Set σ.SlicePoints) := by
    ext p
    constructor
    · rintro ⟨_, ⟨γ, rfl⟩, rfl⟩
      exact ⟨γ, (σ.adelicNormOneSliceEquiv_diagonal γ).symm⟩
    · rintro ⟨γ, rfl⟩
      exact ⟨σ.adelicNormOneDiagonal γ, ⟨γ, rfl⟩, σ.adelicNormOneSliceEquiv_diagonal γ⟩
  let : DiscreteTopology σ.adelicNormOneDiagonal.range :=
    σ.discreteTopology_adelicNormOneDiagonal_range
  exact h ▸ (SetLike.isDiscrete_iff_discreteTopology.mpr
    (inferInstance : DiscreteTopology σ.adelicNormOneDiagonal.range)).image
      e.toHomeomorph.isEmbedding.isInducing

/-- The rational subgroup is closed in the adelic slice. -/
theorem isClosed_rationalSliceSubgroup : IsClosed (σ.rationalSliceSubgroup : Set σ.SlicePoints) := by
  let : T2Space σ.SlicePoints := σ.slicePoints_t2Space
  exact σ.rationalSliceSubgroup.isClosed_of_isDiscrete σ.isDiscrete_rationalSliceSubgroup

end Langlands.Shimura.AlgebraInvolution
