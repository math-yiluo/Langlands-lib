import Langlands.Representation.RealReductive.UniformCartanProduct
import Langlands.Representation.RealReductive.RegularCartanRadialExpansion
import Langlands.Representation.RealReductive.CartanSliceRadialDistribution
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Algebra.HarishChandra.CenterBorelWeightBasis
import Langlands.Representation.RealReductive.CartanRootTransport

/-! # Local conjugation uniformly away from Cartan root walls -/

noncomputable section

open Filter Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "L" => ComplexGroupLieAlgebra I G
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv
local notation "V" => R.lieAlgebra
local notation "EndV" => V →L[ℝ] V

open private chartAdjoint chartAdjoint_apply from
  Langlands.Representation.RealReductive.CartanSliceRadialDistribution

variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)

set_option maxHeartbeats 800000 in
private theorem exists_opposite_sliceEigenvalue (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G}
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) (i : Fin B.n) (hi : 0 < realWeight B.w X₀ i) :
    ∃ j : B.NegativeLetterIndex,
      R.cartanSliceAdjointEigenvalue B g i * R.cartanSliceAdjointEigenvalue B g j = 1 := by
  have hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱
  have hi' : B.w i ≠ 0 := fun h => hi.ne' ((B.realWeight_eq_zero_iff i).mpr h)
  obtain ⟨e, he, f, hf, h, hef, hval⟩ := hC.exists_sl2 (B.w i) hi' (B.weightSpace_ne_bot i)
  have hh : (h : L) ≠ 0 := by
    intro h₀
    have h' : h = 0 := Subtype.ext h₀
    have hz : B.w i 0 = 0 := by
      apply smul_left_injective ℂ (B.b.ne_zero i)
      dsimp only
      rw [← B.lie_eq, ZeroMemClass.coe_zero, zero_smul]
      exact zero_lie («L» := L) (B.b i)
    rw [h', hz] at hval
    exact two_ne_zero hval.symm
  have hf' : f ≠ 0 := fun h₀ => hh (by rw [← hef, h₀, lie_zero])
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr (show B.b.repr f ≠ 0 by simpa)
  have hw := weight_eq_of_basis_repr_ne_zero B.b B.w B.mem hf (Finsupp.mem_support_iff.mp hj)
  have hneg : realWeight B.w X₀ j < 0 := by simpa [realWeight, hw] using hi
  have hj' : B.w j ≠ 0 := fun h => hneg.ne ((B.realWeight_eq_zero_iff j).mpr h)
  let σ := chartAdjoint R g
  have heig (k : Fin B.n) (hk : B.w k ≠ 0) (v : L) (hv : v ∈ LieModule.weightSpace L (B.w k)) :
      σ v = R.cartanSliceAdjointEigenvalue B g k • v := by
    let b : LieModule.weightSpace L (B.w k) := ⟨B.b k, B.mem k⟩
    have hb : b ≠ 0 := fun h => B.b.ne_zero k (congrArg Subtype.val h)
    have hd := hC.finrank_weightSpace (B.w k) hk (B.weightSpace_ne_bot k)
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' b hb).mp hd ⟨v, hv⟩
    have heq : c • B.b k = v := congrArg Subtype.val hc
    rw [← heq, map_smul, show σ (B.b k) = complexGroupAdjoint I g (B.b k) from
      chartAdjoint_apply R g _, R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱 hfix,
      smul_comm]
  refine ⟨⟨j, hneg⟩, ?_⟩
  have hid : σ (h : L) = h := (chartAdjoint_apply R g _).trans
    (R.complexGroupAdjoint_fixes_cartanSliceSubalgebra hfix h)
  have hh' := congrArg σ hef
  rw [LieEquiv.map_lie, heig i hi' _ he, heig j hj' f (hw.symm ▸ hf),
    smul_lie (R.cartanSliceAdjointEigenvalue B g i) e _,
    lie_smul (R.cartanSliceAdjointEigenvalue B g j) e f,
    hef, hid, smul_smul] at hh'
  exact smul_left_injective ℂ hh (hh'.trans (one_smul ℂ _).symm)

private def sliceInclusion : V →ₗ[ℝ] L :=
  ((e𝔤).toLinearEquiv.toLinearMap.restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ V 1)

private def sliceRealPart : L →ₗ[ℝ] V :=
  (R.complexLieAlgebraCoefficient Complex.reLm).comp
    ((e𝔤).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ)

private theorem sliceRealPart_transport (x : R.complexLieAlgebra) :
    R.sliceRealPart (e𝔤 x) = R.complexLieAlgebraCoefficient Complex.reLm x := by
  change R.complexLieAlgebraCoefficient Complex.reLm ((e𝔤).symm (e𝔤 x)) = _
  rw [LieEquiv.symm_apply_apply]

private theorem sliceRealPart_inclusion (x : V) : R.sliceRealPart (R.sliceInclusion x) = x := by
  change R.sliceRealPart (e𝔤 ((1 : ℂ) ⊗ₜ[ℝ] x)) = _
  rw [R.sliceRealPart_transport, R.complexLieAlgebraCoefficient_tmul]
  simp

private theorem sliceRealPart_adjoint (g : G) (z : L) :
    R.sliceRealPart (complexGroupAdjoint I g z) = R.adjoint g (R.sliceRealPart z) := by
  obtain ⟨x, rfl⟩ := (e𝔤).surjective z
  change R.sliceRealPart (complexGroupAdjoint I g (e𝔤 x)) = R.adjoint g (R.sliceRealPart (e𝔤 x))
  rw [R.complexGroupAdjoint_apply_transport, R.sliceRealPart_transport, R.sliceRealPart_transport]
  induction x using TensorProduct.inductionOn with
  | tmul c y => simp [R.complexAdjoint_tmul]
  | add x y hx hy => simp only [map_add, hx, hy]

open private complexCartanMap from
  Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

private theorem sliceRealPart_mem {z : L} (hz : z ∈ H) : R.sliceRealPart z ∈ 𝔱 := by
  obtain ⟨x, hx, rfl⟩ := hz
  change R.sliceRealPart (e𝔤 x) ∈ 𝔱
  rw [R.sliceRealPart_transport]
  obtain ⟨T, rfl⟩ := hx
  induction T using TensorProduct.inductionOn with
  | tmul c y =>
    change R.complexLieAlgebraCoefficient Complex.reLm (c ⊗ₜ[ℝ] (y : V)) ∈ 𝔱
    rw [R.complexLieAlgebraCoefficient_tmul]
    exact 𝔱.smul_mem _ y.property
  | add T U hT hU => simpa only [map_add] using 𝔱.add_mem hT hU

/-- Apply a complex diagonal matrix in the sorted weight basis to a real input, then
extract the real part in the original Lie algebra. -/
def cartanSliceRealDiagonal : (Fin B.n → ℂ) →ₗ[ℝ] (EndV) where
  toFun a := LinearMap.toContinuousLinearMap (R.sliceRealPart.comp
    (LinearMap.comp ((∑ i, a i • ((B.b.coord i).smulRight (B.b i)) : L →ₗ[ℂ] L).restrictScalars ℝ)
      R.sliceInclusion))
  map_add' a b := by
    apply ContinuousLinearMap.ext
    intro x
    simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    apply ContinuousLinearMap.ext
    intro x
    simp [Finset.smul_sum, mul_smul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← map_smul]
    rfl

private theorem cartanSliceRealDiagonal_apply (a : Fin B.n → ℂ) (x : V) :
    R.cartanSliceRealDiagonal B a x = R.sliceRealPart
      (∑ i, a i • (B.b.repr (R.sliceInclusion x) i • B.b i)) := by
  simp [cartanSliceRealDiagonal, Module.Basis.coord_apply]

private theorem cartanSliceRealDiagonal_one (x : V) : R.cartanSliceRealDiagonal B 1 x = x := by
  rw [R.cartanSliceRealDiagonal_apply]
  simp only [Pi.one_apply, one_smul, B.b.sum_repr, R.sliceRealPart_inclusion]

private def cartanProjectionCoeff (i : Fin B.n) : ℂ := if realWeight B.w X₀ i = 0 then 1 else 0

private theorem cartanProjection_mem (x : V) :
    R.cartanSliceRealDiagonal B (R.cartanProjectionCoeff B) x ∈ 𝔱 := by
  rw [R.cartanSliceRealDiagonal_apply]
  apply R.sliceRealPart_mem
  apply (H).toSubmodule.sum_mem
  intro i _
  by_cases hi : realWeight B.w X₀ i = 0
  · exact (H).smul_mem _ ((H).smul_mem _ (B.zero i hi).1)
  · simp [cartanProjectionCoeff, hi]

private theorem opposite_separation {δ : ℝ} {a b : ℂ} (hab : a * b = 1)
    (hb : δ * (1 + ‖b‖) ≤ ‖1 - b‖) : δ * (1 + ‖a‖) ≤ ‖1 - a‖ := by
  have h := mul_le_mul_of_nonneg_right hb (norm_nonneg a)
  rw [← norm_mul, sub_mul, mul_comm b, hab, one_mul, norm_sub_rev,
    mul_assoc, add_mul, one_mul, ← norm_mul, mul_comm b, hab, norm_one, add_comm ‖a‖] at h
  exact h

private theorem cartanSlice_separation (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G}
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) {δ : ℝ}
    (hsep : ∀ i : B.NegativeLetterIndex,
      δ * (1 + ‖R.cartanSliceAdjointEigenvalue B g i‖) ≤ ‖1 - R.cartanSliceAdjointEigenvalue B g i‖)
    (i : Fin B.n) (hi : realWeight B.w X₀ i ≠ 0) :
    δ * (1 + ‖R.cartanSliceAdjointEigenvalue B g i‖) ≤ ‖1 - R.cartanSliceAdjointEigenvalue B g i‖ := by
  rcases hi.lt_or_gt with h | h
  · exact hsep ⟨i, h⟩
  · obtain ⟨j, hj⟩ := R.exists_opposite_sliceEigenvalue B h𝔱 hfix i h
    exact opposite_separation hj (hsep j)

private theorem diagonal_bound {δ : ℝ} (hδ : 0 < δ) {z : ℂ} (hz : δ * (1 + ‖z‖) ≤ ‖1 - z‖) :
    ‖z / (1 - z)‖ ≤ δ⁻¹ ∧ (z / (1 - z) + 1) * z = z / (1 - z) := by
  have hpos : 0 < ‖1 - z‖ := lt_of_lt_of_le (by positivity) hz
  have hne := norm_pos_iff.mp hpos
  constructor
  · rw [norm_div, div_le_iff₀ hpos, inv_mul_eq_div, le_div_iff₀ hδ]
    nlinarith
  · field_simp
    ring

private theorem diagonal_equation (h𝔱 : R.IsCartanSubalgebra 𝔱) {g : G}
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y) (a : Fin B.n → ℂ)
    (ha : ∀ i, (a i + 1 - R.cartanProjectionCoeff B i) * R.cartanSliceAdjointEigenvalue B g i = a i)
    (x : V) : R.adjoint g⁻¹ (R.cartanSliceRealDiagonal B a x) =
      R.cartanSliceRealDiagonal B a x + x - R.cartanSliceRealDiagonal B (R.cartanProjectionCoeff B) x := by
  have heq : R.cartanSliceRealDiagonal B (a + 1 - R.cartanProjectionCoeff B) x =
      R.cartanSliceRealDiagonal B a x + x - R.cartanSliceRealDiagonal B (R.cartanProjectionCoeff B) x := by
    rw [map_sub, map_add, sub_apply, add_apply,
      R.cartanSliceRealDiagonal_one]
  rw [← heq]
  apply (R.adjoint g).injective
  rw [R.adjoint_adjoint_inv, R.cartanSliceRealDiagonal_apply, R.cartanSliceRealDiagonal_apply,
    ← R.sliceRealPart_adjoint, map_sum (complexGroupAdjoint I g)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply, Pi.add_apply, Pi.one_apply, map_smul,
    R.complexGroupAdjoint_eq_smul_cartanSliceAdjointEigenvalue h𝔱 hfix B i]
  rw [smul_comm (B.b.repr (R.sliceInclusion x) i) (R.cartanSliceAdjointEigenvalue B g i),
    smul_smul (a i + 1 - R.cartanProjectionCoeff B i), ha]

/-- Away from the root walls by a fixed relative gap, every sufficiently small right
perturbation is conjugate to a perturbation in the prescribed Cartan neighborhood. -/
theorem exists_nhds_conj_cartanSlice (h𝔱 : R.IsCartanSubalgebra 𝔱) {δ : ℝ} (hδ : 0 < δ)
    {W : Set 𝔱} (hW : W ∈ 𝓝 0) :
    ∃ U ∈ 𝓝 (1 : G), ∀ g : G, (∀ Y ∈ 𝔱, R.adjoint g Y = Y) →
      (∀ i : B.NegativeLetterIndex,
        δ * (1 + ‖R.cartanSliceAdjointEigenvalue B g i‖) ≤ ‖1 - R.cartanSliceAdjointEigenvalue B g i‖) →
      ∀ u ∈ U, ∃ y ∈ W, ∃ k : G, g * u = k * (g * R.cartanSlice 𝔱 y) * k⁻¹ := by
  let P := R.cartanSliceRealDiagonal B (R.cartanProjectionCoeff B)
  let p : V → 𝔱 := fun x => ⟨P x, R.cartanProjection_mem B x⟩
  have hp : Continuous p := P.continuous.subtype_mk _
  have hp0 : p 0 = 0 := Subtype.ext (map_zero P)
  have hW' : p ⁻¹' W ∈ 𝓝 (0 : V) := hp.continuousAt.preimage_mem_nhds (hp0.symm ▸ hW)
  let S := Metric.closedBall (0 : Fin B.n → ℂ) δ⁻¹
  have hK := (isCompact_closedBall (0 : Fin B.n → ℂ) δ⁻¹).image
    (R.cartanSliceRealDiagonal B).continuous_of_finiteDimensional
  obtain ⟨U, hU, h⟩ := R.exists_nhds_conj_exp_of_compact P hK hW'
  refine ⟨U, hU, ?_⟩
  intro g hfix hsep u hu
  let z := R.cartanSliceAdjointEigenvalue B g
  let a : Fin B.n → ℂ := fun i => if realWeight B.w X₀ i = 0 then 0 else z i / (1 - z i)
  have ha (i : Fin B.n) : ‖a i‖ ≤ δ⁻¹ ∧ (a i + 1 - R.cartanProjectionCoeff B i) * z i = a i := by
    by_cases hi : realWeight B.w X₀ i = 0
    · simp [a, cartanProjectionCoeff, hi, hδ.le]
    · simpa [a, cartanProjectionCoeff, hi, z] using
        diagonal_bound hδ (R.cartanSlice_separation B h𝔱 hfix hsep i hi)
  have haS : a ∈ S := by
    unfold S
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (ha i).1
  obtain ⟨x, hx, k, hk⟩ := h g ⟨_, ⟨a, haS, rfl⟩,
    R.diagonal_equation B h𝔱 hfix a (fun i => (ha i).2)⟩ u hu
  exact ⟨p x, hx, k, hk⟩

end Langlands.RealReductive.RealReductiveGroup
