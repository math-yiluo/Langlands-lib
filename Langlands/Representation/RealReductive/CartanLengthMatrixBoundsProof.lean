import Langlands.Representation.RealReductive.CartanLengthMatrixBoundsStatement
import Langlands.Representation.RealReductive.CartanLengthTranslation
import Langlands.Representation.RealReductive.CartanLengthMulComparison
import Langlands.Representation.RealReductive.SphericalXiDiscriminant

open Module Langlands.LinearLieGroup Langlands.RealReductive.AdjointEnd
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

namespace MatrixGrowth

private lemma continuous_adjoint : Continuous (fun g : G => (R.complexAdjointUnits g).val) := by
  let a := finBasis ℝ R.lieAlgebra
  let b := a.baseChange ℂ
  let e := LinearMap.toMatrix b b
  have he : Continuous (fun g : G => e (R.complexAdjointUnits g).val) := by
    apply continuous_matrix
    intro i j
    change Continuous (fun g : G => LinearMap.toMatrix (a.baseChange ℂ) (a.baseChange ℂ)
      ((R.adjoint g).toLinearMap.baseChange ℂ) i j)
    simp only [LinearMap.toMatrix_apply, Basis.baseChange_apply, LinearMap.baseChange_tmul,
      Basis.baseChange_repr_tmul, ← Algebra.algebraMap_eq_smul_one]
    exact R.continuous_apply_adjoint (Complex.ofRealCLM.toLinearMap.comp (a.coord i)) (a j)
  have hc : Continuous (⇑e.symm) := e.symm.toLinearMap.continuous_of_finiteDimensional
  simpa only [Function.comp_def, LinearEquiv.symm_apply_apply] using hc.comp he

private lemma scale (X : R.pSpace) {t : ℝ} (ht : 0 ≤ t) :
    R.cartanLength (R.exp (t • (X : R.lieAlgebra))) =
      t * R.cartanLength (R.exp (X : R.lieAlgebra)) := by
  change R.cartanLength (R.exp ((t • X : R.pSpace) : R.lieAlgebra)) = _
  rw [R.cartanLength_exp_eq_sqrt_traceForm, R.cartanLength_exp_eq_sqrt_traceForm]
  simp only [SetLike.val_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [show t * (t * involutionTraceForm R.dagger (X : R.lieAlgebra) (X : R.lieAlgebra)) / 2 =
    (t * t) * (involutionTraceForm R.dagger (X : R.lieAlgebra) (X : R.lieAlgebra) / 2) by ring,
    Real.sqrt_mul (mul_nonneg ht ht), Real.sqrt_mul_self ht]

private lemma compact_factors (d : R.IwasawaCoordinates) :
    ∃ S : Set R.zeroGroup, IsCompact S ∧ ∀ (n : ℕ) (g : R.zeroGroup),
      R.cartanLength (g : G) < n + 1 → ∃ k ∈ S, ∃ x ∈ S, ∃ l ∈ S, g = k * x ^ (n+1) * l := by
  let S : Set R.zeroGroup := {x | R.cartanLength (x : G) ≤ 1} ∪
    {x | (x : G) ∈ R.maximalCompact}
  have hS : IsCompact S :=
    (R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage
      (R.isCompact_cartanLength_sublevel 1)).union
    (R.isClosed_zeroGroup.isClosedEmbedding_subtypeVal.isCompact_preimage R.isCompact_maximalCompact)
  refine ⟨S, hS, fun n g hg => ?_⟩
  obtain ⟨m, b, α, hp, hr, _⟩ := d.positiveRootBasis
  obtain ⟨H, hH, _, k, l, he⟩ := d.positiveCartanChamber b α hp hr g
  let X : R.pSpace := ⟨H, d.isMaximalAbelian.prop.1 H.property⟩
  rw [he, R.cartanLength_mul_exp_mul k l X] at hg
  let t := ((n : ℝ) + 1)⁻¹
  let x : R.zeroGroup := ⟨R.exp (t • (H : R.lieAlgebra)),
    (R.mem_lieZeroGroup_iff_exp _).mp (R.lieZeroGroup.smul_mem t hH)⟩
  refine ⟨⟨k, R.maximalCompact_le_zeroGroup k.property⟩, Or.inr k.property, x, Or.inl ?_,
    ⟨l, R.maximalCompact_le_zeroGroup l.property⟩, Or.inr l.property, ?_⟩
  · change R.cartanLength (R.exp (t • (X : R.lieAlgebra))) ≤ 1
    rw [scale R X (show 0 ≤ t by unfold t; positivity)]
    exact (inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr (by simpa using hg.le)
  · have hx : (x : G) ^ (n+1) = R.exp (H : R.lieAlgebra) := by
      apply R.toUnits_injective
      apply Units.ext
      let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
      change (R.toUnits ((R.exp (t • (H : R.lieAlgebra))) ^ (n+1))).val = _
      rw [map_pow, Units.val_pow_eq_pow_val, R.coe_toUnits_exp, R.coe_toUnits_exp,
        ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, SetLike.val_smul, smul_smul]
      simp [t, mul_inv_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)]
    apply Subtype.ext
    simpa only [Subgroup.coe_mul, Subgroup.coe_pow, hx] using he

private lemma growth (d : R.IwasawaCoordinates) {E : Type u} [NormedRing E]
    (ρ : R.zeroGroup →* E) (hc : Continuous ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ) (g : R.zeroGroup), R.cartanLength (g : G) < n + 1 →
      ‖ρ g‖ ≤ Real.exp (B * (n + 1 : ℝ)) := by
  obtain ⟨S, hS, hf⟩ := compact_factors R d
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  let D := max C 0
  have hd : 0 ≤ D := le_max_right _ _
  have hb (x) (hx : x ∈ S) : ‖ρ x‖ ≤ Real.exp D :=
    (hC x hx).trans ((le_max_left C 0).trans ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp D)))
  refine ⟨3 * D, by positivity, fun n g hg => ?_⟩
  obtain ⟨k, hk, x, hx, l, hl, rfl⟩ := hf n g hg
  rw [map_mul, map_mul, map_pow]
  calc
    _ ≤ ‖ρ k * ρ x ^ (n+1)‖ * ‖ρ l‖ := norm_mul_le _ _
    _ ≤ (‖ρ k‖ * ‖ρ x ^ (n+1)‖) * ‖ρ l‖ := by gcongr; apply norm_mul_le
    _ ≤ (Real.exp D * (Real.exp D) ^ (n+1)) * Real.exp D := by
      gcongr
      · exact hb k hk
      · exact (norm_pow_le' _ (Nat.succ_pos n)).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hb x hx) _)
      · exact hb l hl
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      nlinarith [mul_nonneg hd (Nat.cast_nonneg (α := ℝ) n)]

end MatrixGrowth

open MatrixGrowth

set_option maxHeartbeats 600000 in
theorem cartanLengthMatrixBounds : CartanLengthMatrixBoundsStatement R := by
  intro h d
  let R₀ := R.zeroReductive h
  let ρ := ((Units.coeHom A).comp (R.toUnits.comp R.zeroGroup.subtype)).prod
    ((Units.coeHom _).comp R₀.complexAdjointUnits)
  have hc : Continuous ρ :=
    (Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_subtype_val)).prodMk
      (continuous_adjoint R₀)
  obtain ⟨B, hB, hb⟩ := growth R d ρ hc
  refine ⟨B, hB, fun n g hg => ?_⟩
  have h₁ := hb n g hg
  have h₂ := hb n g⁻¹ (by rw [Subgroup.coe_inv, R.cartanLength_inv]; exact hg)
  simp only [Prod.norm_def, max_le_iff, ρ, MonoidHom.prod_apply, MonoidHom.comp_apply,
    Units.coeHom_apply, Subgroup.coe_subtype, map_inv] at h₁ h₂
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

end Langlands.RealReductive
