import Langlands.Representation.RealReductive.CartanCorootZeroLieAlgebra
import Langlands.Representation.RealReductive.CartanRootMultiplicity

/-! # The real plane of a compact imaginary root -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Two real vectors in the compact Lie algebra describing an imaginary root plane.
The Cartan rotates the plane and the bracket points along the trace dual of the root. -/
def IsCompactCartanRootPlane (α : h →ₗ[ℝ] ℂ) (X Y : R.lieAlgebra) : Prop :=
  X ∈ R.realKAlgebra ∧ Y ∈ R.realKAlgebra ∧ X ≠ 0 ∧
    (∀ Z : h, ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
      ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X) ∧
    ⁅X, Y⁆ = R.lieAlgebraTraceForm X X • (R.corootVector h α : R.lieAlgebra)

private theorem complexLieAlgebraCoefficient_mem_realKAlgebra (f : ℂ →ₗ[ℝ] ℝ)
    {E : R.complexLieAlgebra} (hE : E ∈ R.kAlgebra) :
    R.complexLieAlgebraCoefficient f E ∈ R.realKAlgebra := by
  obtain ⟨T, rfl⟩ := hE
  induction T using TensorProduct.inductionOn with
  | tmul z X =>
    rw [LinearMap.baseChange_tmul, complexLieAlgebraCoefficient_tmul]
    exact R.realKAlgebra.smul_mem (f z) X.property
  | add T U hT hU => simpa only [map_add] using R.realKAlgebra.add_mem hT hU

private theorem exists_im_ne_zero {α : h →ₗ[ℝ] ℂ}
    (hα : R.IsImaginaryCartanRoot h α) :
    ∃ Z : h, (α Z).im ≠ 0 := by
  by_contra! he
  apply hα.1.1
  ext Z
  exact Complex.ext (hα.2 Z) (he Z)

private theorem compactCartanRootPlane_bracket
    (hh : R.IsCartanSubalgebra h) (α : h →ₗ[ℝ] ℂ) {X Y : R.lieAlgebra}
    (hLie : ∀ Z : h, ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
      ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X) :
    ⁅X, Y⁆ = R.lieAlgebraTraceForm X X • (R.corootVector h α : R.lieAlgebra) := by
  have hK : ⁅X, Y⁆ ∈ h := by
    rw [← hh.self_normalizing]
    apply (h.mem_normalizer_iff _).mpr
    intro Z hZ
    have hZ' := hLie ⟨Z, hZ⟩
    have hcomm : ⁅Z, ⁅X, Y⁆⁆ = 0 := by
      rw [leibniz_lie, hZ'.1, hZ'.2, smul_lie, lie_smul, lie_self, lie_self, smul_zero,
        smul_zero, add_zero]
    rw [← lie_skew, hcomm, neg_zero]
    exact h.zero_mem
  let H := R.corootVector h α
  let s := R.lieAlgebraTraceForm X X
  have hH : R.IsCorootVector h α H :=
    R.isCorootVector_corootVector h (R.existsUnique_isCorootVector hh α).exists
  have hDiff : ⁅X, Y⁆ - s • (H : R.lieAlgebra) ∈ h :=
    h.sub_mem hK (h.smul_mem s H.property)
  apply sub_eq_zero.mp (R.eq_zero_of_cartanTraceForm_eq_zero hh hDiff ?_)
  intro Z hZ
  have hOpp : ⁅Y, Z⁆ = -((α ⟨Z, hZ⟩).im • X) := by
    rw [← lie_skew, (hLie ⟨Z, hZ⟩).2]
  have hTrace := R.lieAlgebraTraceForm_lie_left Y X Z
  rw [← lie_skew, hOpp, map_neg, LinearMap.neg_apply, map_neg, neg_neg, map_smul,
    smul_eq_mul] at hTrace
  have hTraceH : R.lieAlgebraTraceForm (H : R.lieAlgebra) Z = -(α ⟨Z, hZ⟩).im := by
    rw [R.lieAlgebraTraceForm_apply, regularTrace_apply]
    exact neg_eq_iff_eq_neg.mp (hH ⟨Z, hZ⟩)
  change R.lieAlgebraTraceForm (⁅X, Y⁆ - s • (H : R.lieAlgebra)) Z = 0
  rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, hTraceH]
  dsimp only [s]
  linarith

/-- Real and imaginary parts of a nonzero compact imaginary root vector form a root plane. -/
theorem exists_isCompactCartanRootPlane (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α) (hαk : R.IsCompactRoot h α) :
    ∃ X Y : R.lieAlgebra, R.IsCompactCartanRootPlane α X Y ∧
      (1 : ℂ) ⊗ₜ[ℝ] X + Complex.I ⊗ₜ[ℝ] Y ∈ R.cartanRootSpace h α := by
  obtain ⟨E, hE, hE0⟩ := (Submodule.ne_bot_iff _).mp hα.1.2
  have hk : E ∈ R.kAlgebra := hαk.2 hE
  obtain ⟨X, Y, hXY⟩ := R.exists_eq_one_tmul_add_I_tmul E
  have hX : X ∈ R.realKAlgebra := by
    have h := R.complexLieAlgebraCoefficient_mem_realKAlgebra Complex.reLm hk
    simpa [hXY] using h
  have hY : Y ∈ R.realKAlgebra := by
    have h := R.complexLieAlgebraCoefficient_mem_realKAlgebra Complex.imLm hk
    simpa [hXY] using h
  have hLie (Z : h) : ⁅(Z : R.lieAlgebra), X⁆ = -(α Z).im • Y ∧
      ⁅(Z : R.lieAlgebra), Y⁆ = (α Z).im • X := by
    let Zc : R.complexLieAlgebra := (1 : ℂ) ⊗ₜ[ℝ] (Z : R.lieAlgebra)
    have hEig := (R.mem_cartanRootSpace h).mp hE Z
    change ⁅Zc, E⁆ = _ at hEig
    rw [hXY, lie_add Zc, LieAlgebra.ExtendScalars.bracket_tmul,
      LieAlgebra.ExtendScalars.bracket_tmul, one_mul, one_mul,
      smul_add, TensorProduct.smul_tmul', TensorProduct.smul_tmul'] at hEig
    simp only [smul_eq_mul, mul_one] at hEig
    constructor
    · simpa [Complex.mul_re, hα.2 Z, neg_smul] using
        congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hEig
    · simpa [Complex.mul_im, hα.2 Z] using
        congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hEig
  obtain ⟨Z, hZ⟩ := R.exists_im_ne_zero hα
  have hX0 : X ≠ 0 := by
    intro hX0
    have hYZ := (hLie Z).1
    rw [hX0, lie_zero, eq_comm, smul_eq_zero] at hYZ
    have hY0 := hYZ.resolve_left (neg_ne_zero.mpr hZ)
    apply hE0
    simp [hXY, hX0, hY0]
  exact ⟨X, Y, ⟨hX, hY, hX0, hLie, R.compactCartanRootPlane_bracket hh α hLie⟩, hXY ▸ hE⟩

end Langlands.RealReductive.RealReductiveGroup
