import Langlands.Global.LocalLatticeTraceHaar
import Mathlib.LinearAlgebra.Basis.Prod

/-! # Products of local Gram-normalized measures -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Module Set
open scoped ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Global.RationalLattice

variable (v : FinitePlace ℚ)

local notation "K" => FiniteCompletion ℚ v

section LocalGramHaar

variable {W : Type*} [AddCommGroup W] [Module (FiniteCompletion ℚ v) W]
  [TopologicalSpace W] [IsModuleTopology (FiniteCompletion ℚ v) W]
  [MeasurableSpace W] [BorelSpace W] [Module.Finite (FiniteCompletion ℚ v) W]

/-- Additive Haar with the specified nondegenerate Gram normalization. -/
def localGramHaar (D : LinearMap.BilinForm K W) (hD : D.Nondegenerate) : Measure W :=
  (exists_addHaar_localGramNormalization v D hD).choose

theorem localGramHaar_spec (D : LinearMap.BilinForm K W) (hD : D.Nondegenerate) :
    (localGramHaar v D hD).IsAddHaarMeasure ∧
      HasLocalGramHaarNormalization v D (localGramHaar v D hD) :=
  (exists_addHaar_localGramNormalization v D hD).choose_spec

end LocalGramHaar

section Product

variable {W₁ W₂ W : Type*} [AddCommGroup W₁] [AddCommGroup W₂] [AddCommGroup W]
  [Module (FiniteCompletion ℚ v) W₁] [Module (FiniteCompletion ℚ v) W₂]
  [Module (FiniteCompletion ℚ v) W]

/-- The coordinate lattice for joined bases is the product of the two coordinate lattices. -/
theorem preimage_localCoordinateLattice_prod {d₁ d₂ : ℕ}
    (b₁ : Basis (Fin d₁) K W₁) (b₂ : Basis (Fin d₂) K W₂) (e : (W₁ × W₂) ≃ₗ[K] W) :
    e ⁻¹' localCoordinateLattice v (((b₁.prod b₂).map e).reindex finSumFinEquiv) =
      localCoordinateLattice v b₁ ×ˢ localCoordinateLattice v b₂ := by
  ext x
  constructor
  · intro hx
    change (∀ i, (((b₁.prod b₂).map e).reindex finSumFinEquiv).repr (e x) i ∈ _) at hx
    exact ⟨fun i => by simpa using hx (finSumFinEquiv (.inl i)),
      fun i => by simpa using hx (finSumFinEquiv (.inr i))⟩
  · rintro ⟨hx₁, hx₂⟩ i
    obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j => simpa using hx₁ j
    | inr j => simpa using hx₂ j

variable [TopologicalSpace W₁] [TopologicalSpace W₂] [TopologicalSpace W]
  [IsModuleTopology (FiniteCompletion ℚ v) W₁] [IsModuleTopology (FiniteCompletion ℚ v) W₂]
  [IsModuleTopology (FiniteCompletion ℚ v) W]
  [MeasurableSpace W₁] [MeasurableSpace W₂] [MeasurableSpace W]
  [BorelSpace W₁] [BorelSpace W₂] [BorelSpace W]

/-- A factorization of the Gram determinant in the joined basis gives the product
of the two normalizing Haar measures in the same coordinates. -/
theorem eq_map_prod_of_localGramNormalizations {d₁ d₂ : ℕ}
    (b₁ : Basis (Fin d₁) K W₁) (b₂ : Basis (Fin d₂) K W₂) (e : (W₁ × W₂) ≃ₗ[K] W)
    {D₁ : LinearMap.BilinForm K W₁} {D₂ : LinearMap.BilinForm K W₂}
    {D : LinearMap.BilinForm K W}
    (hdet : (D.toMatrix (((b₁.prod b₂).map e).reindex finSumFinEquiv)).det =
      (D₁.toMatrix b₁).det * (D₂.toMatrix b₂).det)
    {μ₁ : Measure W₁} {μ₂ : Measure W₂} {μ : Measure W}
    [μ₁.IsAddHaarMeasure] [μ₂.IsAddHaarMeasure] [μ.IsAddHaarMeasure]
    (h₁ : HasLocalGramHaarNormalization v D₁ μ₁) (h₂ : HasLocalGramHaarNormalization v D₂ μ₂)
    (h : HasLocalGramHaarNormalization v D μ) :
    μ = (μ₁.prod μ₂).map e := by
  let b := ((b₁.prod b₂).map e).reindex finSumFinEquiv
  let : IsTopologicalAddGroup W₁ := IsModuleTopology.isTopologicalAddGroup K W₁
  let : IsTopologicalAddGroup W₂ := IsModuleTopology.isTopologicalAddGroup K W₂
  let : IsTopologicalAddGroup W := IsModuleTopology.isTopologicalAddGroup K W
  let eB : W ≃ₜ (Fin (d₁ + d₂) → K) :=
    { toEquiv := b.equivFun.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  let eB₂ : W₂ ≃ₜ (Fin d₂ → K) :=
    { toEquiv := b₂.equivFun.toEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b₂.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b₂.equivFun.symm.toLinearMap }
  let : SecondCountableTopology K := finiteCompletion_secondCountableTopology ℚ v
  let : LocallyCompactSpace K := placeCompletion.locallyCompactSpace ℚ (.inr v)
  let : SecondCountableTopology W₂ := eB₂.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace W₂ := eB₂.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology W := eB.isEmbedding.secondCountableTopology
  let : LocallyCompactSpace W := eB.isClosedEmbedding.locallyCompactSpace
  let e' : (W₁ × W₂) ≃ₜ+ W :=
    { toAddEquiv := e.toAddEquiv
      continuous_toFun := IsModuleTopology.continuous_of_linearMap e.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap }
  let ν := (μ₁.prod μ₂).map e'
  let : ν.IsAddHaarMeasure := e'.isAddHaarMeasure_map _
  let L := localCoordinateLattice v b
  obtain ⟨hLc, hLo⟩ := isCompact_isOpen_localCoordinateLattice v b
  have hmass : ν L = μ L := by
    have hmeas : Measurable e' := e'.continuous.measurable
    change (μ₁.prod μ₂).map e' (localCoordinateLattice v b) =
      μ (localCoordinateLattice v b)
    rw [map_apply hmeas hLo.measurableSet,
      show e' ⁻¹' localCoordinateLattice v b = _ from
        preimage_localCoordinateLattice_prod v b₁ b₂ e,
      prod_prod, h₁ d₁ b₁, h₂ d₂ b₂, h (d₁ + d₂) b]
    change _ = ENNReal.ofReal (Real.sqrt
      ‖(D.toMatrix (((b₁.prod b₂).map e).reindex finSumFinEquiv)).det‖)
    rw [hdet, norm_mul, Real.sqrt_mul (norm_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  let c := addHaarScalarFactor μ ν
  have hs : μ = c • ν := isAddLeftInvariant_eq_smul μ ν
  have hL0 : ν L ≠ 0 := hLo.measure_ne_zero _ ⟨0, by simp [localCoordinateLattice]⟩
  have hc : (c : ℝ≥0∞) = 1 := (ENNReal.mul_left_inj hL0 hLc.measure_lt_top.ne).mp <| calc
    (c : ℝ≥0∞) * ν L = (c • ν) L := (Measure.nnreal_smul_coe_apply _ _ _).symm
    _ = μ L := by rw [← hs]
    _ = 1 * ν L := by rw [← hmass, one_mul]
  have hc' : c = 1 := ENNReal.coe_injective (hc.trans ENNReal.coe_one.symm)
  rw [hs, hc', one_smul]
  rfl

end Product

end Langlands.Global.RationalLattice
