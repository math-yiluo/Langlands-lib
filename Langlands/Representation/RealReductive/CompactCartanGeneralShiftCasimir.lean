import Langlands.Representation.RealReductive.CompactCartanTranslationNonzero

/-! # The trace Casimir on bottom tensors for an arbitrary imaginary shift -/

noncomputable section

open scoped TensorProduct
open LieModule Langlands.Algebra.HarishChandra

set_option autoImplicit false

universe u v w s

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  {V : Type w} [AddCommGroup V] [Module ℂ V] {F : Type s} [AddCommGroup F] [Module ℂ F]

local notation "L" => R.complexLieAlgebra

open private rho_neg_image rho_isImaginary compactRho_isImaginary from
  Langlands.Representation.RealReductive.CompactCartanShiftCasimir

variable {μ : 𝔱 →ₗ[ℝ] ℂ}

/-- On a lowest weight vector of weight `-μ`, the noncompact Casimir has
scalar `2⟨ρ - ρ_K, μ⟩`. -/
theorem traceCasimirNoncompactAction_apply_of_shift_bottom
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hμ : ∀ X, (μ X).re = 0)
    (d : L →ₗ⁅ℂ⁆ Module.End ℂ F) {f : F}
    (hfw : f ∈ R.compactCartanWeightSpace d (-μ))
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), d Y f = 0) :
    R.traceCasimirNoncompactAction d f =
      ((2 * R.rootPairing 𝔱 (rho Δ - rho (R.compactPositiveRoots Δ)) μ : ℝ) : ℂ) • f := by
  let Δ' : Set (𝔱 →ₗ[ℝ] ℂ) := Neg.neg '' Δ
  let r := rho Δ
  let k := rho (R.compactPositiveRoots Δ)
  let η := -μ
  let lam' := η + rho Δ'
  have hΔ' : R.IsPositiveSystem 𝔱 Δ' := R.isPositiveSystem_neg_image h𝔱 hΔ
  have hr' : rho Δ' = -r := rho_neg_image R Δ
  have hk' : rho (R.compactPositiveRoots Δ') = -k := by
    rw [R.compactPositiveRoots_neg_image h𝔱, rho_neg_image R]
  have hr := rho_isImaginary R h𝔱 hΔ
  have hη (X : 𝔱) : (η X).re = 0 := by
    simp [η, hμ X]
  have hlam' (X : 𝔱) : (lam' X).re = 0 := by
    simp [lam', hr', r, hη X, hr X]
  have hhighest : f ∈ R.compactCartanHighestWeightSpace Δ' d η :=
    R.mem_compactCartanHighestWeightSpace.mpr
      ⟨hfw, by rintro _ ⟨α, hα, rfl⟩; exact hfn α hα⟩
  have hhighestK : f ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ') d η :=
    R.mem_compactCartanHighestWeightSpace.mpr
      ⟨hfw, fun α hα => (R.mem_compactCartanHighestWeightSpace.mp hhighest).2 α hα.1⟩
  have hFull := R.lift_traceCasimir_apply_of_compactCartanHighestWeight h𝔱 hΔ' hlam' d
    (show f ∈ R.compactCartanHighestWeightSpace Δ' d (lam' - rho Δ') by
      simpa only [lam', add_sub_cancel_right] using hhighest)
  have hCompact := R.lift_kAlgebraTraceCasimir_apply_of_highestWeight h𝔱 hΔ' hη d hhighestK
  rw [traceCasimirNoncompactAction, LinearMap.sub_apply, hFull, hCompact, ← sub_smul]
  congr 1
  rw [compactCartanCasimirValue, ← Complex.ofReal_sub]
  congr 1
  simp only [lam', hr', hk', η, r, k]
  simp only [← R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱, two_nsmul, map_add, map_neg,
    map_sub, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sub_apply,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 μ (rho Δ)]
  ring

/-- For a lowest compact type at the parameter `lam + μ` and a finite
factor of lowest weight `-μ`, the trace Casimir on the translated
bottom compact highest weight acts by the scalar for `lam`. -/
theorem lift_traceCasimir_apply_of_shift_bottomTensor
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hlam : ∀ X, (lam X).re = 0)
    (hμ : ∀ X, (μ X).re = 0)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (hV : R.HasLowestCompactCartanHighestWeight (R.compactPositiveRoots Δ) Δ
      (R.compactCartanLowestKTypeWeight Δ (lam + μ)) dV)
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-μ) = ℂ ∙ f)
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f)
    (ha : ∀ y : V, UniversalEnvelopingAlgebra.lift ℂ dV
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) y =
        R.compactCartanCasimirValue Δ (lam + μ) • y)
    {x : V ⊗[ℂ] F} (hx₀ : x ≠ 0)
    (hx : x ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF)
      (R.compactCartanLowestKTypeWeight Δ lam)) :
    UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF)
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) x =
      R.compactCartanCasimirValue Δ lam • x := by
  let ν := R.compactCartanLowestKTypeWeight Δ lam
  let ν₀ := R.compactCartanLowestKTypeWeight Δ (lam + μ)
  let η := -μ
  have hνadd : ν₀ + η = ν := by
    dsimp only [ν₀, η, ν, compactCartanLowestKTypeWeight]
    abel
  have hr := rho_isImaginary R h𝔱 hΔ
  have hk := compactRho_isImaginary R h𝔱 hΔ
  have hν₀ (X : 𝔱) : (ν₀ X).re = 0 := by
    simp [ν₀, compactCartanLowestKTypeWeight, two_nsmul, hlam X, hμ X, hr X, hk X]
  have hν (X : 𝔱) : ((ν₀ + η) X).re = 0 := by
    rw [hνadd]
    simp [ν, compactCartanLowestKTypeWeight, two_nsmul, hlam X, hr X, hk X]
  have hfw : f ∈ R.compactCartanWeightSpace dF η := hline ▸ Submodule.mem_span_singleton_self f
  have hb := R.traceCasimirNoncompactAction_apply_of_shift_bottom h𝔱 hΔ hμ dF hfw hfn
  have h := R.lift_traceCasimir_apply_of_bottomTensorHighestWeight h𝔱 dV dF hΔ hV hF hf
    hline hJ hε hJf hν₀ hν ha hb hx₀ (hνadd ▸ hx)
  dsimp only at h
  rw [h, hνadd]
  congr 1
  simp only [compactCartanCasimirValue, ← Complex.ofReal_sub, ← Complex.ofReal_add]
  congr 1
  simp only [ν, compactCartanLowestKTypeWeight,
    ← R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱, two_nsmul, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 μ (rho Δ),
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 μ (rho (R.compactPositiveRoots Δ)),
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho Δ) lam,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho (R.compactPositiveRoots Δ)) lam,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho (R.compactPositiveRoots Δ)) (rho Δ)]
  ring

end Langlands.RealReductive.RealReductiveGroup
