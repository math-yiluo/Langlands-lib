import Langlands.Representation.RealReductive.CompactCartanMinimalTensorCasimir
import Langlands.Representation.RealReductive.CompactCartanGeneralShiftCasimir

/-! # Casimir obstruction to a higher minimum -/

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
local notation "W" => 𝔱 →ₗ[ℝ] ℂ

/-- The expected tensor Casimir when the minimal compact highest weight is
shifted by `β` from the predicted bottom at `lam + μ`. -/
def minimalTensorCasimirValue (Δ : Set W) (lam μ β : W) : ℂ :=
  R.compactCartanCasimirValue Δ lam - ((2 * R.rootPairing 𝔱 μ β : ℝ) : ℂ)

theorem traceCasimir_re_ge_of_positiveRootShiftSpectrum (ht : R.IsCompactCartan 𝔱)
    (hd : R.IsPositiveSystem 𝔱 Δ) {lam : W} (him : ∀ X, (lam X).re = 0)
    (hdom : R.IsDominant 𝔱 Δ lam) (d : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan d v))
    (hs : R.HasPositiveRootShiftSpectrum ht hd lam d) {x : V} (hx : x ≠ 0) {c : ℂ}
    (he : UniversalEnvelopingAlgebra.lift ℂ d
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) x = c • x) :
    (R.compactCartanCasimirValue Δ lam).re ≤ c.re := by
  by_contra! hlt
  have hmem : x ∈ (UniversalEnvelopingAlgebra.lift ℂ d
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L)).maxGenEigenspace c :=
    Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr he)
  rw [maxGenEigenspace_center_eq_iSup d hfin R.traceCasimir c] at hmem
  apply hx
  apply (Submodule.mem_bot ℂ).mp
  suffices h : (⨆ (ψ : R.envelopingCenter → ℂ) (_ : ψ R.traceCasimir = c),
      generalizedEigenspace d ψ) ≤ ⊥ from h hmem
  refine iSup_le fun ψ => iSup_le fun hψ => ?_
  by_cases h : generalizedEigenspace d ψ = ⊥
  · exact h.le
  obtain ⟨a, ha⟩ := exists_algHom_of_generalizedEigenspace_ne_bot d h hfin
  have heq : (a : R.envelopingCenter → ℂ) = ψ := funext ha
  rw [← heq] at h
  obtain ⟨roots, hroots, rfl⟩ := hs a h
  have hsum (X : 𝔱) : ((lam + roots.sum) X).re = 0 := by
    let evalRe : (W) →ₗ[ℝ] ℝ := Complex.reLm ∘ₗ LinearMap.applyₗ X
    suffices evalRe roots.sum = 0 by simpa [evalRe, him]
    rw [map_list_sum]
    apply List.sum_eq_zero
    intro r hr
    obtain ⟨α, hα, rfl⟩ := List.mem_map.mp hr
    exact (compactCartanRootNegation R 𝔱 ht α (hd.isRoot R 𝔱 (hroots α hα))).1 X
  have hc := (ha R.traceCasimir).trans hψ
  have heval := (R.compactCartanCentralCharacter_traceCasimir ht hd hsum).symm.trans hc
  rw [← heval] at hlt
  by_cases hnil : roots = []
  · simp [hnil] at hlt
  have hle := R.rootPairing_self_lt_add_sum_positive ht hd hdom roots hroots hnil
  simp only [compactCartanCasimirValue, Complex.ofReal_re, sub_lt_sub_iff_right] at hlt
  exact (hle.asymm hlt).elim

theorem minimalTensorCasimirValue_lt (ht : R.IsCompactCartan 𝔱) (lam : W)
    (hμ : R.IsStrictlyDominant 𝔱 Δ μ) {roots : List (W)} (hr : ∀ a ∈ roots, a ∈ Δ)
    (hne : roots ≠ []) :
    (R.minimalTensorCasimirValue Δ lam μ roots.sum).re < (R.compactCartanCasimirValue Δ lam).re := by
  rw [minimalTensorCasimirValue, Complex.sub_re, Complex.ofReal_re]
  apply sub_lt_self
  apply mul_pos (by norm_num)
  rw [R.rootPairing_comm ht.2 μ roots.sum, ← R.rootPairingLeft_apply, map_list_sum]
  refine List.sum_pos _ ?_ (by simpa using hne)
  intro t ht'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht'
  rw [R.rootPairingLeft_apply, R.rootPairing_comm ht.2 a μ]
  exact hμ a (hr a ha)

set_option maxHeartbeats 600000 in
theorem lift_traceCasimir_apply_of_minimalShift
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {lam β : W} (hlam : ∀ X, (lam X).re = 0)
    (hμ : ∀ X, (μ X).re = 0) (hβ : ∀ X, (β X).re = 0)
    (dV : L →ₗ⁅ℂ⁆ Module.End ℂ V) (dF : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    {X₀ : 𝔱} (hpos : ∀ α ∈ Δ, 0 < (α X₀).im)
    (hV : R.HasCompactHeightBound (R.compactPositiveRoots Δ) X₀
      (R.compactCartanLowestKTypeWeight Δ (lam + μ) + β) dV)
    (hF : R.HasPositiveRootShiftWeights Δ (-μ) dF) {f : F} (hf : f ≠ 0)
    (hline : R.compactCartanWeightSpace dF (-μ) = ℂ ∙ f)
    (hfn : ∀ α ∈ Δ, ∀ Y ∈ R.rootSpace 𝔱 (-α), dF Y f = 0)
    {J : Module.End ℂ F} {ε : ℂ} (hJ : R.IsCartanInvolutionOn dF J)
    (hε : ε ≠ 0) (hJf : J f = ε • f)
    (ha : ∀ y : V, UniversalEnvelopingAlgebra.lift ℂ dV
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) y =
        R.compactCartanCasimirValue Δ (lam + μ) • y)
    {x : V ⊗[ℂ] F}
    (hx : x ∈ R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (tensorLieAction dV dF)
      (R.compactCartanLowestKTypeWeight Δ lam + β)) :
    UniversalEnvelopingAlgebra.lift ℂ (tensorLieAction dV dF)
      (R.traceCasimir : UniversalEnvelopingAlgebra ℂ L) x =
      R.minimalTensorCasimirValue Δ lam μ β • x := by
  let ν := R.compactCartanLowestKTypeWeight Δ lam + β
  let ν₀ := R.compactCartanLowestKTypeWeight Δ (lam + μ) + β
  let η := -μ
  have hνadd : ν₀ + η = ν := by
    dsimp only [ν₀, η, ν, compactCartanLowestKTypeWeight]
    abel
  have hr := rho_isImaginary R h𝔱 hΔ
  have hk := compactRho_isImaginary R h𝔱 hΔ
  have hν₀ (X : 𝔱) : (ν₀ X).re = 0 := by
    simp [ν₀, compactCartanLowestKTypeWeight, two_nsmul, hlam X, hμ X, hr X, hk X, hβ X]
  have hν (X : 𝔱) : ((ν₀ + η) X).re = 0 := by
    rw [hνadd]
    simp [ν, compactCartanLowestKTypeWeight, two_nsmul, hlam X, hr X, hk X, hβ X]
  have hfw : f ∈ R.compactCartanWeightSpace dF η := hline ▸ Submodule.mem_span_singleton_self f
  have hb := R.traceCasimirNoncompactAction_apply_of_shift_bottom h𝔱 hΔ hμ dF hfw hfn
  have h := R.lift_traceCasimir_apply_of_minimalTensor (ν₀ := ν₀) (η₀ := η) (x := x) h𝔱 dV dF hΔ hpos hV hF hf
    hline hJ hε hJf hν₀ hν ha hb (by rw [hνadd]; exact hx)
  dsimp only at h
  rw [h, hνadd]
  congr 1
  simp only [minimalTensorCasimirValue, compactCartanCasimirValue, ← Complex.ofReal_sub,
    ← Complex.ofReal_add]
  congr 1
  simp only [ν, ν₀, compactCartanLowestKTypeWeight,
    ← R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱, two_nsmul, map_add, map_sub,
    LinearMap.add_apply, LinearMap.sub_apply,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 μ (rho Δ),
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 μ (rho (R.compactPositiveRoots Δ)),
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 μ β,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho Δ) lam,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho (R.compactPositiveRoots Δ)) lam,
    R.compactCartanWeightPairing_comm 𝔱 h𝔱 (rho (R.compactPositiveRoots Δ)) (rho Δ)]
  ring

end Langlands.RealReductive.RealReductiveGroup
