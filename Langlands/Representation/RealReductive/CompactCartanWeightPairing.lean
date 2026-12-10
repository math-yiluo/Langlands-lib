import Langlands.Representation.RealReductive.CartanRootCharacterDuality
import Langlands.Representation.RealReductive.CompactCartanRootNegationProof
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The trace pairing and dominant translations on a compact Cartan -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

private def negCartanTrace : LinearMap.BilinForm ℝ 𝔱 :=
  -(R.lieAlgebraTraceForm.comp 𝔱.incl.toLinearMap 𝔱.incl.toLinearMap)

private theorem negCartanTrace_apply (X Y : 𝔱) :
    negCartanTrace R 𝔱 X Y = -R.lieAlgebraTraceForm (X : R.lieAlgebra) Y :=
  rfl

private theorem negCartanTrace_pos (h𝔱 : R.IsCompactCartan 𝔱) {X : 𝔱} (hX : X ≠ 0) :
    0 < negCartanTrace R 𝔱 X X := by
  have hd : R.daggerLie (X : R.lieAlgebra) = -(X : R.lieAlgebra) :=
    Subtype.ext (R.mem_realKAlgebra.mp (h𝔱.2 X.2))
  have hp := R.lieAlgebraTraceForm_daggerLie_pos (show (X : R.lieAlgebra) ≠ 0 from
    fun h => hX (Subtype.ext h))
  simpa only [hd, map_neg, negCartanTrace_apply] using hp

private theorem negCartanTrace_nondegenerate (h𝔱 : R.IsCompactCartan 𝔱) :
    (negCartanTrace R 𝔱).Nondegenerate := by
  constructor
  · intro X hX
    by_contra hn
    exact (ne_of_gt (negCartanTrace_pos R 𝔱 h𝔱 hn)) (hX X)
  · intro X hX
    by_contra hn
    exact (ne_of_gt (negCartanTrace_pos R 𝔱 h𝔱 hn)) (hX X)

/-- The vector representing the imaginary part of a form under the negative trace pairing. -/
def compactCartanCorootMap (h𝔱 : R.IsCompactCartan 𝔱) : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] 𝔱 :=
  ((negCartanTrace R 𝔱).toDual (negCartanTrace_nondegenerate R 𝔱 h𝔱)).symm.toLinearMap.comp
    (LinearMap.llcomp ℝ 𝔱 ℂ ℝ Complex.imLm)

private theorem negCartanTrace_compactCartanCorootMap (h𝔱 : R.IsCompactCartan 𝔱)
    (α : 𝔱 →ₗ[ℝ] ℂ) (X : 𝔱) :
    negCartanTrace R 𝔱 (R.compactCartanCorootMap 𝔱 h𝔱 α) X = (α X).im := by
  let e := (negCartanTrace R 𝔱).toDual (negCartanTrace_nondegenerate R 𝔱 h𝔱)
  exact LinearMap.congr_fun (e.apply_symm_apply (Complex.imLm.comp α)) X

/-- The trace dual of the imaginary part is the coroot vector used in the root pairing. -/
theorem corootVector_eq_compactCartanCorootMap (h𝔱 : R.IsCompactCartan 𝔱) (α : 𝔱 →ₗ[ℝ] ℂ) :
    R.corootVector 𝔱 α = R.compactCartanCorootMap 𝔱 h𝔱 α := by
  have hC : R.IsCorootVector 𝔱 α (R.compactCartanCorootMap 𝔱 h𝔱 α) := by
    intro X
    change -regularTrace 𝔸
      ((R.compactCartanCorootMap 𝔱 h𝔱 α : 𝔱) * (X : 𝔱) : 𝔸) = (α X).im
    simpa only [negCartanTrace_apply, R.lieAlgebraTraceForm_apply] using
      (negCartanTrace_compactCartanCorootMap R 𝔱 h𝔱 α X)
  have hα := R.isCorootVector_corootVector 𝔱 ⟨_, hC⟩
  apply ((negCartanTrace R 𝔱).toDual (negCartanTrace_nondegenerate R 𝔱 h𝔱)).injective
  ext X
  change negCartanTrace R 𝔱 (R.corootVector 𝔱 α) X =
    negCartanTrace R 𝔱 (R.compactCartanCorootMap 𝔱 h𝔱 α) X
  rw [negCartanTrace_compactCartanCorootMap, negCartanTrace_apply, R.lieAlgebraTraceForm_apply]
  exact hα X

/-- The dual of the negative trace pairing applied to the imaginary parts of two forms. -/
def compactCartanWeightPairing (h𝔱 : R.IsCompactCartan 𝔱) :
    LinearMap.BilinForm ℝ (𝔱 →ₗ[ℝ] ℂ) :=
  (negCartanTrace R 𝔱).comp (R.compactCartanCorootMap 𝔱 h𝔱) (R.compactCartanCorootMap 𝔱 h𝔱)

theorem compactCartanWeightPairing_eq_rootPairing (h𝔱 : R.IsCompactCartan 𝔱)
    (α β : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanWeightPairing 𝔱 h𝔱 α β = R.rootPairing 𝔱 α β := by
  rw [rootPairing, R.corootVector_eq_compactCartanCorootMap 𝔱 h𝔱]
  exact negCartanTrace_compactCartanCorootMap R 𝔱 h𝔱 α _

theorem compactCartanWeightPairing_comm (h𝔱 : R.IsCompactCartan 𝔱) (α β : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanWeightPairing 𝔱 h𝔱 α β = R.compactCartanWeightPairing 𝔱 h𝔱 β α := by
  change negCartanTrace R 𝔱 _ _ = negCartanTrace R 𝔱 _ _
  simp only [negCartanTrace_apply]
  rw [R.lieAlgebraTraceForm_symmetric]

/-- The trace pairing is positive definite on purely imaginary forms. -/
theorem compactCartanWeightPairing_self_pos (h𝔱 : R.IsCompactCartan 𝔱)
    {α : 𝔱 →ₗ[ℝ] ℂ} (hre : ∀ X, (α X).re = 0) (hα : α ≠ 0) :
    0 < R.compactCartanWeightPairing 𝔱 h𝔱 α α := by
  apply negCartanTrace_pos R 𝔱 h𝔱
  intro he
  apply hα
  ext X
  apply Complex.ext (hre X)
  rw [← negCartanTrace_compactCartanCorootMap R 𝔱 h𝔱 α X, he, map_zero, LinearMap.zero_apply]
  rfl

/-- A nonzero nonnegative sum of positive roots strictly increases the squared norm
of a dominant parameter. -/
theorem compactCartanWeightPairing_self_lt_add_positiveRoots (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ) {lam tau : 𝔱 →ₗ[ℝ] ℂ}
    (hlam : R.IsDominant 𝔱 Δ lam) {s : Finset (𝔱 →ₗ[ℝ] ℂ)} (hs : (s : Set _) ⊆ Δ)
    {c : (𝔱 →ₗ[ℝ] ℂ) → ℝ} (hc : ∀ α ∈ s, 0 ≤ c α)
    (htau : tau = ∑ α ∈ s, c α • α) (hne : tau ≠ 0) :
    R.compactCartanWeightPairing 𝔱 h𝔱 lam lam <
      R.compactCartanWeightPairing 𝔱 h𝔱 (lam + tau) (lam + tau) := by
  let P := R.compactCartanWeightPairing 𝔱 h𝔱
  have hcross : 0 ≤ P lam tau := by
    rw [htau, map_sum]
    refine Finset.sum_nonneg fun α hα => ?_
    rw [map_smul, smul_eq_mul]
    exact mul_nonneg (hc α hα)
      ((R.compactCartanWeightPairing_eq_rootPairing 𝔱 h𝔱 lam α).symm ▸ hlam α (hs hα))
  have hre : ∀ X, (tau X).re = 0 := by
    intro X
    rw [htau, LinearMap.sum_apply]
    change Complex.reLm (∑ α ∈ s, (c α • α) X) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun α hα => ?_
    rw [LinearMap.smul_apply, map_smul]
    change c α • (α X).re = 0
    rw [(compactCartanRootNegation R 𝔱 h𝔱 α
      (IsPositiveSystem.isRoot R 𝔱 hΔ (hs hα))).1 X, smul_zero]
  have hpos : 0 < P tau tau := R.compactCartanWeightPairing_self_pos 𝔱 h𝔱 hre hne
  have hsymmetric : P tau lam = P lam tau := R.compactCartanWeightPairing_comm 𝔱 h𝔱 tau lam
  change P lam lam < P (lam + tau) (lam + tau)
  simp only [map_add, LinearMap.add_apply, hsymmetric]
  linarith

end Langlands.RealReductive.RealReductiveGroup
