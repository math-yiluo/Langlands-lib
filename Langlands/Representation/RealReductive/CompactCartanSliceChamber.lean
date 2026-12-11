import Langlands.Representation.RealReductive.CompactCartanSliceCentralCharacter
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesConjugation

/-! # Chamber independence and Weyl invariance of the compact Cartan central character -/

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct BigOperators

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

local notation "H" => R.cartanSliceSubalgebra 𝔱

private def cartanSliceForms : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℂ] (H →ₗ[ℂ] ℂ) :=
  (LinearMap.lcomp ℂ ℂ (R.cartanSliceEquiv 𝔱).symm.toLinearEquiv.toLinearMap).comp
    (LinearMap.liftBaseChangeEquiv ℂ).toLinearMap

variable {R} in
/-- Regard the basis of the complexified Cartan slice as a Cartan weight basis,
with weights obtained by complexifying its real root labels. -/
def CompactCartanSliceBasis.toWeightBasis {X₀ : 𝔱}
    (B : R.CompactCartanSliceBasis 𝔱 X₀) : WeightBasis H where
  n := B.basis.n
  b := B.basis.b
  w := fun i => R.cartanSliceForm 𝔱 (B.label i)
  mem := fun i => (B.weight_eq i) ▸ B.basis.mem i
  line := fun i j hi hij => B.basis.line i j (by rwa [B.weight_eq]) (by
    rw [B.weight_eq i, B.weight_eq j, hij])

set_option maxHeartbeats 600000 in
private theorem toWeightBasis_rho {X₀ : 𝔱} (B : R.CompactCartanSliceBasis 𝔱 X₀)
    (X₁ : 𝔱) (h𝔱 : R.IsCompactCartan 𝔱) :
    B.toWeightBasis.rho (R.cartanSliceChamber 𝔱 X₁) =
      R.cartanSliceForm 𝔱 (rho (R.positiveRootsOf 𝔱 X₁)) := by
  classical
  let Δ := R.positiveRootsOf 𝔱 X₁
  have hfinite : Δ.Finite := (compactCartanCharacterData R 𝔱 h𝔱).2.2.1.subset
    fun _ h => h.1
  have hre (i : Fin B.basis.n) :
      (B.toWeightBasis.w i (R.cartanSliceChamber 𝔱 X₁)).re = (B.label i X₁).im := by
    change (R.cartanSliceForm 𝔱 (B.label i) (R.cartanSliceChamber 𝔱 X₁)).re = _
    simp [cartanSliceChamber, R.complexCartanForm_one, Complex.mul_re]
  have hpos (i : Fin B.basis.n) : 0 < (B.label i X₁).im ↔ B.label i ∈ Δ := by
    refine ⟨fun hi => ⟨B.isRoot_label i (fun hz => ?_), hi⟩, fun h => h.2⟩
    simp [hz] at hi
  let S : Finset (Fin B.basis.n) := Finset.univ.filter
    (fun i => 0 < (B.toWeightBasis.w i (R.cartanSliceChamber 𝔱 X₁)).re)
  have hmem {i} : i ∈ S ↔ B.label i ∈ Δ := by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, hre, hpos]
  have hsum : ∑ i ∈ S, B.label i = ∑ α ∈ hfinite.toFinset, α := by
    refine Finset.sum_nbij B.label (fun i hi => ?_) (fun i hi j _ hij => ?_)
      (fun α hα => ?_) (fun _ _ => rfl)
    · exact hfinite.mem_toFinset.mpr (hmem.mp hi)
    · exact B.toWeightBasis.line i j
        (B.toWeightBasis.ne_zero_of_re_ne_zero (a := i) (X := R.cartanSliceChamber 𝔱 X₁)
          (ne_of_gt ((hre i).symm ▸ (hmem.mp hi).2)))
        (congrArg (R.cartanSliceForm 𝔱) hij)
    · have hα' : α ∈ Δ := hfinite.mem_toFinset.mp hα
      obtain ⟨i, hi⟩ := B.exists_label α hα'.1
      exact ⟨i, hmem.mpr (hi.symm ▸ hα'), hi⟩
  change (2 : ℂ)⁻¹ • ∑ i ∈ S, R.cartanSliceForms (B.label i) =
    R.cartanSliceForms ((2 : ℂ)⁻¹ • ∑ᶠ α ∈ Δ, α)
  rw [map_smul, finsum_mem_eq_finite_toFinset_sum _ hfinite, ← hsum, map_sum]

set_option maxHeartbeats 600000 in
/-- The shift by the half sum of positive roots makes the compact Cartan
central character independent of the positive system. -/
theorem compactCartanCentralCharacter_eq_of_positiveSystems (h𝔱 : R.IsCompactCartan 𝔱)
    {Δ Δ' : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hΔ' : R.IsPositiveSystem 𝔱 Δ') (ν : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanCentralCharacter h𝔱 hΔ ν =
      R.compactCartanCentralCharacter h𝔱 hΔ' ν := by
  have ⟨X₀, hX₀, hΔ₀⟩ := hΔ
  have ⟨X₁, hX₁, hΔ₁⟩ := hΔ'
  obtain ⟨B₀⟩ := R.nonempty_compactCartanSliceBasis 𝔱 h𝔱 X₀ hX₀
  obtain ⟨B₁⟩ := R.nonempty_compactCartanSliceBasis 𝔱 h𝔱 X₁ hX₁
  apply AlgHom.ext
  intro z
  rw [← R.highestWeightVermaCentralCharacter_cartanSlice h𝔱 hΔ hΔ₀ B₀ ν z,
    ← R.highestWeightVermaCentralCharacter_cartanSlice h𝔱 hΔ' hΔ₁ B₁ ν z]
  have h := B₀.toWeightBasis.highestWeightVermaCentralCharacter_shift_eq
    (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱.1) B₀.isRealRegular B₁.isRealRegular
    (R.cartanSliceForm 𝔱 ν) (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)
  rw [R.toWeightBasis_rho B₀ X₀ h𝔱, R.toWeightBasis_rho B₀ X₁ h𝔱] at h
  rw [hΔ₀, hΔ₁]
  simpa only [cartanSliceVermaCentralCharacter,
    show ∀ x y : 𝔱 →ₗ[ℝ] ℂ, R.cartanSliceForm 𝔱 (x - y) =
      R.cartanSliceForm 𝔱 x - R.cartanSliceForm 𝔱 y from
    fun x y => map_sub R.cartanSliceForms x y] using h

/-- In an inner-type group a Cartan normalizer element preserves the central
character of a compact Cartan parameter. -/
theorem compactCartanCentralCharacter_cartanConjForms (hR : R.IsInnerType)
    (h𝔱 : R.IsCompactCartan 𝔱) {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {n : G} (hn : R.conjSubalgebra n 𝔱 = 𝔱) (ν : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanCentralCharacter h𝔱 hΔ (R.cartanConjForms hn ν) =
      R.compactCartanCentralCharacter h𝔱 hΔ ν := by
  have hΔ' := R.isPositiveSystem_cartanConjForms hn hΔ
  rw [R.compactCartanCentralCharacter_eq_of_positiveSystems h𝔱 hΔ hΔ']
  have h := R.isInfinitesimalCharacterOfParameter_cartanConj hn hR h𝔱 h𝔱
    (R.isInfinitesimalCharacterOfParameter_compactCartanCentralCharacter h𝔱 hΔ ν)
  have he := (R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter
    h𝔱 hΔ' (R.cartanConjForms hn ν) _).mp h
  exact AlgHom.ext fun z => (congrFun he z).symm

end Langlands.RealReductive.RealReductiveGroup
