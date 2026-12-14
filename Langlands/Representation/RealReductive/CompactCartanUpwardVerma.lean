import Langlands.Representation.RealReductive.CompactCartanUpwardWeightBound
import Langlands.Representation.RealReductive.CompactCartanWeightBasis
import Langlands.Representation.RealReductive.CompactCartanLowestVerma
import Langlands.Representation.RealReductive.HighestWeightVermaTensorSplitting

/-! # Upward translation of the lowest-weight Verma module -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Langlands.Algebra.HarishChandra Langlands.Archimedean LieModule
open private rho_neg_image from Langlands.Representation.RealReductive.CompactCartanShiftCasimir

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

local notation "L" => R.complexLieAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "W" => 𝔱 →ₗ[ℝ] ℂ

/-- The generating weight in the complex Cartan of the opposite chamber. -/
abbrev compactCartanLowestVermaForm (Δ : Set W) (lam : W) : H →ₗ[ℂ] ℂ :=
  R.complexCartanForm (lam + rho Δ)

theorem compactCartanLowestVermaForm_add (Δ : Set W) (lam μ : W) :
    R.compactCartanLowestVermaForm Δ (lam + μ) =
      R.compactCartanLowestVermaForm Δ lam + R.complexCartanForm μ := by
  apply R.complexCartan_ext
  intro X
  simp only [compactCartanLowestVermaForm, LinearMap.add_apply, R.complexCartanForm_one]
  abel

set_option maxHeartbeats 800000 in
/-- In a finite cyclic highest-weight tensor factor, the highest line
selects a Verma summand which is cut out by a central element. -/
theorem hasCentralLieSplitting_compactCartanLowestVerma_tensor
    (hI : R.IsInnerType) (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀) (hΔX₀ : Δ = R.positiveRootsOf 𝔱 X₀)
    {lam μ : W} (hlam : ∀ X, (lam X).re = 0) (hpos : Δ = R.positiveRootsOfForm 𝔱 lam)
    (hμ : ∀ X, (μ X).re = 0)
    {F : Type w} [AddCommGroup F] [Module ℂ F] [FiniteDimensional ℂ F]
    {dF : L →ₗ⁅ℂ⁆ Module.End ℂ F} {f : F} (hf : R.IsCyclicFullHighestWeightVector Δ dF μ f) :
    HasCentralLieSplitting (tensorLieAction (R.compactCartanLowestVermaAction Δ X₀ lam) dF)
      (R.compactCartanLowestVermaAction Δ X₀ (lam + μ))
      (R.compactCartanCentralCharacter h𝔱 hΔ (lam + μ)) := by
  classical
  obtain ⟨hF, hline⟩ := R.compactCartanWeightSpaces_of_cyclic_highestWeight h𝔱 hΔ hf
  have hfw := (R.mem_compactCartanHighestWeightSpace.mp hf.2.1).1
  obtain ⟨I, b, wt, i, hbi, hb⟩ := R.exists_compactCartanWeightBasis_containing hf.1 hfw hF.1
  let : Finite I := Module.Finite.finite_basis b
  let : Fintype I := Fintype.ofFinite I
  have hwi : wt i = μ := by
    ext X
    have hw : f ∈ R.compactCartanWeightSpace dF (wt i) := hbi ▸ hb i
    exact smul_left_injective (R := ℂ) hf.1
      ((R.mem_compactCartanWeightSpace.mp hw X).symm.trans (R.mem_compactCartanWeightSpace.mp hfw X))
  have hindex (j : I) (hj : wt j = μ) : j = i := by
    by_contra hn
    have hmem : b j ∈ ℂ ∙ f := hline ▸ hj ▸ hb j
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have he := congrArg (fun y => b.repr y j) ha
    simp [← hbi, Finsupp.single_eq_of_ne hn] at he
  have hwt (j : I) : wt j ∈ R.compactCartanFullWeights 𝔱 dF :=
    (R.mem_compactCartanFullWeights 𝔱).mpr ⟨b j, hb j, b.ne_zero j⟩
  have hneg : R.IsRegularElement 𝔱 (-X₀) :=
    fun α hα => by simpa only [map_neg, neg_ne_zero] using hX₀ α hα
  have hΔ' := R.isPositiveSystem_neg_image h𝔱 hΔ
  have he : (Neg.neg : W → W) '' Δ = R.positiveRootsOf 𝔱 (-X₀) := by
    rw [R.positiveRootsOf_neg_eq_neg_image h𝔱, hΔX₀]
  obtain ⟨S, α, hw, hB, -⟩ := R.exists_sortedWeightBasis h𝔱 (-X₀) hneg
  let ν := R.compactCartanLowestVermaForm Δ lam
  let η (j : I) := R.complexCartanForm (wt j)
  let hab := R.isLieAbelian_complexCartan h𝔱.1
  have hχ (j : I) : S.highestWeightCharacter hab (ν + η j) =
      R.compactCartanCentralCharacter h𝔱 hΔ (lam + wt j) := by
    rw [R.compactCartanCentralCharacter_eq_of_positiveSystems h𝔱 hΔ hΔ' (lam + wt j),
      R.compactCartanCentralCharacter_eq_highestWeightCharacter h𝔱 hΔ' he S hw hB,
      rho_neg_image, sub_neg_eq_add, show ν + η j = R.compactCartanLowestVermaForm Δ (lam + wt j)
        from (R.compactCartanLowestVermaForm_add Δ lam (wt j)).symm]
  have hi (j : I) : (η i (-Complex.I • R.complexCartanOne (-X₀))).re ≤
      (η j (-Complex.I • R.complexCartanOne (-X₀))).re := by
    simp only [η, R.complexCartanForm_grade_re, hwi, map_neg, Complex.neg_im, neg_le_neg_iff]
    exact R.compactCartanFullWeight_le_of_highestWeight h𝔱 hΔ hf X₀
      (fun _ h => (hΔX₀ ▸ h).2.le) _ (hwt j)
  have hne (j : I) (hj : j ≠ i) : S.highestWeightCharacter hab (ν + η i) ≠
      S.highestWeightCharacter hab (ν + η j) := by
    rw [hχ i, hχ j, hwi]
    exact (R.compactCartanCentralCharacter_add_ne_add_highestWeight hI h𝔱 hΔ hlam hpos hμ hf
      (hwt j) (fun h => hj (hindex j h))).symm
  have hs := hasCentralLieSplitting_verma_tensor S hab ν dF b η
    (fun j => R.mem_compactCartanWeightSpace_iff_complex.mp (hb j)) i hi hne
  have hform : ν + η i = R.compactCartanLowestVermaForm Δ (lam + μ) := by
    rw [R.compactCartanLowestVermaForm_add, ← hwi]
  rw [hχ i, hwi, hform] at hs
  exact hs

end Langlands.RealReductive.RealReductiveGroup
