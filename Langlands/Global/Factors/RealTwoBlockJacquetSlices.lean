import Langlands.Global.Factors.RealTwoBlockJacquetSmooth
import Langlands.Global.RankinSelberg.RealDescendingWhittakerRange
import Langlands.Representation.Archimedean.RealInductionStagesFourier
import Langlands.Representation.Archimedean.RealBlockRotation
import Langlands.Representation.Archimedean.RealLeviSlices

/-! # The slices of the two-block section lie in the exact Whittaker models -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa PrincipalSeriesExtension GramFormula

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ
local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ
local notation "U₁" => Matrix.unitaryGroup (Fin (r + 1)) ℝ
local notation "U₂" => Matrix.unitaryGroup (Fin (t + 1)) ℝ

/-! ## Rotations in the blocks -/

theorem leviEmbedding_rotation_left {p : ℕ} (hp : p + 1 < r + 1) (θ : ℝ) :
    (blockShape r t).leviEmbedding ℝ (leviPair (blockRotation (r + 1) p θ) 1) =
      blockRotation (r + t + 2) p θ := by
  have hN : p + 1 < r + t + 2 := by omega
  apply Units.ext
  ext i j
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_blocks (r := r) (t := t) i <;>
    obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := fin_blocks (r := r) (t := t) j
  · rw [leviEmbedding_entry_zero, RealBlockRotation.blockRotation_apply hN]
    change (blockRotation (r + 1) p θ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) a a' = _
    rw [RealBlockRotation.blockRotation_apply hp]
    simp only [index_zero_val, Fin.ext_iff]
  · rw [leviEmbedding_entry_zero_one, RealBlockRotation.blockRotation_apply hN]
    have h1 := index_zero_val (r := r) (t := t) a
    have h2 := index_one_val (r := r) (t := t) b'
    simp only [Fin.ext_iff, h1, h2]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [leviEmbedding_entry_one_zero, RealBlockRotation.blockRotation_apply hN]
    have h1 := index_one_val (r := r) (t := t) b
    have h2 := index_zero_val (r := r) (t := t) a'
    simp only [Fin.ext_iff, h1, h2]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [leviEmbedding_entry_one, RealBlockRotation.blockRotation_apply hN]
    change (1 : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) b b' = _
    have h1 := index_one_val (r := r) (t := t) b
    have h2 := index_one_val (r := r) (t := t) b'
    rw [Matrix.one_apply]
    simp only [Fin.ext_iff, h1, h2]
    split_ifs <;> first | rfl | (exfalso; omega)

theorem leviEmbedding_rotation_right {p : ℕ} (hp : p + 1 < t + 1) (θ : ℝ) :
    (blockShape r t).leviEmbedding ℝ (leviPair 1 (blockRotation (t + 1) p θ)) =
      blockRotation (r + t + 2) (r + 1 + p) θ := by
  have hN : r + 1 + p + 1 < r + t + 2 := by omega
  apply Units.ext
  ext i j
  obtain ⟨a, rfl⟩ | ⟨b, rfl⟩ := fin_blocks (r := r) (t := t) i <;>
    obtain ⟨a', rfl⟩ | ⟨b', rfl⟩ := fin_blocks (r := r) (t := t) j
  · rw [leviEmbedding_entry_zero, RealBlockRotation.blockRotation_apply hN]
    change (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ) a a' = _
    have h1 := index_zero_val (r := r) (t := t) a
    have h2 := index_zero_val (r := r) (t := t) a'
    rw [Matrix.one_apply]
    simp only [Fin.ext_iff, h1, h2]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [leviEmbedding_entry_zero_one, RealBlockRotation.blockRotation_apply hN]
    have h1 := index_zero_val (r := r) (t := t) a
    have h2 := index_one_val (r := r) (t := t) b'
    simp only [Fin.ext_iff, h1, h2]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [leviEmbedding_entry_one_zero, RealBlockRotation.blockRotation_apply hN]
    have h1 := index_one_val (r := r) (t := t) b
    have h2 := index_zero_val (r := r) (t := t) a'
    simp only [Fin.ext_iff, h1, h2]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [leviEmbedding_entry_one, RealBlockRotation.blockRotation_apply hN]
    change (blockRotation (t + 1) p θ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ) b b' = _
    rw [RealBlockRotation.blockRotation_apply hp]
    have h1 := index_one_val (r := r) (t := t) b
    have h2 := index_one_val (r := r) (t := t) b'
    simp only [Fin.ext_iff, h1, h2]
    split_ifs <;> first | rfl | (exfalso; omega)


/-! ## Fourier conditions of the slices -/

theorem standardSection_unitary {n : ℕ} (z : Fin n → ℂ) (ψ : Matrix.unitaryGroup (Fin n) ℝ → ℂ)
    (u : Matrix.unitaryGroup (Fin n) ℝ) : standardSection z ψ (Unitary.toUnits u) = ψ u :=
  congrFun (compactRestriction_standardSection ψ z) u

/-- The rotation in a block as an element of the orthogonal group. -/
def rotU (n p : ℕ) (θ : ℝ) : Matrix.unitaryGroup (Fin n) ℝ :=
  ⟨(blockRotation n p θ : Matrix (Fin n) (Fin n) ℝ), blockRotation_mem_unitaryCompact n p θ⟩

theorem toUnits_rotU (n p : ℕ) (θ : ℝ) : Unitary.toUnits (rotU n p θ) = blockRotation n p θ :=
  Units.ext rfl

theorem toUnits_compactLevi_mk (κ₁ : U₁) (κ₂ : U₂) :
    Unitary.toUnits (compactLevi (κ₁, κ₂)) =
      (blockShape r t).leviEmbedding ℝ (leviPair (Unitary.toUnits κ₁) (Unitary.toUnits κ₂)) :=
  Units.ext rfl

variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}
  {z₁ : Fin (r + 1) → ℂ} {z₂ : Fin (t + 1) → ℂ} {d₁ d₂ : List RealBlock}

/-- The Fourier conditions of `d₁ ++ d₂` on an orthogonal profile give the Fourier conditions of
`d₁` on its first slices. -/
theorem standardSection_left_mem (hr₁ : realRank d₁ = r + 1)
    (he₁ : RealPrincipalSeries.expand d₁ = characterList p₁ z₁) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) {z : Fin (r + t + 2) → ℂ}
    (hF : ∀ (p : ℕ) (d : ComplexCharacterData), realInducedBlockAt (d₁ ++ d₂) p = some d →
      ∀ j : ℤ, |j| < |d.weight| → ∀ g, blockFourierCoefficient (r + t + 2) p j (standardSection z φ) g = 0)
    (k : UN) (κ₂ : U₂) :
    standardSection z₁ (fun κ₁ => profileSlice φ k (κ₁, κ₂)) ∈
      Automorphic.realStandardKFinite (r + 1) d₁ := by
  have hψ := (isLeviProfile_profileSlice hφ k).left κ₂
  have hmem := standardSection_mem hψ z₁
  refine ⟨?_, hmem.2⟩
  apply InductionStages.mem_realStandardModule_of_unitaryCompact hr₁
  · have h := hmem.1
    rw [← he₁, RealPrincipalSeries.realStandardModule_expand] at h
    exact h
  · intro p d hd j hj κ hκ
    have hp : p + 1 < r + 1 := hr₁ ▸ realInducedBlockAt_lt hd
    have hd' : realInducedBlockAt (d₁ ++ d₂) p = some d := by
      rw [RealLeviSlices.realInducedBlockAt_append_left d₁ d₂ p (by omega)]
      exact hd
    let κU : U₁ := ⟨(κ : Matrix (Fin (r + 1)) (Fin (r + 1)) ℝ), hκ⟩
    have hκU : κ = Unitary.toUnits κU := Units.ext rfl
    rw [← hF p d hd' j hj (Unitary.toUnits (compactLevi (κU, κ₂) * k))]
    unfold blockFourierCoefficient
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    rw [hκU, ← toUnits_rotU, ← map_mul, standardSection_unitary,
      ← leviEmbedding_rotation_left (t := t) hp θ, ← toUnits_rotU,
      show (1 : Langlands.GeneralLinear (t + 1) ℝ) = Unitary.toUnits (1 : U₂) from (map_one _).symm,
      ← toUnits_compactLevi_mk, ← map_mul, standardSection_unitary]
    simp only [profileSlice, ← mul_assoc, ← compactLevi_mul, Prod.mk_mul_mk, one_mul]

/-- The Fourier conditions of `d₁ ++ d₂` on an orthogonal profile give the Fourier conditions of
`d₂` on its second slices. -/
theorem standardSection_right_mem (hr₁ : realRank d₁ = r + 1) (hr₂ : realRank d₂ = t + 1)
    (he₂ : RealPrincipalSeries.expand d₂ = characterList p₂ z₂) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) {z : Fin (r + t + 2) → ℂ}
    (hF : ∀ (p : ℕ) (d : ComplexCharacterData), realInducedBlockAt (d₁ ++ d₂) p = some d →
      ∀ j : ℤ, |j| < |d.weight| → ∀ g, blockFourierCoefficient (r + t + 2) p j (standardSection z φ) g = 0)
    (k : UN) (κ₁ : U₁) :
    standardSection z₂ (fun κ₂ => profileSlice φ k (κ₁, κ₂)) ∈
      Automorphic.realStandardKFinite (t + 1) d₂ := by
  have hψ := (isLeviProfile_profileSlice hφ k).right κ₁
  have hmem := standardSection_mem hψ z₂
  refine ⟨?_, hmem.2⟩
  apply InductionStages.mem_realStandardModule_of_unitaryCompact hr₂
  · have h := hmem.1
    rw [← he₂, RealPrincipalSeries.realStandardModule_expand] at h
    exact h
  · intro p d hd j hj κ hκ
    have hp : p + 1 < t + 1 := hr₂ ▸ realInducedBlockAt_lt hd
    have hd' : realInducedBlockAt (d₁ ++ d₂) (r + 1 + p) = some d := by
      rw [← hr₁, RealLeviSlices.realInducedBlockAt_append_right d₁ d₂ p]
      exact hd
    let κU : U₂ := ⟨(κ : Matrix (Fin (t + 1)) (Fin (t + 1)) ℝ), hκ⟩
    have hκU : κ = Unitary.toUnits κU := Units.ext rfl
    rw [← hF (r + 1 + p) d hd' j hj (Unitary.toUnits (compactLevi (κ₁, κU) * k))]
    unfold blockFourierCoefficient
    refine intervalIntegral.integral_congr fun θ _ => ?_
    congr 1
    rw [hκU, ← toUnits_rotU, ← map_mul, standardSection_unitary,
      ← leviEmbedding_rotation_right (r := r) hp θ, ← toUnits_rotU,
      show (1 : Langlands.GeneralLinear (r + 1) ℝ) = Unitary.toUnits (1 : U₁) from (map_one _).symm,
      ← toUnits_compactLevi_mk, ← map_mul, standardSection_unitary]
    simp only [profileSlice, ← mul_assoc, ← compactLevi_mul, Prod.mk_mul_mk, one_mul]


/-! ## Exact Whittaker models -/

/-- Standard sections as a linear map of compact profiles. -/
def standardSectionLinear {n : ℕ} (z : Fin n → ℂ) :
    (Matrix.unitaryGroup (Fin n) ℝ → ℂ) →ₗ[ℂ] (Langlands.GeneralLinear n ℝ → ℂ) where
  toFun ψ := standardSection z ψ
  map_add' ψ ψ' := (PrincipalSeriesExtension.extensionLinear _).map_add ψ ψ'
  map_smul' c ψ := (PrincipalSeriesExtension.extensionLinear _).map_smul c ψ

theorem blockMap_mem_realWhittakerModel {n : ℕ} {d : List RealBlock} (hr : realRank d = n + 1)
    (a : ℝˣ) {p : Fin (n + 1) → Fin 2} {z : Fin (n + 1) → ℂ}
    (he : RealPrincipalSeries.expand d = characterList p z) {ψ : Matrix.unitaryGroup (Fin (n + 1)) ℝ → ℂ}
    (hψ : IsCompactProfile p ψ) (hmem : standardSection z ψ ∈ Automorphic.realStandardKFinite (n + 1) d) :
    blockMap (-a) p z ψ ∈ realWhittakerModel n d a := by
  have h : Automorphic.realStandardKFinite (n + 1) d ≤
      Automorphic.realStandardKFinite (n + 1) (characterList p z) :=
    he ▸ RealPrincipalSeries.realStandardKFinite_le_expand (n + 1) d
  have hmodel := RealPrincipalSeries.realWhittakerModel_eq_range_descendingCanonical n d hr (-a) p z he h
  rw [neg_neg] at hmodel
  rw [hmodel, blockMap_of (-a) p z hψ]
  exact ⟨⟨_, hmem⟩, rfl⟩

/-- The slices of the section lie in the span of products of the two exact Whittaker models. -/
theorem leviMap_mem_leviProductSpan (hr₁ : realRank d₁ = r + 1) (hr₂ : realRank d₂ = t + 1)
    (he₁ : RealPrincipalSeries.expand d₁ = characterList p₁ z₁)
    (he₂ : RealPrincipalSeries.expand d₂ = characterList p₂ z₂) (a : ℝˣ) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) {z : Fin (r + t + 2) → ℂ}
    (hF : ∀ (p : ℕ) (d : ComplexCharacterData), realInducedBlockAt (d₁ ++ d₂) p = some d →
      ∀ j : ℤ, |j| < |d.weight| → ∀ g, blockFourierCoefficient (r + t + 2) p j (standardSection z φ) g = 0)
    (k : UN) :
    (fun m : (blockShape r t).Levi ℝ =>
      leviMap (-a) p₁ p₂ z₁ z₂ (profileSlice φ k) (m (0 : Fin 2)) (m (1 : Fin 2))) ∈
      leviProductSpan ℝ r t (realWhittakerModel r d₁ a) (realWhittakerModel t d₂ a) := by
  let S₁ : Submodule ℂ (U₁ → ℂ) :=
    compactProfiles p₁ ⊓ (Automorphic.realStandardKFinite (r + 1) d₁).comap (standardSectionLinear z₁)
  let S₂ : Submodule ℂ (U₂ → ℂ) :=
    compactProfiles p₂ ⊓ (Automorphic.realStandardKFinite (t + 1) d₂).comap (standardSectionLinear z₂)
  have hmem := leviMap_mem_span (a := -a) (z₁ := z₁) (z₂ := z₂) (isLeviProfile_profileSlice hφ k) S₁ S₂
    (realWhittakerModel r d₁ a) (realWhittakerModel t d₂ a)
    (fun κ₂ => ⟨(isLeviProfile_profileSlice hφ k).left κ₂,
      standardSection_left_mem hr₁ he₁ hφ hF k κ₂⟩)
    (fun κ₁ => ⟨(isLeviProfile_profileSlice hφ k).right κ₁,
      standardSection_right_mem hr₁ hr₂ he₂ hφ hF k κ₁⟩)
    (fun ψ hψ => blockMap_mem_realWhittakerModel hr₁ a he₁ hψ.1 hψ.2)
    (fun ψ hψ => blockMap_mem_realWhittakerModel hr₂ a he₂ hψ.1 hψ.2)
  let L := LinearMap.funLeft ℂ ℂ (fun m : (blockShape r t).Levi ℝ =>
    ((m (0 : Fin 2) : Langlands.GeneralLinear (r + 1) ℝ), (m (1 : Fin 2) : Langlands.GeneralLinear (t + 1) ℝ)))
  have hle : (Submodule.span ℂ (Set.range fun w : realWhittakerModel r d₁ a × realWhittakerModel t d₂ a =>
      fun m : Langlands.GeneralLinear (r + 1) ℝ × Langlands.GeneralLinear (t + 1) ℝ =>
        w.1.val m.1 * w.2.val m.2)).map L ≤
      leviProductSpan ℝ r t (realWhittakerModel r d₁ a) (realWhittakerModel t d₂ a) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨w, rfl⟩
    exact Submodule.subset_span ⟨w, rfl⟩
  exact hle ⟨_, hmem, rfl⟩

/-! ## The induced section -/

theorem isInducedSection_twoBlockSection (hr₁ : realRank d₁ = r + 1) (hr₂ : realRank d₂ = t + 1)
    (he₁ : RealPrincipalSeries.expand d₁ = characterList p₁ z₁)
    (he₂ : RealPrincipalSeries.expand d₂ = characterList p₂ z₂) (a : ℝˣ) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) {z : Fin (r + t + 2) → ℂ}
    (hF : ∀ (p : ℕ) (d : ComplexCharacterData), realInducedBlockAt (d₁ ++ d₂) p = some d →
      ∀ j : ℤ, |j| < |d.weight| → ∀ g, blockFourierCoefficient (r + t + 2) p j (standardSection z φ) g = 0) :
    IsInducedSection ℝ r t (leviProductSpan ℝ r t (realWhittakerModel r d₁ a) (realWhittakerModel t d₂ a))
      (twoBlockSection (-a) p₁ p₂ z₁ z₂ φ) := by
  refine ⟨contMDiff_twoBlockSection hφ, fun v hv g => twoBlockSection_unipotent_mul φ hv g,
    fun k hk => ?_, finiteDimensional_twoBlockSection hφ⟩
  let kU : UN := ⟨(k : Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℝ), hk⟩
  have hkU : k = Unitary.toUnits kU := Units.ext rfl
  have heq : normalizedSlice ℝ r t (twoBlockSection (-a) p₁ p₂ z₁ z₂ φ) k =
      fun m : (blockShape r t).Levi ℝ =>
        leviMap (-a) p₁ p₂ z₁ z₂ (profileSlice φ kU) (m (0 : Fin 2)) (m (1 : Fin 2)) := by
    funext m
    rw [hkU, normalizedSlice_twoBlockSection hφ kU m]
  rw [heq]
  exact leviMap_mem_leviProductSpan hr₁ hr₂ he₁ he₂ a hφ hF kU

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
