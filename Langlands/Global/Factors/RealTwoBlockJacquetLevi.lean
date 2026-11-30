import Langlands.Global.RankinSelberg.RealGodementCanonicalCoefficient
import Langlands.Global.RankinSelberg.RealGodementCanonicalModel
import Langlands.Analysis.FiniteSubspaceInterpolation

/-! # Continued Jacquet coefficients of compact profiles on a two-block Levi subgroup -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator Manifold ContDiff

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles

section Block

variable {n : ℕ}

local notation "U" => Matrix.unitaryGroup (Fin (n + 1)) ℝ
local notation "GLn" => Langlands.GeneralLinear (n + 1) ℝ

/-- The compact profiles with fixed parities form a complex vector space. -/
def compactProfiles (p : Fin (n + 1) → Fin 2) : Submodule ℂ (U → ℂ) where
  carrier := {ψ | IsCompactProfile p ψ}
  zero_mem' := by
    refine ⟨continuous_const, ?_, fun a k => by simp⟩
    have h : Submodule.span ℂ (Set.range fun k : U => fun x : U => (0 : U → ℂ) (x * k)) = ⊥ := by
      rw [Submodule.span_eq_bot]
      rintro _ ⟨k, rfl⟩
      rfl
    rw [h]
    infer_instance
  add_mem' {ψ ψ'} hψ hψ' := by
    refine ⟨hψ.1.add hψ'.1, ?_, fun a k => ?_⟩
    · let S := Submodule.span ℂ (Set.range fun k : U => fun x : U => ψ (x * k))
      let S' := Submodule.span ℂ (Set.range fun k : U => fun x : U => ψ' (x * k))
      have : FiniteDimensional ℂ S := hψ.2.1
      have : FiniteDimensional ℂ S' := hψ'.2.1
      apply Submodule.finiteDimensional_of_le (S₂ := S ⊔ S')
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact Submodule.add_mem_sup (Submodule.subset_span ⟨k, rfl⟩) (Submodule.subset_span ⟨k, rfl⟩)
    · change ψ _ + ψ' _ = _ * (ψ k + ψ' k)
      rw [hψ.2.2 a k, hψ'.2.2 a k, mul_add]
  smul_mem' c ψ hψ := by
    refine ⟨continuous_const.mul hψ.1, ?_, fun a k => ?_⟩
    · let S := Submodule.span ℂ (Set.range fun k : U => fun x : U => ψ (x * k))
      have : FiniteDimensional ℂ S := hψ.2.1
      apply Submodule.finiteDimensional_of_le (S₂ := S)
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨k, rfl⟩
      exact S.smul_mem c (Submodule.subset_span ⟨k, rfl⟩)
    · change c * ψ _ = _ * (c * ψ k)
      rw [hψ.2.2 a k]
      ring

theorem mem_compactProfiles {p : Fin (n + 1) → Fin 2} {ψ : U → ℂ} :
    ψ ∈ compactProfiles p ↔ IsCompactProfile p ψ := Iff.rfl

theorem isCompactProfile_translate {p : Fin (n + 1) → Fin 2} {ψ : U → ℂ}
    (hψ : IsCompactProfile p ψ) (κ : U) : IsCompactProfile p (fun x => ψ (x * κ)) := by
  refine ⟨hψ.1.comp (continuous_id.mul continuous_const), ?_, fun a k => ?_⟩
  · exact PrincipalSeriesExtension.finiteDimensional_translate hψ.2.1 κ
  · change ψ (_ * k * κ) = _ * ψ (k * κ)
    rw [mul_assoc, hψ.2.2 a (k * κ)]

open Classical in
/-- The continued Jacquet coefficient of a compact profile on `GL_(n+1)(ℝ)`, and zero if the
function is not a compact profile. -/
def blockMap (a : ℝˣ) (p : Fin (n + 1) → Fin 2) (z : Fin (n + 1) → ℂ) (ψ : U → ℂ) : GLn → ℂ :=
  if h : IsCompactProfile p ψ then
    canonicalJacquetMap a p z ⟨standardSection z ψ, standardSection_mem h z⟩
  else 0

variable (a : ℝˣ) (p : Fin (n + 1) → Fin 2) (z : Fin (n + 1) → ℂ)

theorem blockMap_of {ψ : U → ℂ} (h : IsCompactProfile p ψ) :
    blockMap a p z ψ = canonicalJacquetMap a p z ⟨standardSection z ψ, standardSection_mem h z⟩ := by
  rw [blockMap, dite_eq_left_of_eq_true (eq_true h)]

theorem blockMap_eq_family {ψ : U → ℂ} (h : IsCompactProfile p ψ) :
    blockMap a p z ψ = canonicalJacquetFamily a h z := by
  rw [blockMap_of a p z h, canonicalJacquetMap_standardSection]

theorem blockMap_add {ψ ψ' : U → ℂ} (h : IsCompactProfile p ψ) (h' : IsCompactProfile p ψ') :
    blockMap a p z (ψ + ψ') = blockMap a p z ψ + blockMap a p z ψ' := by
  have hs : IsCompactProfile p (ψ + ψ') := (compactProfiles p).add_mem h h'
  rw [blockMap_of a p z h, blockMap_of a p z h', blockMap_of a p z hs, ← map_add]
  congr 1
  exact Subtype.ext ((PrincipalSeriesExtension.extensionLinear _).map_add ψ ψ')

theorem blockMap_smul (c : ℂ) {ψ : U → ℂ} (h : IsCompactProfile p ψ) :
    blockMap a p z (c • ψ) = c • blockMap a p z ψ := by
  have hs : IsCompactProfile p (c • ψ) := (compactProfiles p).smul_mem c h
  rw [blockMap_of a p z h, blockMap_of a p z hs, ← map_smul]
  congr 1
  exact Subtype.ext ((PrincipalSeriesExtension.extensionLinear _).map_smul c ψ)

/-- The coefficient map as a linear map on compact profiles. -/
def blockLinear : compactProfiles p →ₗ[ℂ] (GLn → ℂ) where
  toFun ψ := blockMap a p z ψ
  map_add' ψ ψ' := blockMap_add a p z ψ.property ψ'.property
  map_smul' c ψ := blockMap_smul a p z c ψ.property

theorem blockLinear_apply (ψ : compactProfiles p) : blockLinear a p z ψ = blockMap a p z ψ := rfl

theorem blockMap_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (ψ : ι → U → ℂ)
    (h : ∀ i, IsCompactProfile p (ψ i)) :
    blockMap a p z (∑ i ∈ s, c i • ψ i) = ∑ i ∈ s, c i • blockMap a p z (ψ i) := by
  have := map_sum (blockLinear a p z) (fun i => c i • (⟨ψ i, h i⟩ : compactProfiles p)) s
  simp only [map_smul, blockLinear_apply] at this
  convert this using 2
  simp only [Submodule.coe_sum, Submodule.coe_smul]

theorem isRealWhittakerIntertwiner_canonical :
    IsRealWhittakerIntertwiner n (characterList p z) (-a) (canonicalJacquetMap a p z) :=
  (realGodementCanonicalModel n a p z).1

theorem standardSection_translate {ψ : U → ℂ} (h : IsCompactProfile p ψ) (κ : U) :
    standardSection z (fun x => ψ (x * κ)) =
      Whittaker.rightTranslation ℂ GLn (Unitary.toUnits κ) (standardSection z ψ) := by
  have hmem := rightTranslation_mem_kFiniteFunctions_realStandardModule (n + 1)
    (characterList p z) (standardSection_mem h z) (k := Unitary.toUnits κ) κ.property
  rw [← standardSection_compactRestriction hmem]
  congr 1
  funext x
  change ψ (x * κ) = standardSection z ψ (Unitary.toUnits x * Unitary.toUnits κ)
  rw [← map_mul]
  exact (congrFun (compactRestriction_standardSection ψ z) (x * κ)).symm

theorem blockMap_translate {ψ : U → ℂ} (h : IsCompactProfile p ψ) (κ : U) :
    blockMap a p z (fun x => ψ (x * κ)) =
      Whittaker.rightTranslation ℂ GLn (Unitary.toUnits κ) (blockMap a p z ψ) := by
  have h' := isCompactProfile_translate h κ
  rw [blockMap_of a p z h, blockMap_of a p z h']
  exact (isRealWhittakerIntertwiner_canonical a p z).2.2.2.1 ⟨Unitary.toUnits κ, κ.property⟩ _ _
    (standardSection_translate p z h κ)

theorem contMDiff_blockMap (ψ : U → ℂ) :
    ContMDiff (matrixModel ℝ (n + 1)) 𝓘(ℝ, ℂ) ∞ (blockMap a p z ψ) := by
  by_cases h : IsCompactProfile p ψ
  · rw [blockMap_of a p z h]
    exact (isRealWhittakerIntertwiner_canonical a p z).2.1 _
  · rw [blockMap]
    simp only [h, dite_false]
    exact contMDiff_const

theorem continuous_blockMap (ψ : U → ℂ) : Continuous (blockMap a p z ψ) :=
  (contMDiff_blockMap a p z ψ).continuous

end Block

/-! ## Levi profiles -/

section Levi

variable {r t : ℕ}

local notation "U₁" => Matrix.unitaryGroup (Fin (r + 1)) ℝ
local notation "U₂" => Matrix.unitaryGroup (Fin (t + 1)) ℝ

/-- A function on the compact Levi subgroup `O(r+1) × O(t+1)` whose slices are compact profiles
and whose second slices span a finite-dimensional space. -/
structure IsLeviProfile (p₁ : Fin (r + 1) → Fin 2) (p₂ : Fin (t + 1) → Fin 2)
    (χ : U₁ × U₂ → ℂ) : Prop where
  left : ∀ κ₂, IsCompactProfile p₁ (fun κ₁ => χ (κ₁, κ₂))
  right : ∀ κ₁, IsCompactProfile p₂ (fun κ₂ => χ (κ₁, κ₂))
  finite : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun κ₁ => fun κ₂ => χ (κ₁, κ₂)))

/-- The span of the second slices of a function on the compact Levi subgroup. -/
def rightSlices (χ : U₁ × U₂ → ℂ) : Submodule ℂ (U₂ → ℂ) :=
  Submodule.span ℂ (Set.range fun κ₁ => fun κ₂ => χ (κ₁, κ₂))

variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}

theorem rightSlices_le {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ) :
    rightSlices χ ≤ compactProfiles p₂ :=
  Submodule.span_le.mpr (by rintro _ ⟨κ₁, rfl⟩; exact hχ.right κ₁)

/-- A Levi profile is a finite sum of products of a first slice and a compact profile in the span of
the second slices. -/
theorem exists_decomposition {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ) :
    ∃ (m : ℕ) (nodes : Fin m → U₂) (e : Fin m → U₂ → ℂ),
      (∀ j, e j ∈ rightSlices χ) ∧ ∀ κ₁ κ₂, χ (κ₁, κ₂) = ∑ j, χ (κ₁, nodes j) * e j κ₂ := by
  have : FiniteDimensional ℂ (rightSlices χ) := hχ.finite
  obtain ⟨m, nodes, w, hw, hrec⟩ :=
    Langlands.Analysis.finiteSubspaceInterpolation U₂ Unit (fun _ => rightSlices χ)
  refine ⟨m, nodes, w (), fun j => hw () j, fun κ₁ κ₂ => ?_⟩
  have hmem : (fun κ₂ => χ (κ₁, κ₂)) ∈ ⨆ _ : Unit, rightSlices χ := by
    rw [iSup_const]
    exact Submodule.subset_span ⟨κ₁, rfl⟩
  rw [hrec _ hmem κ₂, Fintype.sum_unique]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- The iterated continued Jacquet coefficient of a function on the compact Levi subgroup. -/
def leviMap (a : ℝˣ) (p₁ : Fin (r + 1) → Fin 2) (p₂ : Fin (t + 1) → Fin 2)
    (z₁ : Fin (r + 1) → ℂ) (z₂ : Fin (t + 1) → ℂ) (χ : U₁ × U₂ → ℂ) (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) : ℂ :=
  blockMap a p₁ z₁ (fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => χ (κ₁, κ₂)) m₂) m₁

variable {a : ℝˣ} {z₁ : Fin (r + 1) → ℂ} {z₂ : Fin (t + 1) → ℂ}

theorem inner_eq_sum {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ) {m : ℕ} {nodes : Fin m → U₂}
    {e : Fin m → U₂ → ℂ} (he : ∀ j, e j ∈ rightSlices χ)
    (hdec : ∀ κ₁ κ₂, χ (κ₁, κ₂) = ∑ j, χ (κ₁, nodes j) * e j κ₂) (κ₁ : U₁) :
    blockMap a p₂ z₂ (fun κ₂ => χ (κ₁, κ₂)) =
      ∑ j, χ (κ₁, nodes j) • blockMap a p₂ z₂ (e j) := by
  have hf : (fun κ₂ => χ (κ₁, κ₂)) = ∑ j ∈ Finset.univ, χ (κ₁, nodes j) • e j := by
    funext κ₂
    rw [hdec κ₁ κ₂, Finset.sum_apply]
    rfl
  rw [hf, blockMap_sum a p₂ z₂ _ _ _ fun j => rightSlices_le hχ (he j)]

theorem isCompactProfile_inner {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ)
    (y : Langlands.GeneralLinear (t + 1) ℝ) :
    IsCompactProfile p₁ (fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => χ (κ₁, κ₂)) y) := by
  obtain ⟨m, nodes, e, he, hdec⟩ := exists_decomposition hχ
  have hf : (fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => χ (κ₁, κ₂)) y) =
      ∑ j ∈ Finset.univ, blockMap a p₂ z₂ (e j) y • fun κ₁ => χ (κ₁, nodes j) := by
    funext κ₁
    rw [inner_eq_sum hχ he hdec κ₁, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hf]
  exact (compactProfiles p₁).sum_mem fun j _ =>
    (compactProfiles p₁).smul_mem _ (hχ.left (nodes j))

/-- The Levi coefficient is a finite sum of products of block coefficients. -/
theorem leviMap_eq_sum {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ) {m : ℕ}
    {nodes : Fin m → U₂} {e : Fin m → U₂ → ℂ} (he : ∀ j, e j ∈ rightSlices χ)
    (hdec : ∀ κ₁ κ₂, χ (κ₁, κ₂) = ∑ j, χ (κ₁, nodes j) * e j κ₂)
    (m₁ : Langlands.GeneralLinear (r + 1) ℝ) (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    leviMap a p₁ p₂ z₁ z₂ χ m₁ m₂ =
      ∑ j, blockMap a p₁ z₁ (fun κ₁ => χ (κ₁, nodes j)) m₁ * blockMap a p₂ z₂ (e j) m₂ := by
  have hf : (fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => χ (κ₁, κ₂)) m₂) =
      ∑ j ∈ Finset.univ, blockMap a p₂ z₂ (e j) m₂ • fun κ₁ => χ (κ₁, nodes j) := by
    funext κ₁
    rw [inner_eq_sum hχ he hdec κ₁, Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [leviMap, hf, blockMap_sum a p₁ z₁ _ _ _ fun j => hχ.left (nodes j), Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

theorem leviMap_translate {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ) (κ₁' : U₁) (κ₂' : U₂)
    (m₁ : Langlands.GeneralLinear (r + 1) ℝ) (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    leviMap a p₁ p₂ z₁ z₂ (fun κ => χ (κ.1 * κ₁', κ.2 * κ₂')) m₁ m₂ =
      leviMap a p₁ p₂ z₁ z₂ χ (m₁ * Unitary.toUnits κ₁') (m₂ * Unitary.toUnits κ₂') := by
  have hin (κ₁ : U₁) : blockMap a p₂ z₂ (fun κ₂ => χ (κ₁ * κ₁', κ₂ * κ₂')) m₂ =
      blockMap a p₂ z₂ (fun κ₂ => χ (κ₁ * κ₁', κ₂)) (m₂ * Unitary.toUnits κ₂') := by
    rw [blockMap_translate a p₂ z₂ (hχ.right (κ₁ * κ₁')) κ₂']
    rfl
  unfold leviMap
  simp only [hin]
  rw [blockMap_translate a p₁ z₁ (isCompactProfile_inner hχ _) κ₁']
  rfl

theorem isLeviProfile_add {χ χ' : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ)
    (hχ' : IsLeviProfile p₁ p₂ χ') : IsLeviProfile p₁ p₂ (χ + χ') where
  left κ₂ := (compactProfiles p₁).add_mem (hχ.left κ₂) (hχ'.left κ₂)
  right κ₁ := (compactProfiles p₂).add_mem (hχ.right κ₁) (hχ'.right κ₁)
  finite := by
    have : FiniteDimensional ℂ (rightSlices χ) := hχ.finite
    have : FiniteDimensional ℂ (rightSlices χ') := hχ'.finite
    apply Submodule.finiteDimensional_of_le (S₂ := rightSlices χ ⊔ rightSlices χ')
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ₁, rfl⟩
    exact Submodule.add_mem_sup (Submodule.subset_span ⟨κ₁, rfl⟩) (Submodule.subset_span ⟨κ₁, rfl⟩)

theorem isLeviProfile_smul (c : ℂ) {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ) :
    IsLeviProfile p₁ p₂ (c • χ) where
  left κ₂ := (compactProfiles p₁).smul_mem c (hχ.left κ₂)
  right κ₁ := (compactProfiles p₂).smul_mem c (hχ.right κ₁)
  finite := by
    have : FiniteDimensional ℂ (rightSlices χ) := hχ.finite
    apply Submodule.finiteDimensional_of_le (S₂ := rightSlices χ)
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ₁, rfl⟩
    exact (rightSlices χ).smul_mem c (Submodule.subset_span ⟨κ₁, rfl⟩)

theorem leviMap_add {χ χ' : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ)
    (hχ' : IsLeviProfile p₁ p₂ χ') (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    leviMap a p₁ p₂ z₁ z₂ (χ + χ') m₁ m₂ =
      leviMap a p₁ p₂ z₁ z₂ χ m₁ m₂ + leviMap a p₁ p₂ z₁ z₂ χ' m₁ m₂ := by
  have hin : (fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => (χ + χ') (κ₁, κ₂)) m₂) =
      (fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => χ (κ₁, κ₂)) m₂) +
        fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => χ' (κ₁, κ₂)) m₂ := by
    funext κ₁
    have := blockMap_add a p₂ z₂ (hχ.right κ₁) (hχ'.right κ₁)
    exact congrFun this m₂
  unfold leviMap
  rw [hin, blockMap_add a p₁ z₁ (isCompactProfile_inner hχ m₂) (isCompactProfile_inner hχ' m₂)]
  rfl

theorem leviMap_smul (c : ℂ) {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ)
    (m₁ : Langlands.GeneralLinear (r + 1) ℝ) (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    leviMap a p₁ p₂ z₁ z₂ (c • χ) m₁ m₂ = c * leviMap a p₁ p₂ z₁ z₂ χ m₁ m₂ := by
  have hin : (fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => (c • χ) (κ₁, κ₂)) m₂) =
      c • fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => χ (κ₁, κ₂)) m₂ := by
    funext κ₁
    have := blockMap_smul a p₂ z₂ c (hχ.right κ₁)
    exact congrFun this m₂
  unfold leviMap
  rw [hin, blockMap_smul a p₁ z₁ c (isCompactProfile_inner hχ m₂)]
  rfl

theorem isLeviProfile_zero : IsLeviProfile p₁ p₂ (0 : U₁ × U₂ → ℂ) where
  left _ := (compactProfiles p₁).zero_mem
  right _ := (compactProfiles p₂).zero_mem
  finite := by
    have h : rightSlices (0 : U₁ × U₂ → ℂ) = ⊥ := by
      rw [rightSlices, Submodule.span_eq_bot]
      rintro _ ⟨κ₁, rfl⟩
      rfl
    change FiniteDimensional ℂ (rightSlices (0 : U₁ × U₂ → ℂ))
    rw [h]
    infer_instance

variable (p₁ p₂) in
/-- The Levi profiles form a complex vector space. -/
def leviProfiles : Submodule ℂ (U₁ × U₂ → ℂ) where
  carrier := {χ | IsLeviProfile p₁ p₂ χ}
  zero_mem' := isLeviProfile_zero
  add_mem' hχ hχ' := isLeviProfile_add hχ hχ'
  smul_mem' c _ hχ := isLeviProfile_smul c hχ

theorem leviMap_zero (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) : leviMap a p₁ p₂ z₁ z₂ 0 m₁ m₂ = 0 := by
  have h := leviMap_smul (a := a) (z₁ := z₁) (z₂ := z₂) 0 (isLeviProfile_zero (p₁ := p₁) (p₂ := p₂))
    m₁ m₂
  rwa [zero_smul, zero_mul] at h

theorem leviMap_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ) (w : ι → U₁ × U₂ → ℂ)
    (hw : ∀ i, IsLeviProfile p₁ p₂ (w i)) (m₁ : Langlands.GeneralLinear (r + 1) ℝ)
    (m₂ : Langlands.GeneralLinear (t + 1) ℝ) :
    leviMap a p₁ p₂ z₁ z₂ (∑ i ∈ s, c i • w i) m₁ m₂ = ∑ i ∈ s, c i * leviMap a p₁ p₂ z₁ z₂ (w i) m₁ m₂ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, leviMap_zero]
  | insert i s hi ih =>
    have hs : IsLeviProfile p₁ p₂ (∑ j ∈ s, c j • w j) :=
      (leviProfiles p₁ p₂).sum_mem fun j _ => (leviProfiles p₁ p₂).smul_mem _ (hw j)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, leviMap_add (isLeviProfile_smul _ (hw i)) hs,
      leviMap_smul _ (hw i), ih]

/-- If the coefficients of the slices lie in two spaces of functions, the Levi coefficient lies in
the span of their products. -/
theorem leviMap_mem_span {χ : U₁ × U₂ → ℂ} (hχ : IsLeviProfile p₁ p₂ χ)
    (S₁ : Submodule ℂ (U₁ → ℂ)) (S₂ : Submodule ℂ (U₂ → ℂ))
    (W₁ : Submodule ℂ (Langlands.GeneralLinear (r + 1) ℝ → ℂ))
    (W₂ : Submodule ℂ (Langlands.GeneralLinear (t + 1) ℝ → ℂ))
    (h₁ : ∀ κ₂, (fun κ₁ => χ (κ₁, κ₂)) ∈ S₁) (h₂ : ∀ κ₁, (fun κ₂ => χ (κ₁, κ₂)) ∈ S₂)
    (hW₁ : ∀ ψ ∈ S₁, blockMap a p₁ z₁ ψ ∈ W₁) (hW₂ : ∀ ψ ∈ S₂, blockMap a p₂ z₂ ψ ∈ W₂) :
    (fun m : Langlands.GeneralLinear (r + 1) ℝ × Langlands.GeneralLinear (t + 1) ℝ =>
      leviMap a p₁ p₂ z₁ z₂ χ m.1 m.2) ∈
      Submodule.span ℂ (Set.range fun w : W₁ × W₂ =>
        fun m : Langlands.GeneralLinear (r + 1) ℝ × Langlands.GeneralLinear (t + 1) ℝ =>
          w.1.val m.1 * w.2.val m.2) := by
  obtain ⟨n, nodes, e, he, hdec⟩ := exists_decomposition hχ
  have hS : rightSlices χ ≤ S₂ := Submodule.span_le.mpr (by rintro _ ⟨κ₁, rfl⟩; exact h₂ κ₁)
  have heq : (fun m : Langlands.GeneralLinear (r + 1) ℝ × Langlands.GeneralLinear (t + 1) ℝ =>
      leviMap a p₁ p₂ z₁ z₂ χ m.1 m.2) = ∑ j, fun m =>
        blockMap a p₁ z₁ (fun κ₁ => χ (κ₁, nodes j)) m.1 * blockMap a p₂ z₂ (e j) m.2 := by
    funext m
    rw [leviMap_eq_sum hχ he hdec, Finset.sum_apply]
  rw [heq]
  refine Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨(⟨_, hW₁ _ (h₁ (nodes j))⟩,
    ⟨_, hW₂ _ (hS (he j))⟩), rfl⟩

end Levi

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
