import Langlands.Global.RankinSelberg.ComplexTwoBlockStandard
import Langlands.Global.RankinSelberg.ComplexTwoBlockProfiles
import Langlands.Global.RankinSelberg.ComplexTwoBlockFiniteSpans

/-! # The Levi Jacquet functional of a compact profile of `U(N)`

Let `φ` be a compact profile on `U(N)`, `N = r + t + 2`, with angular weights `(l₁, l₂)`, and let
`V` be the span of its right translates. Every `F ∈ V` restricted to the block diagonal unitary
elements is a finite sum `F(diag(x, y)) = ∑ αᵢ(x) βᵢ(y)` of products of compact profiles of the
two blocks. The Levi functional `Λ_q[F](m₁, m₂) = ∑ W₁[αᵢ](q₁)(m₁) W₂[βᵢ](q₂)(m₂)`, with `Wₖ` the
canonical continued Jacquet families of the blocks, does not depend on the decomposition, is
linear in `F`, is equivariant under the unitary group of the Levi, takes values in the product of
the exact Whittaker models, is holomorphic in `q`, is given by the Jacquet integrals of the blocks
on their chambers, and grows at most polynomially uniformly for `q` in compact sets. -/

noncomputable section

open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Matrix

namespace Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockLevi

open Langlands.Archimedean.ComplexPrincipalSeriesExtension (phaseMatrix phaseMatrix_one phaseUnit_one)
open Langlands.Archimedean.ComplexGramFormula (phaseUnit)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.Global.CuspidalPairEisenstein (blockShape)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet (leviProductSpan)
open Langlands.Global.CuspidalPairEisenstein.LocalJacquet.OpenCell
open ComplexCompactProfileFamily (characterList IsCompactProfile standardSection)
open ComplexGodementJacquetComparison (openCellIntegral)
open ComplexJacquetChamberHolomorphic (chamber)
open ComplexJacquetContinuation (canonicalJacquetFamily canonicalJacquetFamily_properties)
open ComplexJacquetUnipotentMeasure (entryHaar)
open ComplexTwoBlockFiniteSpans (exists_reproducing sum_map_mul_eq)
open ComplexTwoBlockLeviIwasawa
open ComplexTwoBlockProfiles (profiles mem_profiles translate_mem_profiles
  span_translates_le_profiles profileFamily profileFamily_apply canonicalJacquetFamily_translate
  canonicalJacquetFamily_mem_model differentiable_canonicalJacquetFamily exists_uniform_height_bound)

variable {r t : ℕ}

/-! ### Block diagonal unitary elements -/

theorem diagU_val (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    ((diagU x y : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ) =
      (fromBlocks (x : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ) 0 0
        (y : Matrix (Fin (t + 1)) (Fin (t + 1)) ℂ)).submatrix (blockEquiv r t).symm
          (blockEquiv r t).symm :=
  leviEmbedding_val (leviOf (Unitary.toUnits x) (Unitary.toUnits y))

theorem continuous_diagU_of {X : Type*} [TopologicalSpace X]
    {f : X → Matrix.unitaryGroup (Fin (r + 1)) ℂ} {g : X → Matrix.unitaryGroup (Fin (t + 1)) ℂ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun p => diagU (f p) (g p)) := by
  have h : Continuous (fun p => ((diagU (f p) (g p) : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ) :
        Matrix (Fin (r + t + 2)) (Fin (r + t + 2)) ℂ)) := by
    simp only [diagU_val]
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [submatrix_apply]
    rcases (blockEquiv r t).symm i with a | a <;> rcases (blockEquiv r t).symm j with b | b
    · exact (continuous_subtype_val.comp hf).matrix_elem a b
    · exact continuous_const
    · exact continuous_const
    · exact (continuous_subtype_val.comp hg).matrix_elem a b
  exact continuous_induced_rng.2 h

theorem continuous_diagU_left (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    Continuous (fun x : Matrix.unitaryGroup (Fin (r + 1)) ℂ => diagU x y) :=
  continuous_diagU_of continuous_id continuous_const

theorem continuous_diagU_right (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) :
    Continuous (fun y : Matrix.unitaryGroup (Fin (t + 1)) ℂ => diagU x y) :=
  continuous_diagU_of continuous_const continuous_id

theorem diagU_mul_diagU_one (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    diagU x y = diagU 1 y * diagU x 1 := by
  rw [← diagU_mul, one_mul, mul_one]

theorem diagU_eq_mul_one (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    diagU x y = diagU x 1 * diagU 1 y := by
  rw [← diagU_mul, one_mul, mul_one]

/-! ### Translation and restriction of functions on `U(N)` -/

/-- Right translation `F ↦ F(· k)`. -/
def translate {n : ℕ} (k : Matrix.unitaryGroup (Fin n) ℂ) :
    (Matrix.unitaryGroup (Fin n) ℂ → ℂ) →ₗ[ℂ] (Matrix.unitaryGroup (Fin n) ℂ → ℂ) where
  toFun F x := F (x * k)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem translate_apply {n : ℕ} (k : Matrix.unitaryGroup (Fin n) ℂ)
    (F : Matrix.unitaryGroup (Fin n) ℂ → ℂ) (x : Matrix.unitaryGroup (Fin n) ℂ) :
    translate k F x = F (x * k) := rfl

theorem translate_translate {n : ℕ} (k k' : Matrix.unitaryGroup (Fin n) ℂ)
    (F : Matrix.unitaryGroup (Fin n) ℂ → ℂ) :
    translate k (translate k' F) = translate (k * k') F := by
  funext x
  simp [mul_assoc]

/-- The restriction `x ↦ F(diag(x, y))` to the first block. -/
def restrictFirst (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    (Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ) →ₗ[ℂ]
      (Matrix.unitaryGroup (Fin (r + 1)) ℂ → ℂ) where
  toFun F x := F (diagU x y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The restriction `y ↦ F(diag(x, y))` to the second block. -/
def restrictSecond (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) :
    (Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ) →ₗ[ℂ]
      (Matrix.unitaryGroup (Fin (t + 1)) ℂ → ℂ) where
  toFun F y := F (diagU x y)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem restrictFirst_apply (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ)
    (F : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ) (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) :
    restrictFirst y F x = F (diagU x y) := rfl

@[simp] theorem restrictSecond_apply (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (F : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ) (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    restrictSecond x F y = F (diagU x y) := rfl

theorem prod_join_phase (l₁ : Fin (r + 1) → ℤ) (l₂ : Fin (t + 1) → ℤ) (a₁ : Fin (r + 1) → ℂˣ)
    (a₂ : Fin (t + 1) → ℂˣ) :
    ∏ p, ((phaseUnit (join a₁ a₂ p) : ℂˣ) : ℂ) ^ join l₁ l₂ p =
      (∏ i, ((phaseUnit (a₁ i) : ℂˣ) : ℂ) ^ l₁ i) * ∏ j, ((phaseUnit (a₂ j) : ℂˣ) : ℂ) ^ l₂ j := by
  rw [prod_blockEquiv]
  simp only [join_inl, join_inr]

theorem isCompactProfile_restrictFirst {l₁ : Fin (r + 1) → ℤ} {l₂ : Fin (t + 1) → ℤ}
    {F : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ} (hF : IsCompactProfile (join l₁ l₂) F)
    (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) : IsCompactProfile l₁ (restrictFirst y F) := by
  refine ⟨?_, ?_, fun a x => ?_⟩
  · have hc : Continuous F := hF.1
    exact hc.comp (continuous_diagU_left y)
  · have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k :
        Matrix.unitaryGroup (Fin (r + t + 2)) ℂ => fun x => F (x * k))) := hF.2.1
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k :
      Matrix.unitaryGroup (Fin (r + t + 2)) ℂ => fun x => F (x * k))).map (restrictFirst y)) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨fun z => F (z * diagU k 1), Submodule.subset_span ⟨diagU k 1, rfl⟩, ?_⟩
    funext x
    change F (diagU x y * diagU k 1) = F (diagU (x * k) y)
    rw [← diagU_mul, mul_one]
  · change F (diagU (phaseMatrix a * x) y) = _ * F (diagU x y)
    have h : diagU (phaseMatrix a * x) y = phaseMatrix (join a fun _ => 1) * diagU x y := by
      rw [phaseMatrix_join, phaseMatrix_one, ← diagU_mul, one_mul]
    rw [h, hF.2.2, prod_join_phase]
    simp [phaseUnit_one]

theorem isCompactProfile_restrictSecond {l₁ : Fin (r + 1) → ℤ} {l₂ : Fin (t + 1) → ℤ}
    {F : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ} (hF : IsCompactProfile (join l₁ l₂) F)
    (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) : IsCompactProfile l₂ (restrictSecond x F) := by
  refine ⟨?_, ?_, fun a y => ?_⟩
  · have hc : Continuous F := hF.1
    exact hc.comp (continuous_diagU_right x)
  · have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k :
        Matrix.unitaryGroup (Fin (r + t + 2)) ℂ => fun x => F (x * k))) := hF.2.1
    refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span ℂ (Set.range fun k :
      Matrix.unitaryGroup (Fin (r + t + 2)) ℂ => fun x => F (x * k))).map (restrictSecond x)) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨fun z => F (z * diagU 1 k), Submodule.subset_span ⟨diagU 1 k, rfl⟩, ?_⟩
    funext y
    change F (diagU x y * diagU 1 k) = F (diagU x (y * k))
    rw [← diagU_mul, mul_one]
  · change F (diagU x (phaseMatrix a * y)) = _ * F (diagU x y)
    have h : diagU x (phaseMatrix a * y) = phaseMatrix (join (fun _ => 1) a) * diagU x y := by
      rw [phaseMatrix_join, phaseMatrix_one, ← diagU_mul, one_mul]
    rw [h, hF.2.2, prod_join_phase]
    simp [phaseUnit_one]

/-! ### The translates of a compact profile -/

/-- The span of the right translates of `φ`. -/
def translates {n : ℕ} (φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ) :
    Submodule ℂ (Matrix.unitaryGroup (Fin n) ℂ → ℂ) :=
  Submodule.span ℂ (Set.range fun k : Matrix.unitaryGroup (Fin n) ℂ => translate k φ)

theorem translate_mem_translates {n : ℕ} (φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ)
    (k : Matrix.unitaryGroup (Fin n) ℂ) {F : Matrix.unitaryGroup (Fin n) ℂ → ℂ}
    (hF : F ∈ translates φ) : translate k F ∈ translates φ := by
  refine Submodule.span_induction (p := fun F _ => translate k F ∈ translates φ) ?_ ?_ ?_ ?_ hF
  · rintro _ ⟨k', rfl⟩
    rw [translate_translate]
    exact Submodule.subset_span ⟨_, rfl⟩
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro F G _ _ hF hG
    rw [map_add]
    exact Submodule.add_mem _ hF hG
  · intro c F _ hF
    rw [map_smul]
    exact Submodule.smul_mem _ c hF

theorem self_mem_translates {n : ℕ} (φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ) :
    φ ∈ translates φ := by
  have h1 : translate 1 φ = φ := funext fun x => by simp
  have h : translate 1 φ ∈ translates φ := Submodule.subset_span ⟨1, rfl⟩
  rwa [h1] at h

theorem translates_le_profiles {n : ℕ} {l : Fin n → ℤ} {φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ}
    (hφ : IsCompactProfile l φ) : translates φ ≤ profiles l :=
  span_translates_le_profiles hφ

theorem finiteDimensional_translates {n : ℕ} {l : Fin n → ℤ}
    {φ : Matrix.unitaryGroup (Fin n) ℂ → ℂ} (hφ : IsCompactProfile l φ) :
    FiniteDimensional ℂ (translates φ) :=
  hφ.2.1

variable {l₁ : Fin (r + 1) → ℤ} {l₂ : Fin (t + 1) → ℤ}
  {φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ}

/-- The restrictions of the translates of `φ` to the second block. -/
def secondSlices (φ : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ) :
    Submodule ℂ (Matrix.unitaryGroup (Fin (t + 1)) ℂ → ℂ) :=
  (translates φ).map (restrictSecond 1)

theorem finiteDimensional_secondSlices (hφ : IsCompactProfile (join l₁ l₂) φ) :
    FiniteDimensional ℂ (secondSlices φ) := by
  have := finiteDimensional_translates hφ
  exact Module.Finite.map _ _

theorem restrictSecond_mem_secondSlices {F : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ}
    (hF : F ∈ translates φ) (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) :
    restrictSecond x F ∈ secondSlices φ := by
  refine ⟨translate (diagU x 1) F, translate_mem_translates φ _ hF, ?_⟩
  funext y
  change F (diagU 1 y * diagU x 1) = F (diagU x y)
  rw [← diagU_mul_diagU_one]

theorem secondSlices_le_profiles (hφ : IsCompactProfile (join l₁ l₂) φ) :
    secondSlices φ ≤ profiles l₂ := by
  rintro _ ⟨F, hF, rfl⟩
  exact isCompactProfile_restrictSecond (translates_le_profiles hφ hF) 1

/-- A reproducing system for the second slices: nodes `y` and functions `e y`. -/
theorem exists_secondReproducing (hφ : IsCompactProfile (join l₁ l₂) φ) :
    ∃ (Y : Finset (Matrix.unitaryGroup (Fin (t + 1)) ℂ))
      (e : Matrix.unitaryGroup (Fin (t + 1)) ℂ → Matrix.unitaryGroup (Fin (t + 1)) ℂ → ℂ),
      (∀ y, e y ∈ secondSlices φ) ∧ ∀ v ∈ secondSlices φ, v = ∑ y ∈ Y, v y • e y := by
  have := finiteDimensional_secondSlices hφ
  exact exists_reproducing (secondSlices φ)

/-- The nodes of the chosen reproducing system. -/
def nodes (hφ : IsCompactProfile (join l₁ l₂) φ) : Finset (Matrix.unitaryGroup (Fin (t + 1)) ℂ) :=
  (exists_secondReproducing hφ).choose

/-- The functions of the chosen reproducing system. -/
def kernel (hφ : IsCompactProfile (join l₁ l₂) φ) :
    Matrix.unitaryGroup (Fin (t + 1)) ℂ → Matrix.unitaryGroup (Fin (t + 1)) ℂ → ℂ :=
  (exists_secondReproducing hφ).choose_spec.choose

theorem kernel_mem (hφ : IsCompactProfile (join l₁ l₂) φ) (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    kernel hφ y ∈ profiles l₂ :=
  secondSlices_le_profiles hφ ((exists_secondReproducing hφ).choose_spec.choose_spec.1 y)

/-- Every translate of `φ` on the block diagonal is a finite sum of products. -/
theorem decomposition (hφ : IsCompactProfile (join l₁ l₂) φ)
    {F : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ} (hF : F ∈ translates φ)
    (x : Matrix.unitaryGroup (Fin (r + 1)) ℂ) (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) :
    F (diagU x y) = ∑ y' ∈ nodes hφ, restrictFirst y' F x * kernel hφ y' y := by
  have h := (exists_secondReproducing hφ).choose_spec.choose_spec.2 (restrictSecond x F)
    (restrictSecond_mem_secondSlices hF x)
  have h' := congrFun h y
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, restrictSecond_apply] at h'
  exact h'

theorem restrictFirst_mem (hφ : IsCompactProfile (join l₁ l₂) φ)
    {F : Matrix.unitaryGroup (Fin (r + t + 2)) ℂ → ℂ} (hF : F ∈ translates φ)
    (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) : restrictFirst y F ∈ profiles l₁ :=
  isCompactProfile_restrictFirst (translates_le_profiles hφ hF) y

/-! ### The Levi functional -/

variable (μ : AdditiveHaarMeasure ℂ) (a : ℂˣ)

/-- The first-block factor `F ↦ W₁[F(diag(·, y))](q₁)(g)` as a linear functional. -/
def firstFactor (hφ : IsCompactProfile (join l₁ l₂) φ) (q₁ : Fin (r + 1) → ℂ)
    (y : Matrix.unitaryGroup (Fin (t + 1)) ℂ) (g : Langlands.GeneralLinear (r + 1) ℂ) :
    translates φ →ₗ[ℂ] ℂ where
  toFun F := profileFamily μ (-a) l₁ ⟨restrictFirst y F.1, restrictFirst_mem hφ F.2 y⟩ q₁ g
  map_add' F G := by
    have : (⟨restrictFirst y (F + G).1, restrictFirst_mem hφ (F + G).2 y⟩ : profiles l₁) =
        ⟨restrictFirst y F.1, restrictFirst_mem hφ F.2 y⟩ +
          ⟨restrictFirst y G.1, restrictFirst_mem hφ G.2 y⟩ :=
      Subtype.ext (map_add (restrictFirst y) F.1 G.1)
    rw [this, map_add]
    rfl
  map_smul' c F := by
    have : (⟨restrictFirst y (c • F).1, restrictFirst_mem hφ (c • F).2 y⟩ : profiles l₁) =
        c • ⟨restrictFirst y F.1, restrictFirst_mem hφ F.2 y⟩ :=
      Subtype.ext (map_smul (restrictFirst y) c F.1)
    rw [this, map_smul]
    rfl

/-- The Levi functional `Λ_q[F](m) = ∑_y W₁[F(diag(·, y))](q₁)(m₁) W₂[e_y](q₂)(m₂)`. -/
def leviFunctional (hφ : IsCompactProfile (join l₁ l₂) φ) (q₁ : Fin (r + 1) → ℂ)
    (q₂ : Fin (t + 1) → ℂ) : translates φ →ₗ[ℂ] ((blockShape r t).Levi ℂ → ℂ) where
  toFun F m := ∑ y ∈ nodes hφ, firstFactor μ a hφ q₁ y (levi₁ m) F *
    canonicalJacquetFamily μ (-a) l₂ (kernel hφ y) (kernel_mem hφ y) q₂ (levi₂ m)
  map_add' F G := by
    funext m
    simp only [map_add, add_mul, Finset.sum_add_distrib, Pi.add_apply]
  map_smul' c F := by
    funext m
    simp only [map_smul, smul_eq_mul, mul_assoc, Finset.mul_sum, Pi.smul_apply, RingHom.id_apply]

theorem leviFunctional_apply (hφ : IsCompactProfile (join l₁ l₂) φ) (q₁ : Fin (r + 1) → ℂ)
    (q₂ : Fin (t + 1) → ℂ) (F : translates φ) (m : (blockShape r t).Levi ℂ) :
    leviFunctional μ a hφ q₁ q₂ F m = ∑ y ∈ nodes hφ,
      canonicalJacquetFamily μ (-a) l₁ (restrictFirst y F.1) (restrictFirst_mem hφ F.2 y) q₁
          (levi₁ m) *
        canonicalJacquetFamily μ (-a) l₂ (kernel hφ y) (kernel_mem hφ y) q₂ (levi₂ m) := rfl

/-- **Independence of the decomposition.** -/
theorem leviFunctional_eq (hφ : IsCompactProfile (join l₁ l₂) φ) (q₁ : Fin (r + 1) → ℂ)
    (q₂ : Fin (t + 1) → ℂ) (F : translates φ) {ι : Type*} (s : Finset ι) (α : ι → profiles l₁)
    (β : ι → profiles l₂) (hdec : ∀ x y, F.1 (diagU x y) = ∑ i ∈ s, (α i).1 x * (β i).1 y)
    (m : (blockShape r t).Levi ℂ) :
    leviFunctional μ a hφ q₁ q₂ F m = ∑ i ∈ s,
      canonicalJacquetFamily μ (-a) l₁ (α i).1 (α i).2 q₁ (levi₁ m) *
        canonicalJacquetFamily μ (-a) l₂ (β i).1 (β i).2 q₂ (levi₂ m) := by
  let L₁ : profiles l₁ →ₗ[ℂ] ℂ :=
    (LinearMap.proj (levi₁ m)).comp ((LinearMap.proj q₁).comp (profileFamily μ (-a) l₁))
  let L₂ : profiles l₂ →ₗ[ℂ] ℂ :=
    (LinearMap.proj (levi₂ m)).comp ((LinearMap.proj q₂).comp (profileFamily μ (-a) l₂))
  have h := sum_map_mul_eq L₁ L₂ (nodes hφ) s
    (fun y => (⟨restrictFirst y F.1, restrictFirst_mem hφ F.2 y⟩ : profiles l₁))
    (fun y => (⟨kernel hφ y, kernel_mem hφ y⟩ : profiles l₂)) α β (fun x y => by
      rw [← hdec x y, decomposition hφ F.2 x y])
  exact h

/-- **Equivariance** under the unitary group of the Levi. -/
theorem leviFunctional_translate (hφ : IsCompactProfile (join l₁ l₂) φ) (q₁ : Fin (r + 1) → ℂ)
    (q₂ : Fin (t + 1) → ℂ) (F : translates φ) (x₀ : Matrix.unitaryGroup (Fin (r + 1)) ℂ)
    (y₀ : Matrix.unitaryGroup (Fin (t + 1)) ℂ) (m : (blockShape r t).Levi ℂ) :
    leviFunctional μ a hφ q₁ q₂ ⟨translate (diagU x₀ y₀) F.1,
        translate_mem_translates φ _ F.2⟩ m =
      leviFunctional μ a hφ q₁ q₂ F
        (leviOf (levi₁ m * Unitary.toUnits x₀) (levi₂ m * Unitary.toUnits y₀)) := by
  rw [leviFunctional_eq μ a hφ q₁ q₂ _ (nodes hφ)
    (fun y => (⟨translate x₀ (restrictFirst y F.1),
      translate_mem_profiles (restrictFirst_mem hφ F.2 y) x₀⟩ : profiles l₁))
    (fun y => (⟨translate y₀ (kernel hφ y), translate_mem_profiles (kernel_mem hφ y) y₀⟩ :
      profiles l₂)) (fun x y => by
        change F.1 (diagU x y * diagU x₀ y₀) = _
        rw [← diagU_mul, decomposition hφ F.2]
        rfl)]
  rw [leviFunctional_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact congrArg₂ (· * ·)
    (canonicalJacquetFamily_translate μ (-a) l₁ (restrictFirst_mem hφ F.2 y) x₀ q₁ (levi₁ m))
    (canonicalJacquetFamily_translate μ (-a) l₂ (kernel_mem hφ y) y₀ q₂ (levi₂ m))

/-- The Levi functional takes values in the product of the exact Whittaker models. -/
theorem leviFunctional_mem (hφ : IsCompactProfile (join l₁ l₂) φ) (q₁ : Fin (r + 1) → ℂ)
    (q₂ : Fin (t + 1) → ℂ) (F : translates φ) :
    leviFunctional μ a hφ q₁ q₂ F ∈ leviProductSpan ℂ r t
      (complexWhittakerModel r (characterList l₁ q₁) a)
      (complexWhittakerModel t (characterList l₂ q₂) a) := by
  have h : leviFunctional μ a hφ q₁ q₂ F = ∑ y ∈ nodes hφ, fun m : (blockShape r t).Levi ℂ =>
      canonicalJacquetFamily μ (-a) l₁ (restrictFirst y F.1) (restrictFirst_mem hφ F.2 y) q₁
          (m (0 : Fin 2)) *
        canonicalJacquetFamily μ (-a) l₂ (kernel hφ y) (kernel_mem hφ y) q₂ (m (1 : Fin 2)) := by
    funext m
    rw [leviFunctional_apply, Finset.sum_apply]
  rw [h]
  refine Submodule.sum_mem _ fun y _ => Submodule.subset_span ⟨(⟨_,
    canonicalJacquetFamily_mem_model μ a l₁ (restrictFirst_mem hφ F.2 y) q₁⟩,
    ⟨_, canonicalJacquetFamily_mem_model μ a l₂ (kernel_mem hφ y) q₂⟩), rfl⟩

/-- The Levi functional is holomorphic along holomorphic families of exponents. -/
theorem differentiable_leviFunctional (hφ : IsCompactProfile (join l₁ l₂) φ)
    {Q₁ : ℂ → Fin (r + 1) → ℂ} {Q₂ : ℂ → Fin (t + 1) → ℂ} (hQ₁ : Differentiable ℂ Q₁)
    (hQ₂ : Differentiable ℂ Q₂) (F : translates φ) (m : (blockShape r t).Levi ℂ) :
    Differentiable ℂ (fun z => leviFunctional μ a hφ (Q₁ z) (Q₂ z) F m) := by
  simp only [leviFunctional_apply]
  refine Differentiable.fun_sum fun y _ => Differentiable.mul ?_ ?_
  · exact (differentiable_canonicalJacquetFamily μ (-a) l₁ (restrictFirst_mem hφ F.2 y)
      (levi₁ m)).comp hQ₁
  · exact (differentiable_canonicalJacquetFamily μ (-a) l₂ (kernel_mem hφ y) (levi₂ m)).comp hQ₂

/-- On the block chambers the Levi functional is given by the Jacquet integrals of the blocks. -/
theorem leviFunctional_chamber (hφ : IsCompactProfile (join l₁ l₂) φ) {q₁ : Fin (r + 1) → ℂ}
    {q₂ : Fin (t + 1) → ℂ} (hq₁ : q₁ ∈ chamber r) (hq₂ : q₂ ∈ chamber t) (F : translates φ)
    {ι : Type*} (s : Finset ι) (α : ι → profiles l₁) (β : ι → profiles l₂)
    (hdec : ∀ x y, F.1 (diagU x y) = ∑ i ∈ s, (α i).1 x * (β i).1 y)
    (m : (blockShape r t).Levi ℂ) :
    leviFunctional μ a hφ q₁ q₂ F m = ∑ i ∈ s,
      openCellIntegral (-a) (entryHaar μ (r + 1)) (standardSection q₁ (α i).1) (levi₁ m) *
        openCellIntegral (-a) (entryHaar μ (t + 1)) (standardSection q₂ (β i).1) (levi₂ m) := by
  rw [leviFunctional_eq μ a hφ q₁ q₂ F s α β hdec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(canonicalJacquetFamily_properties μ (-a) l₁ (α i).1 (α i).2).2.2.2 q₁ hq₁,
    (canonicalJacquetFamily_properties μ (-a) l₂ (β i).1 (β i).2).2.2.2 q₂ hq₂]

/-- Uniform polynomial growth for exponents in compact sets. -/
theorem exists_leviFunctional_bound (hφ : IsCompactProfile (join l₁ l₂) φ)
    {Q₁ : Set (Fin (r + 1) → ℂ)} {Q₂ : Set (Fin (t + 1) → ℂ)} (hQ₁ : IsCompact Q₁)
    (hQ₂ : IsCompact Q₂) (F : translates φ) :
    ∃ (C : ℝ) (M : ℕ), ∀ q₁ ∈ Q₁, ∀ q₂ ∈ Q₂, ∀ m : (blockShape r t).Levi ℂ,
      ‖leviFunctional μ a hφ q₁ q₂ F m‖ ≤
        C * (max 1 (complexMatrixHeight (levi₁ m)) * max 1 (complexMatrixHeight (levi₂ m))) ^ M := by
  have hb₁ : ∀ y, ∃ (C : ℝ) (M : ℕ), ∀ q ∈ Q₁, ∀ g,
      ‖canonicalJacquetFamily μ (-a) l₁ (restrictFirst y F.1) (restrictFirst_mem hφ F.2 y) q g‖ ≤
        C * complexMatrixHeight g ^ M := fun y =>
    exists_uniform_height_bound μ (-a) l₁ (restrictFirst_mem hφ F.2 y) hQ₁
  have hb₂ : ∀ y, ∃ (C : ℝ) (M : ℕ), ∀ q ∈ Q₂, ∀ g,
      ‖canonicalJacquetFamily μ (-a) l₂ (kernel hφ y) (kernel_mem hφ y) q g‖ ≤
        C * complexMatrixHeight g ^ M := fun y =>
    exists_uniform_height_bound μ (-a) l₂ (kernel_mem hφ y) hQ₂
  choose C₁ M₁ h₁ using hb₁
  choose C₂ M₂ h₂ using hb₂
  let M : ℕ := ∑ y ∈ nodes hφ, (M₁ y + M₂ y)
  refine ⟨∑ y ∈ nodes hφ, max 0 (C₁ y) * max 0 (C₂ y), M, fun q₁ hq₁ q₂ hq₂ m => ?_⟩
  set A := max 1 (complexMatrixHeight (levi₁ m))
  set B := max 1 (complexMatrixHeight (levi₂ m))
  have hA : 1 ≤ A := le_max_left _ _
  have hB : 1 ≤ B := le_max_left _ _
  have hH : ∀ {n : ℕ} (g : Langlands.GeneralLinear n ℂ), 0 ≤ complexMatrixHeight g := fun g => by
    unfold complexMatrixHeight
    positivity
  rw [leviFunctional_apply, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y hy => ?_)
  rw [norm_mul]
  have hM : M₁ y + M₂ y ≤ M := Finset.single_le_sum (f := fun y => M₁ y + M₂ y)
    (fun _ _ => Nat.zero_le _) hy
  have e₁ : ‖canonicalJacquetFamily μ (-a) l₁ (restrictFirst y F.1) (restrictFirst_mem hφ F.2 y) q₁
      (levi₁ m)‖ ≤ max 0 (C₁ y) * A ^ M₁ y :=
    (h₁ y q₁ hq₁ (levi₁ m)).trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (hH _) (le_max_right _ _) _) (pow_nonneg (hH _) _) (le_max_left _ _))
  have e₂ : ‖canonicalJacquetFamily μ (-a) l₂ (kernel hφ y) (kernel_mem hφ y) q₂
      (levi₂ m)‖ ≤ max 0 (C₂ y) * B ^ M₂ y :=
    (h₂ y q₂ hq₂ (levi₂ m)).trans (mul_le_mul (le_max_right _ _)
      (pow_le_pow_left₀ (hH _) (le_max_right _ _) _) (pow_nonneg (hH _) _) (le_max_left _ _))
  have hAB : A ^ M₁ y * B ^ M₂ y ≤ (A * B) ^ M := by
    rw [mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ hA (le_trans (Nat.le_add_right _ _) hM))
      (pow_le_pow_right₀ hB (le_trans (Nat.le_add_left _ _) hM)) (by positivity) (by positivity)
  calc _ ≤ max 0 (C₁ y) * A ^ M₁ y * (max 0 (C₂ y) * B ^ M₂ y) :=
        mul_le_mul e₁ e₂ (norm_nonneg _) (by positivity)
    _ = max 0 (C₁ y) * max 0 (C₂ y) * (A ^ M₁ y * B ^ M₂ y) := by ring
    _ ≤ max 0 (C₁ y) * max 0 (C₂ y) * (A * B) ^ M :=
        mul_le_mul_of_nonneg_left hAB (by positivity)

end Langlands.Global.RankinSelbergGlobal.ComplexTwoBlockLevi
