import Langlands.Representation.RealReductive.Bridge.HarrisMatrixUnitaryCompactCartan
import Langlands.Representation.RealReductive.Bridge.HarrisIdentityComponentLieMatrices
import Langlands.Representation.RealReductive.HarishChandraParameter

/-! # The diagonal Cartan of the multiplier-one Harris group -/

noncomputable section

open Algebra NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive.Bridge

open Langlands.Shimura Langlands.Shimura.KottwitzReal
open SimilitudeAmbient

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  [Module.Finite ℚ A]

local notation "I" => (E →+* ℝ)
local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "B" => SimilitudeAmbient A
local notation "R°" => (harrisSimilitude D C).identityComponent
local notation "S°" => (R°).zeroReductive (isInnerType_harrisIdentityComponent D C)
local notation "𝔤" => (S°).lieAlgebra
local notation "𝔱" => harrisIdentityComponentTorus D C
local notation "mat" => harrisAmbientMatrices D C
local notation "σM" => harrisArchimedeanInvolution n I C.distinguished
local notation "J" τ:max => signatureMatrix n (if τ = C.distinguished then n - 1 else n)
local notation "cEquiv" => harrisIdentityComponentComplexLieEquiv D C

/-- The diagonal matrix with entries `i` times the given real angles. -/
private def angleMatrices (t : I → Fin n → ℝ) : M :=
  fun τ => Matrix.diagonal fun a => Complex.I * (t τ a : ℂ)

/-- In a diagonal block the signature adjoint reduces to conjugate transpose. -/
private theorem signatureAdjoint_of_isDiag {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsDiag)
    (r : ℕ) : signatureAdjoint n r X = star X := by
  have h : (star X).IsDiag := by
    rw [← hX.diagonal_diag]
    change (Matrix.diagonal X.diag).conjTranspose.IsDiag
    rw [Matrix.diagonal_conjTranspose]
    exact Matrix.isDiag_diagonal _
  change signatureMatrix n r * star X * signatureMatrix n r = star X
  have hJ : (signatureMatrix n r).IsDiag := Matrix.isDiag_diagonal _
  rw [Langlands.RealReductive.Matrix.IsDiag.commute' hJ h, mul_assoc, signatureMatrix_sq, mul_one]

omit [Module.Finite ℚ A] in
/-- The torus matrices are diagonal at every real place. -/
theorem harrisIdentityComponentTorus_isDiag (X : 𝔱) (τ : I) :
    (mat (X.1 : B) τ).IsDiag := X.2 τ

/-- The torus matrices are conjugate skew, since the signature form is diagonal. -/
theorem harrisIdentityComponentTorus_star (X : 𝔱) :
    star (mat (X.1 : B)) = -mat (X.1 : B) := by
  have h := ((mem_harrisLie_matrices_iff D C).mp X.1.2).2
  funext τ
  exact (signatureAdjoint_of_isDiag (X.2 τ) _).symm.trans (congrFun h τ)

/-- The real parts of the diagonal entries of the torus matrices vanish. -/
theorem harrisIdentityComponentTorus_diagonal_re (X : 𝔱) (τ : I) (a : Fin n) :
    (mat (X.1 : B) τ a a).re = 0 := by
  have h := congrArg (fun Q : M => (Q τ a a).re) (harrisIdentityComponentTorus_star D C X)
  change (star (mat (X.1 : B) τ a a)).re = (-(mat (X.1 : B) τ a a)).re at h
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at h
  linarith

omit [NumberField E] [NumberField.IsTotallyReal E] in
private theorem angleMatrices_star (t : I → Fin n → ℝ) :
    star (angleMatrices t) = -angleMatrices t := by
  funext τ
  change (Matrix.diagonal _).conjTranspose = -(Matrix.diagonal _)
  rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_neg]
  congr 1
  funext a
  simp

private def angleElement (t : I → Fin n → ℝ) : 𝔱 :=
  let X : B := ((D.realMatrixEquiv C).symm (angleMatrices t), 0)
  have hX : mat X = angleMatrices t := (D.realMatrixEquiv C).apply_symm_apply _
  ⟨⟨X, (mem_harrisLie_matrices_iff D C).mpr ⟨rfl, by
      rw [hX, ← angleMatrices_star]
      funext τ
      exact signatureAdjoint_of_isDiag (Matrix.isDiag_diagonal _) _⟩⟩,
    fun τ => by
      change (mat X τ).IsDiag
      rw [hX]
      exact Matrix.isDiag_diagonal _⟩

private theorem angleElement_matrices (t : I → Fin n → ℝ) :
    mat ((angleElement D C t).1 : B) = angleMatrices t :=
  (D.realMatrixEquiv C).apply_symm_apply _

/-- Real angle coordinates on the torus, mapping `t` to the blockwise diagonal `i t`. -/
def harrisIdentityComponentAngles : (I → Fin n → ℝ) ≃ₗ[ℝ] 𝔱 where
  toFun := angleElement D C
  invFun X τ a := (mat (X.1 : B) τ a a).im
  left_inv t := by
    funext τ a
    change (mat ((angleElement D C t).1 : B) τ a a).im = t τ a
    rw [angleElement_matrices]
    simp [angleMatrices]
  right_inv X := by
    apply Subtype.ext
    apply harrisIdentityComponent_lieMatrices_injective D C
    change mat ((angleElement D C (fun τ a => (mat (X.1 : B) τ a a).im)).1 : B) =
      mat (X.1 : B)
    rw [angleElement_matrices]
    funext τ
    change Matrix.diagonal (fun a => Complex.I * ((mat (X.1 : B) τ a a).im : ℂ)) =
      mat (X.1 : B) τ
    conv_rhs => rw [← (X.2 τ).diagonal_diag]
    congr 1
    funext a
    apply Complex.ext <;> simp [harrisIdentityComponentTorus_diagonal_re D C]
  map_add' s t := by
    apply Subtype.ext
    apply harrisIdentityComponent_lieMatrices_injective D C
    change mat ((angleElement D C (s + t)).1 : B) =
      mat (((angleElement D C s).1 : B) + ((angleElement D C t).1 : B))
    rw [map_add, angleElement_matrices, angleElement_matrices, angleElement_matrices]
    funext τ
    simp only [angleMatrices, Pi.add_apply, Matrix.diagonal_add]
    congr 1
    funext a
    simp only [Complex.ofReal_add, mul_add]
  map_smul' r t := by
    apply Subtype.ext
    apply harrisIdentityComponent_lieMatrices_injective D C
    change mat ((angleElement D C (r • t)).1 : B) =
      mat (r • ((angleElement D C t).1 : B))
    rw [map_smul, angleElement_matrices, angleElement_matrices]
    funext τ
    simp only [angleMatrices, Pi.smul_apply, ← Matrix.diagonal_smul]
    congr 1
    funext a
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
    ring

@[simp] theorem harrisIdentityComponentAngles_matrices (t : I → Fin n → ℝ) (τ : I) :
    mat ((harrisIdentityComponentAngles D C t).1 : B) τ =
      Matrix.diagonal (fun a => Complex.I * (t τ a : ℂ)) :=
  congrFun (angleElement_matrices D C t) τ

@[simp] theorem harrisIdentityComponentAngles_symm_apply (X : 𝔱) (τ : I) (a : Fin n) :
    (harrisIdentityComponentAngles D C).symm X τ a = (mat (X.1 : B) τ a a).im := rfl

/-- The angle basis vector for one diagonal entry at one real place. -/
def harrisIdentityComponentAngleBasis (τ : I) (a : Fin n) : 𝔱 :=
  harrisIdentityComponentAngles D C (Pi.single τ (Pi.single a 1))

@[simp] theorem harrisIdentityComponentAngleBasis_entry (τ υ : I) (a b : Fin n) :
    mat ((harrisIdentityComponentAngleBasis D C τ a).1 : B) υ b b =
      if υ = τ ∧ b = a then Complex.I else 0 := by
  rw [harrisIdentityComponentAngleBasis, harrisIdentityComponentAngles_matrices,
    Matrix.diagonal_apply_eq]
  by_cases h : υ = τ <;> by_cases k : b = a <;> simp [h, k]

omit [Module.Finite ℚ A] in
/-- The matrix commutator with a diagonal tuple in the second argument. -/
private theorem lie_torus_entry (X : 𝔤) (Y : 𝔱) (τ : I) (a b : Fin n) :
    mat (⁅X, Y.1⁆ : 𝔤) τ a b =
      mat (X : B) τ a b * (mat (Y.1 : B) τ b b - mat (Y.1 : B) τ a a) := by
  rw [harrisIdentityComponent_lieMatrices_lie D C]
  change (mat (X : B) τ * mat (Y.1 : B) τ - mat (Y.1 : B) τ * mat (X : B) τ) a b = _
  rw [← (Y.2 τ).diagonal_diag, Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  ring

/-- The diagonal torus is equal to its Lie algebra normalizer. -/
theorem harrisIdentityComponentTorus_normalizer : (𝔱).normalizer = 𝔱 := by
  refine le_antisymm (fun X hX => ?_) (𝔱).le_normalizer
  rw [LieSubalgebra.mem_normalizer_iff] at hX
  intro τ a b hab
  let Y := harrisIdentityComponentAngles D C (fun _ c => (c.val : ℝ))
  have hY : ⁅X, Y.1⁆ ∈ 𝔱 := hX Y.1 Y.2
  have h := harrisIdentityComponentTorus_isDiag D C ⟨_, hY⟩ τ hab
  change mat (⁅X, Y.1⁆ : 𝔤) τ a b = 0 at h
  dsimp only [Y] at h
  rw [lie_torus_entry D C, harrisIdentityComponentAngles_matrices D C,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq] at h
  refine (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr ?_)
  intro he
  apply hab
  apply Fin.ext
  have hi := congrArg Complex.im he
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.ofReal_re,
    zero_mul, one_mul, zero_add] at hi
  exact_mod_cast hi.symm

/-- The diagonal torus is a compact Cartan subalgebra. -/
theorem isCompactCartan_harrisIdentityComponentTorus : (S°).IsCompactCartan 𝔱 := by
  have : IsLieAbelian 𝔱 := ⟨fun X Y => by
    apply Subtype.ext
    apply harrisIdentityComponent_lieMatrices_injective D C
    change mat (⁅X.1, Y.1⁆ : 𝔤) = mat (0 : B)
    rw [harrisIdentityComponent_lieMatrices_lie D C]
    funext τ
    change mat (X.1 : B) τ * mat (Y.1 : B) τ - mat (Y.1 : B) τ * mat (X.1 : B) τ =
      mat (0 : B) τ
    rw [Langlands.RealReductive.Matrix.IsDiag.commute' (X.2 τ) (Y.2 τ), sub_self, map_zero, Pi.zero_apply]⟩
  refine ⟨⟨inferInstance, harrisIdentityComponentTorus_normalizer D C⟩, fun X hX => ?_⟩
  apply (S°).mem_realKAlgebra.mpr
  apply SimilitudeAmbient.ext
  · apply (D.realMatrixEquiv C).injective
    change mat ((S°).dagger (X : B)) = mat (-(X : B))
    rw [harrisIdentityComponent_dagger_matrices D C, map_neg]
    exact harrisIdentityComponentTorus_star D C ⟨X, hX⟩
  · rw [harrisIdentityComponent_dagger_snd D C, map_neg,
      ((mem_harrisLie_matrices_iff D C).mp X.2).1, neg_zero]

/-- The linear functional given by a diagonal entry. -/
def harrisIdentityComponentTorusEntry (τ : I) (a : Fin n) : 𝔱 →ₗ[ℝ] ℂ where
  toFun X := mat (X.1 : B) τ a a
  map_add' X Y := by
    change mat ((X.1 : B) + (Y.1 : B)) τ a a = _
    rw [map_add]
    rfl
  map_smul' r X := by
    change mat (r • (X.1 : B)) τ a a = _
    rw [map_smul]
    rfl

omit [Module.Finite ℚ A] in
@[simp] theorem harrisIdentityComponentTorusEntry_apply (τ : I) (a : Fin n) (X : 𝔱) :
    harrisIdentityComponentTorusEntry D C τ a X = mat (X.1 : B) τ a a := rfl

/-- The root `e_a - e_b` in the block at `τ`. -/
def harrisIdentityComponentRoot (τ : I) (a b : Fin n) : 𝔱 →ₗ[ℝ] ℂ :=
  harrisIdentityComponentTorusEntry D C τ a - harrisIdentityComponentTorusEntry D C τ b

omit [Module.Finite ℚ A] in
@[simp] theorem harrisIdentityComponentRoot_apply (τ : I) (a b : Fin n) (X : 𝔱) :
    harrisIdentityComponentRoot D C τ a b X = mat (X.1 : B) τ a a - mat (X.1 : B) τ b b :=
  rfl

omit [Module.Finite ℚ A] in
@[simp] theorem harrisIdentityComponentRoot_self (τ : I) (a : Fin n) :
    harrisIdentityComponentRoot D C τ a a = 0 := sub_self _

/-- Evaluating on the angle basis recovers the place and the ordered entries of a root. -/
theorem harrisIdentityComponentRoot_injective {τ υ : I} {a b p q : Fin n} (hab : a ≠ b)
    (h : harrisIdentityComponentRoot D C τ a b = harrisIdentityComponentRoot D C υ p q) :
    τ = υ ∧ a = p ∧ b = q := by
  have ha := DFunLike.congr_fun h (harrisIdentityComponentAngleBasis D C τ a)
  have hb := DFunLike.congr_fun h (harrisIdentityComponentAngleBasis D C τ b)
  simp only [harrisIdentityComponentRoot_apply, harrisIdentityComponentAngleBasis_entry] at ha hb
  have ht : υ = τ := by
    by_contra ht
    simp [ht, Ne.symm hab] at ha
  subst υ
  have hI : Complex.I ≠ -Complex.I := fun he => by
    have := congrArg Complex.im he
    norm_num at this
  have hp : p = a := by
    by_contra hp
    by_cases hq : q = a
    · exact hI (by simpa [Ne.symm hab, hp, hq] using ha)
    · simp [Ne.symm hab, hp, hq] at ha
  subst p
  have hq : q = b := by
    by_contra hq
    simp [hab, hq] at hb
  exact ⟨rfl, rfl, hq.symm⟩

/-- The action of the torus on each entry of the complex matrix tuple. -/
theorem harrisIdentityComponent_lie_entry (X : 𝔱) (Y : (S°).complexLieAlgebra)
    (τ : I) (a b : Fin n) :
    cEquiv ⁅(1 : ℂ) ⊗ₜ[ℝ] X.1, Y⁆ τ a b =
      harrisIdentityComponentRoot D C τ a b X * cEquiv Y τ a b := by
  rw [LieEquiv.map_lie, harrisIdentityComponentComplexLieEquiv_tmul, one_smul,
    harrisIdentityComponentRoot_apply]
  change (mat (X.1 : B) τ * cEquiv Y τ - cEquiv Y τ * mat (X.1 : B) τ) a b = _
  rw [← (X.2 τ).diagonal_diag, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
  ring

/-- Root spaces are the joint eigenspaces for the entrywise diagonal action. -/
theorem mem_rootSpace_harrisIdentityComponentTorus_iff {α : 𝔱 →ₗ[ℝ] ℂ}
    {Y : (S°).complexLieAlgebra} :
    Y ∈ (S°).rootSpace 𝔱 α ↔ ∀ (X : 𝔱) (τ : I) (a b : Fin n),
      harrisIdentityComponentRoot D C τ a b X * cEquiv Y τ a b = α X * cEquiv Y τ a b := by
  rw [RealReductiveGroup.mem_rootSpace]
  refine forall_congr' fun X => ?_
  constructor
  · intro h τ a b
    have he := congrArg (fun T => cEquiv T τ a b) h
    change cEquiv ⁅(1 : ℂ) ⊗ₜ[ℝ] X.1, Y⁆ τ a b = cEquiv (α X • Y) τ a b at he
    rw [harrisIdentityComponent_lie_entry D C, map_smul] at he
    exact he
  · intro h
    apply (cEquiv).injective
    change cEquiv ⁅(1 : ℂ) ⊗ₜ[ℝ] X.1, Y⁆ = cEquiv (α X • Y)
    rw [map_smul]
    funext τ a b
    rw [harrisIdentityComponent_lie_entry D C]
    exact h τ a b

/-- A nonzero matrix entry of a root vector determines its root. -/
theorem eq_harrisIdentityComponentRoot_of_mem_rootSpace {α : 𝔱 →ₗ[ℝ] ℂ}
    {Y : (S°).complexLieAlgebra} (hY : Y ∈ (S°).rootSpace 𝔱 α)
    {τ : I} {a b : Fin n} (h : cEquiv Y τ a b ≠ 0) :
    α = harrisIdentityComponentRoot D C τ a b := by
  ext X
  exact (mul_right_cancel₀ h ((mem_rootSpace_harrisIdentityComponentTorus_iff D C).mp hY
    X τ a b)).symm

/-- The element of the complexified Lie algebra for the matrix unit at `(a,b)` in block `τ`. -/
def harrisIdentityComponentRootVector (τ : I) (a b : Fin n) : (S°).complexLieAlgebra :=
  (cEquiv).symm (Pi.single τ (Matrix.single a b 1))

@[simp] theorem harrisIdentityComponentRootVector_entry (τ υ : I) (a b p q : Fin n) :
    cEquiv (harrisIdentityComponentRootVector D C τ a b) υ p q =
      if υ = τ ∧ p = a ∧ q = b then 1 else 0 := by
  rw [harrisIdentityComponentRootVector, LieEquiv.apply_symm_apply]
  by_cases h : υ = τ <;> simp [h, Matrix.single_apply, eq_comm]

/-- The root vector is a joint eigenvector for the corresponding coordinate difference. -/
theorem harrisIdentityComponentRootVector_mem (τ : I) (a b : Fin n) :
    harrisIdentityComponentRootVector D C τ a b ∈
      (S°).rootSpace 𝔱 (harrisIdentityComponentRoot D C τ a b) := by
  rw [mem_rootSpace_harrisIdentityComponentTorus_iff]
  intro X υ p q
  rw [harrisIdentityComponentRootVector_entry]
  split_ifs with h
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  · simp

/-- All roots are differences of two distinct diagonal entries in the same block. -/
theorem isRoot_harrisIdentityComponentTorus_iff (α : 𝔱 →ₗ[ℝ] ℂ) :
    (S°).IsRoot 𝔱 α ↔ ∃ (τ : I) (a b : Fin n), a ≠ b ∧
      α = harrisIdentityComponentRoot D C τ a b := by
  constructor
  · rintro ⟨hα, hY⟩
    obtain ⟨Y, hYmem, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hY
    have ⟨τ, a, b, hab⟩ : ∃ (τ : I) (a b : Fin n), cEquiv Y τ a b ≠ 0 := by
      by_contra! h
      apply hY0
      apply (cEquiv).injective
      rw [map_zero]
      funext τ a b
      exact h τ a b
    have he := eq_harrisIdentityComponentRoot_of_mem_rootSpace D C hYmem hab
    refine ⟨τ, a, b, ?_, he⟩
    rintro rfl
    exact hα (he.trans (harrisIdentityComponentRoot_self D C τ a))
  · rintro ⟨τ, a, b, hab, rfl⟩
    refine ⟨?_, ?_⟩
    · intro h
      have hh := DFunLike.congr_fun h (harrisIdentityComponentAngleBasis D C τ a)
      simp [Ne.symm hab] at hh
    · intro h
      have hY := harrisIdentityComponentRootVector_mem D C τ a b
      rw [h, Submodule.mem_bot] at hY
      have hh := harrisIdentityComponentRootVector_entry D C τ τ a b a b
      rw [hY, map_zero] at hh
      simp at hh

end Langlands.RealReductive.Bridge
