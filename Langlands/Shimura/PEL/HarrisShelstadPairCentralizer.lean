import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.Unitary.SignaturePairBlock

/-! # Centralizers of Harris diagonal points with a single coincidence -/

noncomputable section

open Matrix (diagonal)
open Langlands.TraceFormula
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "P" => pointMatrices D C
local notation "δ" γ:max => (normalized σ γ)
local notation "Z" γ:max => (sliceCentralizer D γ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished

variable (τ₀ : E →+* ℝ) (i j : Fin n) (hij : i < j)

/-- The signature of the Harris form at the place `τ₀`, restricted to the pair `i, j`. -/
def harrisPairSignature : ℕ :=
  pairSignature i j (if τ₀ = C.distinguished then n - 1 else n)

/-- The placewise matrices with the block `B` on the pair `i, j` at `τ₀` and the
diagonal entries of `u` elsewhere. -/
def harrisPairMatrices (B : Mat₂) (u : (E →+* ℝ) → Fin n → ℂ) : M := fun τ =>
  if τ = τ₀ then pairBlock i j hij.ne B (u τ) else diagonal (u τ)

omit [NumberField E] [NumberField.IsTotallyReal E] in
theorem harrisPairMatrices_mul (B B' : Mat₂) (u u' : (E →+* ℝ) → Fin n → ℂ) :
    harrisPairMatrices τ₀ i j hij B u * harrisPairMatrices τ₀ i j hij B' u' =
      harrisPairMatrices τ₀ i j hij (B * B') (u * u') := by
  funext τ
  simp only [harrisPairMatrices, Pi.mul_apply]
  split_ifs
  · exact pairBlock_mul i j hij.ne B B' (u τ) (u' τ)
  · exact Matrix.diagonal_mul_diagonal' _ _

omit [NumberField E] [NumberField.IsTotallyReal E] in
theorem harrisPairMatrices_one : harrisPairMatrices τ₀ i j hij 1 1 = 1 := by
  funext τ
  simp only [harrisPairMatrices, Pi.one_apply]
  split_ifs
  · exact pairBlock_one i j hij.ne
  · exact Matrix.diagonal_one

omit [NumberField E] [NumberField.IsTotallyReal E] in
theorem harrisPairMatrices_add (B B' : Mat₂) (u u' : (E →+* ℝ) → Fin n → ℂ) :
    harrisPairMatrices τ₀ i j hij (B + B') (u + u') =
      harrisPairMatrices τ₀ i j hij B u + harrisPairMatrices τ₀ i j hij B' u' := by
  funext τ
  simp only [harrisPairMatrices, Pi.add_apply]
  split_ifs
  · exact pairBlock_add i j hij.ne B B' (u τ) (u' τ)
  · exact (Matrix.diagonal_add _ _).symm

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
theorem harrisPairMatrices_involution (B : Mat₂) (u : (E →+* ℝ) → Fin n → ℂ) :
    s (harrisPairMatrices τ₀ i j hij B u) =
      harrisPairMatrices τ₀ i j hij
        (signatureAdjoint 2 (harrisPairSignature D C τ₀ i j) B) (fun τ k => star (u τ k)) := by
  funext τ
  change signatureAdjoint n (if τ = C.distinguished then n - 1 else n)
    (harrisPairMatrices τ₀ i j hij B u τ) = _
  by_cases hτ : τ = τ₀
  · rw [hτ]
    simp only [harrisPairMatrices, ↓reduceIte]
    unfold harrisPairSignature
    exact signatureAdjoint_pairBlock i j hij.ne _ hij B (u τ₀)
  · simp only [harrisPairMatrices, hτ, ↓reduceIte]
    exact signatureAdjoint_diagonal _ _ _

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
theorem harrisPairMatrices_mul_involution (B : signatureUnitary 2 (harrisPairSignature D C τ₀ i j)) :
    harrisPairMatrices τ₀ i j hij ((B : Mat₂ˣ) : Mat₂) 1 * s (harrisPairMatrices τ₀ i j hij ((B : Mat₂ˣ) : Mat₂) 1) = 1 := by
  rw [harrisPairMatrices_involution]
  simp only [Pi.one_apply, star_one]
  rw [harrisPairMatrices_mul, show ((fun _ _ => 1) : (E →+* ℝ) → Fin n → ℂ) = 1 from rfl, mul_one,
    ((signatureAdjoint 2 _).mem_unitary_iff B).mp B.property, harrisPairMatrices_one]

/-- The matrix units of the pair block of a signature-unitary matrix. -/
def harrisPairMatrixUnit (B : signatureUnitary 2 (harrisPairSignature D C τ₀ i j)) : Mˣ where
  val := harrisPairMatrices τ₀ i j hij ((B : Mat₂ˣ) : Mat₂) 1
  inv := harrisPairMatrices τ₀ i j hij ((B⁻¹ : signatureUnitary 2 _) : Mat₂ˣ) 1
  val_inv := by
    rw [harrisPairMatrices_mul, mul_one, ← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel,
      Subgroup.coe_one, Units.val_one, harrisPairMatrices_one]
  inv_val := by
    rw [harrisPairMatrices_mul, mul_one, ← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel,
      Subgroup.coe_one, Units.val_one, harrisPairMatrices_one]

/-- The Harris real point whose matrices are the pair block of a signature-unitary
matrix at `τ₀` and the identity elsewhere. -/
def harrisPairPoint (B : signatureUnitary 2 (harrisPairSignature D C τ₀ i j)) : G := by
  let e := D.realMatrixEquiv C
  let y : (ℝ ⊗[ℚ] A)ˣ := Units.map e.symm.toMonoidHom (harrisPairMatrixUnit D C τ₀ i j hij B)
  have hy : e (y : ℝ ⊗[ℚ] A) = harrisPairMatrices τ₀ i j hij ((B : Mat₂ˣ) : Mat₂) 1 := by
    change e (e.symm _) = _
    rw [e.apply_symm_apply]
    rfl
  refine ⟨(y, (1 : ℝˣ)), ?_⟩
  apply ((AlgebraInvolution.baseChange σ ℝ).mem_similitudes_iff (y, (1 : ℝˣ))).mpr
  apply e.injective
  rw [map_mul, D.realMatrixEquiv_involution C, hy, e.commutes]
  rw [harrisPairMatrices_mul_involution, Units.val_one, map_one]

theorem pointMatrices_harrisPairPoint (B : signatureUnitary 2 (harrisPairSignature D C τ₀ i j)) :
    P (harrisPairPoint D C τ₀ i j hij B) = harrisPairMatrices τ₀ i j hij ((B : Mat₂ˣ) : Mat₂) 1 := by
  unfold pointMatrices harrisPairPoint
  change (D.realMatrixEquiv C) ((D.realMatrixEquiv C).symm _) = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem multiplier_harrisPairPoint (B : signatureUnitary 2 (harrisPairSignature D C τ₀ i j)) :
    multiplier σ (harrisPairPoint D C τ₀ i j hij B) = 1 := rfl

omit [NumberField E] [NumberField.IsTotallyReal E] in
/-- The entries of `u` at `τ₀` on the pair do not enter the pair-block matrices. -/
theorem harrisPairMatrices_congr (B : Mat₂) {u u' : (E →+* ℝ) → Fin n → ℂ}
    (h : ∀ τ k, (τ = τ₀ → ¬(k = i ∨ k = j)) → u τ k = u' τ k) :
    harrisPairMatrices τ₀ i j hij B u = harrisPairMatrices τ₀ i j hij B u' := by
  funext τ
  simp only [harrisPairMatrices]
  split_ifs with hτ
  · apply eq_of_submatrix_pairSplit i j hij.ne
    rw [pairBlock_submatrix, pairBlock_submatrix]
    congr 2
    funext k
    exact h τ k.val (fun _ => k.property)
  · congr 1
    funext k
    exact h τ k (fun h' => absurd h' hτ)

omit [NumberField E] [NumberField.IsTotallyReal E] in
theorem harrisPairMatrices_apply_of_ne (B : Mat₂) (u : (E →+* ℝ) → Fin n → ℂ) (τ : E →+* ℝ)
    (k : Fin n) (h : τ = τ₀ → ¬(k = i ∨ k = j)) :
    harrisPairMatrices τ₀ i j hij B u τ k k = u τ k := by
  simp only [harrisPairMatrices]
  split_ifs with hτ
  · exact pairBlock_apply_of_not_mem i j hij.ne B (u τ) k (h hτ)
  · simp

omit [NumberField E] [NumberField.IsTotallyReal E] in
@[simp] theorem pairBlockPart_harrisPairMatrices (B : Mat₂) (u : (E →+* ℝ) → Fin n → ℂ) :
    pairBlockPart i j hij.ne (harrisPairMatrices τ₀ i j hij B u τ₀) = B := by
  simp [harrisPairMatrices]

/-- The pair block at `τ₀` of the matrices of a real point. -/
def harrisPairBlock (g : G) : Mat₂ :=
  pairBlockPart i j hij.ne (P g τ₀)

theorem harrisPairBlock_one : harrisPairBlock D C τ₀ i j hij 1 = 1 := by
  unfold harrisPairBlock
  rw [pointMatrices_one, Pi.one_apply, pairBlockPart_one]

theorem continuous_harrisPairBlock : Continuous (harrisPairBlock D C τ₀ i j hij) :=
  ((continuous_apply τ₀).comp (continuous_pointMatrices D C)).matrix_submatrix _ _

/-- The pair block points, on the norm-one section. -/
def harrisPairNormOneHom : signatureUnitary 2 (harrisPairSignature D C τ₀ i j) →* G₁ where
  toFun B := ⟨harrisPairPoint D C τ₀ i j hij B, MonoidHom.mem_ker.mpr (by
    simp [multiplier_harrisPairPoint])⟩
  map_one' := by
    apply Subtype.ext
    apply pointMatrices_injective D C
    rw [pointMatrices_harrisPairPoint]
    change _ = P 1
    rw [pointMatrices_one]
    exact harrisPairMatrices_one τ₀ i j hij
  map_mul' B B' := by
    apply Subtype.ext
    apply pointMatrices_injective D C
    rw [Subgroup.coe_mul, pointMatrices_mul, pointMatrices_harrisPairPoint,
      pointMatrices_harrisPairPoint, pointMatrices_harrisPairPoint, harrisPairMatrices_mul,
      mul_one]
    rfl

theorem pointMatrices_harrisPairNormOneHom (B : signatureUnitary 2 (harrisPairSignature D C τ₀ i j)) :
    P (harrisPairNormOneHom D C τ₀ i j hij B).val =
      harrisPairMatrices τ₀ i j hij ((B : Mat₂ˣ) : Mat₂) 1 :=
  pointMatrices_harrisPairPoint D C τ₀ i j hij B

/-- The only coincidence among the diagonal entries is between `i` and `j` at `τ₀`. -/
def IsHarrisPairCollision (a : (E →+* ℝ) → Fin n → ℂ) : Prop :=
  a τ₀ i = a τ₀ j ∧
    ∀ τ k l, k ≠ l → a τ k = a τ l → τ = τ₀ ∧ (k = i ∨ k = j) ∧ (l = i ∨ l = j)

variable {D C}

theorem pointMatrices_commute_diagonal_of_mem {γ : G} {d : (E →+* ℝ) → Fin n → ℂ}
    (hd : ∀ τ, P (δ γ).val τ = diagonal (d τ)) {g : G₁} (hg : g ∈ Z γ) (τ : E →+* ℝ) :
    P g.val τ * diagonal (d τ) = diagonal (d τ) * P g.val τ := by
  change g ∈ twistedCentralizer (MonoidHom.id G₁) (δ γ) at hg
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff] at hg
  have he := congrArg (fun y : G₁ => P y.val τ) hg
  simp only [Subgroup.coe_mul, pointMatrices_mul_apply, hd] at he
  exact he

variable {τ₀ i j} {a : (E →+* ℝ) → Fin n → ℂ}

/-- A point of the centralizer of a pair-collision diagonal point is a pair-block
matrix at every place. -/
theorem pointMatrices_eq_harrisPairMatrices {γ₀ : G} (ha : IsHarrisPairCollision τ₀ i j a)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ)) {g : G₁} (hg : g ∈ Z γ₀) :
    P g.val = harrisPairMatrices τ₀ i j hij (pairBlockPart i j hij.ne (P g.val τ₀))
      (fun τ k => P g.val τ k k) := by
  funext τ
  have hc := pointMatrices_commute_diagonal_of_mem h₀ hg τ
  by_cases hτ : τ = τ₀
  · simp only [harrisPairMatrices, hτ, ↓reduceIte]
    rw [hτ] at hc
    exact eq_pairBlock_of_commute i j hij.ne _ (a τ₀) hc
      (fun k l hkl he => (ha.2 τ₀ k l hkl he).2)
  · simp only [harrisPairMatrices, hτ, ↓reduceIte]
    exact eq_diagonal_of_commute _ (a τ) hc
      (fun k l he => by_contra fun hkl => hτ (ha.2 τ k l hkl he).1)

theorem harrisPairNormOneHom_mem {γ₀ : G} (ha : a τ₀ i = a τ₀ j)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ))
    (B : signatureUnitary 2 (harrisPairSignature D C τ₀ i j)) :
    harrisPairNormOneHom D C τ₀ i j hij B ∈ Z γ₀ := by
  change _ ∈ twistedCentralizer (MonoidHom.id G₁) (δ γ₀)
  rw [twistedCentralizer_id, Subgroup.mem_centralizer_singleton_iff]
  apply Subtype.ext
  apply pointMatrices_injective D C
  funext τ
  simp only [Subgroup.coe_mul, pointMatrices_mul_apply, h₀, pointMatrices_harrisPairNormOneHom,
    harrisPairMatrices]
  split_ifs with hτ
  · rw [diagonal_eq_pairBlock i j hij.ne (a τ), pairBlock_mul, pairBlock_mul]
    have hs : Matrix.diagonal ![a τ i, a τ j] = a τ i • (1 : Mat₂) := by
      rw [hτ]
      ext x y
      fin_cases x <;> fin_cases y <;> simp [ha]
    rw [hs, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_comm]
  · rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    simp [mul_comm]

/-- Away from the exceptional case of a single real place and `n = 2`, a pair-block
point of the norm-one section has multiplier one. -/
theorem multiplier_eq_one_of_harrisPairMatrices {g : G₁} {B : Mat₂}
    {u : (E →+* ℝ) → Fin n → ℂ} (hg : P g.val = harrisPairMatrices τ₀ i j hij B u)
    (hextra : (∃ τ, τ ≠ τ₀) ∨ ∃ k, ¬(k = i ∨ k = j)) :
    (multiplier σ g.val : ℝ) = 1 := by
  have hs := pointMatrices_similitude D C g.val
  rw [hg, harrisPairMatrices_involution D C, harrisPairMatrices_mul] at hs
  obtain ⟨τ, k, hk⟩ : ∃ τ k, τ = τ₀ → ¬(k = i ∨ k = j) := by
    rcases hextra with ⟨τ, hτ⟩ | ⟨k, hk⟩
    · exact ⟨τ, i, fun h => absurd h hτ⟩
    · exact ⟨τ₀, k, fun _ => hk⟩
  have he := congrFun (congrFun (congrFun hs τ) k) k
  rw [harrisPairMatrices_apply_of_ne τ₀ i j hij _ _ τ k hk] at he
  change u τ k * star (u τ k) =
    (algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (multiplier σ g.val : ℝ)) k k at he
  simp only [Matrix.algebraMap_matrix_apply, ↓reduceIte] at he
  rw [Complex.star_def, Complex.mul_conj] at he
  have hm : Complex.normSq (u τ k) = (multiplier σ g.val : ℝ) :=
    Complex.ofReal_injective (by simpa using he)
  have hnn : (0 : ℝ) ≤ (multiplier σ g.val : ℝ) := by
    rw [← hm]
    exact Complex.normSq_nonneg _
  have hab := abs_multiplier_normOne D g
  rwa [abs_of_nonneg hnn] at hab

/-- Points of the centralizer multiply blockwise at `τ₀`. -/
theorem harrisPairBlock_mul_of_mem {γ₀ : G} (ha : IsHarrisPairCollision τ₀ i j a)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ)) {g g' : G₁} (hg : g ∈ Z γ₀) (hg' : g' ∈ Z γ₀) :
    harrisPairBlock D C τ₀ i j hij (g * g').val =
      harrisPairBlock D C τ₀ i j hij g.val * harrisPairBlock D C τ₀ i j hij g'.val := by
  unfold harrisPairBlock
  rw [Subgroup.coe_mul, pointMatrices_mul, pointMatrices_eq_harrisPairMatrices hij ha h₀ hg,
    pointMatrices_eq_harrisPairMatrices hij ha h₀ hg', harrisPairMatrices_mul]
  simp only [pairBlockPart_harrisPairMatrices]

/-- The pair block of a point of the centralizer is unitary for the restricted form. -/
theorem harrisPairBlock_mul_adjoint_of_mem {γ₀ : G} (ha : IsHarrisPairCollision τ₀ i j a)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ))
    (hextra : (∃ τ, τ ≠ τ₀) ∨ ∃ k, ¬(k = i ∨ k = j)) {g : G₁} (hg : g ∈ Z γ₀) :
    harrisPairBlock D C τ₀ i j hij g.val *
      signatureAdjoint 2 (harrisPairSignature D C τ₀ i j) (harrisPairBlock D C τ₀ i j hij g.val) =
        1 := by
  have hP := pointMatrices_eq_harrisPairMatrices hij ha h₀ hg
  have hm := multiplier_eq_one_of_harrisPairMatrices hij hP hextra
  have hs := pointMatrices_similitude D C g.val
  rw [hm, map_one, hP, harrisPairMatrices_involution D C, harrisPairMatrices_mul] at hs
  have h1 := congrArg (fun X : M => pairBlockPart i j hij.ne (X τ₀)) hs
  simp only [pairBlockPart_harrisPairMatrices, Pi.one_apply, pairBlockPart_one] at h1
  exact h1

/-- The pair block at `τ₀`, as a homomorphism from the centralizer of a pair-collision
diagonal point to the unitary group of the restricted form. -/
def harrisPairBlockHom {γ₀ : G} (ha : IsHarrisPairCollision τ₀ i j a)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ))
    (hextra : (∃ τ, τ ≠ τ₀) ∨ ∃ k, ¬(k = i ∨ k = j)) :
    Z γ₀ →* signatureUnitary 2 (harrisPairSignature D C τ₀ i j) where
  toFun g := ⟨{
      val := harrisPairBlock D C τ₀ i j hij g.val.val
      inv := harrisPairBlock D C τ₀ i j hij g⁻¹.val.val
      val_inv := by
        have h := harrisPairBlock_mul_of_mem hij ha h₀ g.property g⁻¹.property
        rw [show (g.val * g⁻¹.val : G₁) = 1 by simp, OneMemClass.coe_one,
          harrisPairBlock_one] at h
        exact h.symm
      inv_val := by
        have h := harrisPairBlock_mul_of_mem hij ha h₀ g⁻¹.property g.property
        rw [show (g⁻¹.val * g.val : G₁) = 1 by simp, OneMemClass.coe_one,
          harrisPairBlock_one] at h
        exact h.symm },
    ((signatureAdjoint 2 _).mem_unitary_iff _).mpr
      (harrisPairBlock_mul_adjoint_of_mem hij ha h₀ hextra g.property)⟩
  map_one' := Subtype.ext (Units.ext (harrisPairBlock_one D C τ₀ i j hij))
  map_mul' g g' := Subtype.ext (Units.ext (harrisPairBlock_mul_of_mem hij ha h₀ g.property g'.property))

theorem coe_harrisPairBlockHom {γ₀ : G} (ha : IsHarrisPairCollision τ₀ i j a)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ))
    (hextra : (∃ τ, τ ≠ τ₀) ∨ ∃ k, ¬(k = i ∨ k = j)) (g : Z γ₀) :
    (((harrisPairBlockHom hij ha h₀ hextra g : signatureUnitary 2 _) : Mat₂ˣ) : Mat₂) =
      harrisPairBlock D C τ₀ i j hij g.val.val :=
  rfl

theorem continuous_harrisPairBlockHom {γ₀ : G} (ha : IsHarrisPairCollision τ₀ i j a)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ))
    (hextra : (∃ τ, τ ≠ τ₀) ∨ ∃ k, ¬(k = i ∨ k = j)) :
    Continuous (harrisPairBlockHom hij ha h₀ hextra) := by
  refine continuous_induced_rng.mpr (Units.continuous_iff.mpr ⟨?_, ?_⟩)
  · exact (continuous_harrisPairBlock D C τ₀ i j hij).comp
      (continuous_subtype_val.comp continuous_subtype_val)
  · refine (((signatureAdjoint 2 (harrisPairSignature D C τ₀ i j)).linear.continuous_of_finiteDimensional).comp
      ((continuous_harrisPairBlock D C τ₀ i j hij).comp
        (continuous_subtype_val.comp continuous_subtype_val))).congr fun g => ?_
    have h1 := ((signatureAdjoint 2 _).mem_unitary_iff _).mp
      (harrisPairBlockHom hij ha h₀ hextra g).property
    have h2 := Units.inv_mul ((harrisPairBlockHom hij ha h₀ hextra g :
      signatureUnitary 2 (harrisPairSignature D C τ₀ i j)) : Mat₂ˣ)
    change signatureAdjoint 2 _ (harrisPairBlock D C τ₀ i j hij g.val.val) = _
    rw [← coe_harrisPairBlockHom hij ha h₀ hextra g, ← one_mul (signatureAdjoint 2 _ _), ← h2,
      mul_assoc, h1, mul_one]
    rfl

/-- The pair block points, as a homomorphism into the centralizer. -/
def harrisPairCentralizerHom {γ₀ : G} (ha : a τ₀ i = a τ₀ j)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ)) :
    signatureUnitary 2 (harrisPairSignature D C τ₀ i j) →* Z γ₀ :=
  (harrisPairNormOneHom D C τ₀ i j hij).codRestrict (Z γ₀) (harrisPairNormOneHom_mem hij ha h₀)

/-- Taking the pair block is a left inverse of the pair block points. -/
theorem harrisPairBlockHom_comp_harrisPairCentralizerHom {γ₀ : G}
    (ha : IsHarrisPairCollision τ₀ i j a) (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ))
    (hextra : (∃ τ, τ ≠ τ₀) ∨ ∃ k, ¬(k = i ∨ k = j)) :
    (harrisPairBlockHom hij ha h₀ hextra).comp (harrisPairCentralizerHom hij ha.1 h₀) =
      MonoidHom.id _ := by
  ext B : 3
  change harrisPairBlock D C τ₀ i j hij (harrisPairNormOneHom D C τ₀ i j hij B).val = _
  unfold harrisPairBlock
  rw [pointMatrices_harrisPairNormOneHom, pairBlockPart_harrisPairMatrices]
  rfl

/-- Conjugating a diagonal point by a point of the centralizer of a pair-collision
diagonal point changes only the block on the pair at `τ₀`. -/
theorem pointMatrices_conj_eq_harrisPairMatrices {γ₀ : G} (ha : IsHarrisPairCollision τ₀ i j a)
    (h₀ : ∀ τ, P (δ γ₀).val τ = diagonal (a τ)) {γ : G} {d : (E →+* ℝ) → Fin n → ℂ}
    (hd : ∀ τ, P (δ γ).val τ = diagonal (d τ)) {g : G₁} (hg : g ∈ Z γ₀) :
    P (g⁻¹ * δ γ * g).val = harrisPairMatrices τ₀ i j hij
      (harrisPairBlock D C τ₀ i j hij g⁻¹.val * diagonal ![d τ₀ i, d τ₀ j] *
        harrisPairBlock D C τ₀ i j hij g.val) d := by
  have hP := pointMatrices_eq_harrisPairMatrices hij ha h₀ hg
  have hP' := pointMatrices_eq_harrisPairMatrices hij ha h₀ (inv_mem hg)
  have hD : P (δ γ).val = harrisPairMatrices τ₀ i j hij (diagonal ![d τ₀ i, d τ₀ j]) d := by
    funext τ
    rw [hd τ]
    simp only [harrisPairMatrices]
    split_ifs with hτ
    · subst hτ
      exact diagonal_eq_pairBlock i j hij.ne (d τ)
    · rfl
  have hu : ∀ τ k, (τ = τ₀ → ¬(k = i ∨ k = j)) → P g⁻¹.val τ k k * P g.val τ k k = 1 := by
    intro τ k hk
    have h1 : (P g⁻¹.val * P g.val) τ k k = 1 := by
      rw [Pi.mul_apply, InvMemClass.coe_inv, pointMatrices_inv_mul]
      exact Matrix.one_apply_eq k
    rw [hP', hP, harrisPairMatrices_mul, harrisPairMatrices_apply_of_ne τ₀ i j hij _ _ τ k hk] at h1
    exact h1
  rw [Subgroup.coe_mul, Subgroup.coe_mul, pointMatrices_mul, pointMatrices_mul, hP', hD, hP,
    harrisPairMatrices_mul, harrisPairMatrices_mul]
  apply harrisPairMatrices_congr
  intro τ k hk
  change P g⁻¹.val τ k k * d τ k * P g.val τ k k = d τ k
  rw [mul_comm (P g⁻¹.val τ k k), mul_assoc, hu τ k hk, mul_one]

variable (D C) in
/-- Let the normalized point of `γ₀` have diagonal matrices whose only coincidence is
between the indices `i < j` at the place `τ₀`, and let there be a real place other than
`τ₀` or an index outside `i, j`. Then taking the block on `i, j` at `τ₀` is a continuous
homomorphism from the centralizer of the normalized point onto the unitary group of the
restricted form, with the pair block points as a homomorphic section. Points of the
centralizer are pair-block matrices, and conjugating a diagonal point by them changes
only the block on the pair at `τ₀`. -/
def HarrisPairCentralizerStatement : Prop :=
  ∀ (τ₀ : E →+* ℝ) (i j : Fin n) (hij : i < j) (γ₀ : G) (a : (E →+* ℝ) → Fin n → ℂ),
    IsHarrisPairCollision τ₀ i j a → (∀ τ, P (δ γ₀).val τ = diagonal (a τ)) →
    ((∃ τ, τ ≠ τ₀) ∨ ∃ k, ¬(k = i ∨ k = j)) →
    ∃ (β : Z γ₀ →* signatureUnitary 2 (harrisPairSignature D C τ₀ i j))
      (ι : signatureUnitary 2 (harrisPairSignature D C τ₀ i j) →* Z γ₀),
      Continuous β ∧ β.comp ι = MonoidHom.id _ ∧
      (∀ B, P (ι B).val.val = harrisPairMatrices τ₀ i j hij ((B : Mat₂ˣ) : Mat₂) 1) ∧
      (∀ g : Z γ₀, P g.val.val =
        harrisPairMatrices τ₀ i j hij ((β g : Mat₂ˣ) : Mat₂) fun τ k => P g.val.val τ k k) ∧
      ∀ (γ : G) (d : (E →+* ℝ) → Fin n → ℂ), (∀ τ, P (δ γ).val τ = diagonal (d τ)) →
        ∀ g : Z γ₀, P (g.val⁻¹ * δ γ * g.val).val = harrisPairMatrices τ₀ i j hij
          (((β g⁻¹ : Mat₂ˣ) : Mat₂) * diagonal ![d τ₀ i, d τ₀ j] * ((β g : Mat₂ˣ) : Mat₂)) d

variable (D C) in
theorem harrisPairCentralizer : HarrisPairCentralizerStatement D C := by
  intro τ₀ i j hij γ₀ a ha h₀ hextra
  exact ⟨harrisPairBlockHom hij ha h₀ hextra, harrisPairCentralizerHom hij ha.1 h₀,
    continuous_harrisPairBlockHom hij ha h₀ hextra,
    harrisPairBlockHom_comp_harrisPairCentralizerHom hij ha h₀ hextra,
    fun B => pointMatrices_harrisPairNormOneHom D C τ₀ i j hij B,
    fun g => pointMatrices_eq_harrisPairMatrices hij ha h₀ g.property,
    fun γ d hd g => pointMatrices_conj_eq_harrisPairMatrices hij ha h₀ hd g.property⟩

end Langlands.Shimura.KottwitzReal
