import Langlands.Shimura.PEL.HarrisNonEllipticSingleClass
import Langlands.Shimura.PEL.HarrisKottwitzMatrixRealization
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.Unitary.SignatureSimilitudeDeformation
import Langlands.GroupScheme.Rational.GeneralLinearCharacterMatrices

/-! # Deforming a non-elliptic semisimple point of the Harris group into regular ones -/

noncomputable section

open Algebra NumberField MeasureTheory Matrix Polynomial Filter Topology
open Langlands.TraceFormula
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

section Geometry

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

section Basic

theorem pointMatrices_one : pointMatrices D C 1 = 1 :=
  (D.realMatrixEquiv C).map_one

theorem pointMatrices_inv_mul (g : G) (τ : E →+* ℝ) :
    pointMatrices D C g⁻¹ τ * pointMatrices D C g τ = 1 := by
  have h := congrFun (pointMatrices_mul D C g⁻¹ g) τ
  rw [inv_mul_cancel, pointMatrices_one] at h
  exact h.symm

theorem pointMatrices_mul_inv (g : G) (τ : E →+* ℝ) :
    pointMatrices D C g τ * pointMatrices D C g⁻¹ τ = 1 := by
  have h := congrFun (pointMatrices_mul D C g g⁻¹) τ
  rw [mul_inv_cancel, pointMatrices_one] at h
  exact h.symm

theorem pointMatrices_mul_apply (g k : G) (τ : E →+* ℝ) :
    pointMatrices D C (g * k) τ = pointMatrices D C g τ * pointMatrices D C k τ :=
  congrFun (pointMatrices_mul D C g k) τ

/-- Two points commute exactly when their matrices commute at every place. -/
theorem commute_iff_pointMatrices (g k : G) :
    Commute g k ↔ ∀ τ, pointMatrices D C g τ * pointMatrices D C k τ =
      pointMatrices D C k τ * pointMatrices D C g τ := by
  change g * k = k * g ↔ _
  constructor
  · intro h τ
    rw [← pointMatrices_mul_apply, h, pointMatrices_mul_apply]
  · intro h
    apply pointMatrices_injective D C
    funext τ
    rw [pointMatrices_mul_apply, pointMatrices_mul_apply, h τ]

omit [IsScalarTower E F A] in
theorem multiplier_sq_normOne (x : G₁) : ((multiplier σ x.val : ℝˣ) : ℝ) ^ 2 = 1 := by
  have h : (multiplier σ x.val) ^ 2 = 1 := x.property
  have h2 := congrArg Units.val h
  rwa [Units.val_pow_eq_pow_val, Units.val_one] at h2

omit [IsScalarTower E F A] in
theorem abs_multiplier_normOne (x : G₁) : |((multiplier σ x.val : ℝˣ) : ℝ)| = 1 := by
  have h := multiplier_sq_normOne D x
  rw [← sq_abs] at h
  have h3 : (|((multiplier σ x.val : ℝˣ) : ℝ)| - 1) *
      (|((multiplier σ x.val : ℝˣ) : ℝ)| + 1) = 0 := by
    ring_nf
    linarith
  rcases mul_eq_zero.mp h3 with h4 | h4
  · linarith
  · linarith [abs_nonneg ((multiplier σ x.val : ℝˣ) : ℝ)]

omit [IsScalarTower E F A] in
/-- A point of the norm-one section is its own normalization. -/
theorem normalized_normOne (x : G₁) : normalized σ x.val = x := by
  apply Subtype.ext
  change (scalarPoint σ (scale σ x.val))⁻¹ * x.val = x.val
  rw [scale_normOne σ x, map_one, inv_one, one_mul]

omit [IsScalarTower E F A] in
theorem orbitalTest_normOne (x : G₁) (f : G → ℂ) :
    orbitalTest D x.val f = fun g : G₁ => f g.val := by
  funext g
  change f (scalarPoint σ (scale σ x.val) * g.val) = f g.val
  rw [scale_normOne σ x, map_one, one_mul]

theorem continuous_pointMatrices : Continuous (pointMatrices D C) := by
  have h : Continuous fun g : G => ((realPointMatrixUnit D C g : (((E →+* ℝ) →
      Matrix (Fin n) (Fin n) ℂ) × ℝ)ˣ) : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) × ℝ) :=
    Units.continuous_val.comp (isClosedEmbedding_realPointMatrixUnit D C).continuous
  exact continuous_fst.comp h

end Basic

section Compact

open scoped Matrix.Norms.Operator

/-- **Bounded closed sets of the norm-one section are compact.** -/
theorem isCompact_of_isClosed_of_norm_le {S : Set G₁} (hS : IsClosed S) (R : ℝ)
    (hb : ∀ x ∈ S, ‖pointMatrices D C x.val‖ ≤ R ∧ ‖pointMatrices D C x⁻¹.val‖ ≤ R) :
    IsCompact S := by
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℂ _
  set R' : ℝ := max R 1 with hR'
  let K : Set (((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) × ℝ) := Metric.closedBall 0 R'
  have hK : IsCompact K := isCompact_closedBall 0 R'
  let Ku : Set (((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) × ℝ)ˣ :=
    Units.embedProduct _ ⁻¹' (K ×ˢ (MulOpposite.op '' K))
  have hKu : IsCompact Ku :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage
      (hK.prod (hK.image MulOpposite.continuous_op))
  have hpre : IsCompact (realPointMatrixUnit D C ⁻¹' Ku) :=
    (isClosedEmbedding_realPointMatrixUnit D C).isCompact_preimage hKu
  have hemb := (isClosed_normOne σ).isClosedEmbedding_subtypeVal
  have hSc : IsClosed (Subtype.val '' S : Set G) := hemb.isClosedMap S hS
  have hmem : ∀ g : G₁, ‖pointMatrices D C g.val‖ ≤ R → ‖(((multiplier σ g.val : ℝˣ) : ℝ))‖ ≤ 1 →
      ((pointMatrices D C g.val, ((multiplier σ g.val : ℝˣ) : ℝ)) :
        ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) × ℝ) ∈ K := by
    intro g h1 h2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le (h1.trans (le_max_left _ _)) (h2.trans (le_max_right _ _))
  have hsub : (Subtype.val '' S : Set G) ⊆ realPointMatrixUnit D C ⁻¹' Ku := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := hb x hx
    refine ⟨hmem x h1 ?_, ?_⟩
    · rw [Real.norm_eq_abs, abs_multiplier_normOne D x]
    · refine ⟨((realPointMatrixUnit D C x.val)⁻¹ : (((E →+* ℝ) →
        Matrix (Fin n) (Fin n) ℂ) × ℝ)ˣ), ?_, rfl⟩
      rw [← map_inv]
      exact hmem x⁻¹ h2 (by rw [Real.norm_eq_abs, abs_multiplier_normOne D x⁻¹])
  have hcpt : IsCompact (Subtype.val '' S : Set G) := hpre.of_isClosed_subset hSc hsub
  exact hemb.isInducing.isCompact_iff.mpr hcpt

/-- A forward matrix bound suffices on the norm-one group, where the inverse is
the signature adjoint up to a sign. -/
theorem isCompact_of_isClosed_of_pointMatrices_norm_le {S : Set G₁} (hS : IsClosed S) (R : ℝ)
    (hb : ∀ x ∈ S, ‖pointMatrices D C x.val‖ ≤ R) : IsCompact S := by
  have : ProperSpace (Matrix (Fin n) (Fin n) ℂ) := FiniteDimensional.proper ℂ _
  let V := (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ
  let J := fun τ : E →+* ℝ => signatureMatrix n (if τ = C.distinguished then n - 1 else n)
  let adj : V → V := fun x τ => J τ * (x τ)ᴴ * J τ
  have hadj : Continuous adj := by
    change Continuous (fun x : V => fun τ => J τ * (x τ)ᴴ * J τ)
    exact continuous_pi fun τ => by fun_prop
  obtain ⟨R', hR'⟩ := (isCompact_closedBall (0 : V) R).exists_bound_of_continuousOn
    hadj.continuousOn
  apply isCompact_of_isClosed_of_norm_le D C hS (max R R')
  intro x hx
  refine ⟨(hb x hx).trans (le_max_left _ _), ?_⟩
  have h : adj (pointMatrices D C x.val) =
      (multiplier σ x.val : ℝ) • pointMatrices D C x⁻¹.val := by
    funext τ
    have he := congrFun (pointMatrices_similitude D C x.val) τ
    change pointMatrices D C x.val τ *
      signatureAdjoint n (if τ = C.distinguished then n - 1 else n) (pointMatrices D C x.val τ) =
        algebraMap ℝ (Matrix (Fin n) (Fin n) ℂ) (multiplier σ x.val : ℝ) at he
    rw [signatureAdjoint_eq] at he
    change adj (pointMatrices D C x.val) τ = _
    calc
      _ = (pointMatrices D C x.val⁻¹ τ * pointMatrices D C x.val τ) *
          adj (pointMatrices D C x.val) τ := by rw [pointMatrices_inv_mul, one_mul]
      _ = _ := by
        rw [mul_assoc, show pointMatrices D C x.val τ * adj (pointMatrices D C x.val) τ =
          _ from he, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one]
        rfl
  have hnorm := congrArg norm h
  rw [norm_smul, Real.norm_eq_abs, abs_multiplier_normOne D x, one_mul] at hnorm
  rw [← hnorm]
  exact (hR' _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hb x hx)).trans
    (le_max_right _ _)

end Compact

section Lift

/-- The group of placewise unitary matrices of the Harris forms. -/
abbrev PlacewiseUnitary :=
  ∀ τ : E →+* ℝ, signatureUnitary n (if τ = C.distinguished then n - 1 else n)

/-- Placewise unitary matrices as a unit of the matrix product algebra. -/
def placewiseUnitaryUnits : PlacewiseUnitary D C →* ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)ˣ :=
  MulEquiv.piUnits.symm.toMonoidHom.comp
    (MonoidHom.pi fun τ => (signatureUnitary n (if τ = C.distinguished then n - 1 else n)).subtype.comp
      (Pi.evalMonoidHom _ τ))

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
theorem placewiseUnitaryUnits_apply (k : PlacewiseUnitary D C) (τ : E →+* ℝ) :
    ((placewiseUnitaryUnits D C k : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)ˣ) :
      (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) τ = ((k τ : (Matrix (Fin n) (Fin n) ℂ)ˣ) :
        Matrix (Fin n) (Fin n) ℂ) := rfl

/-- The unit of `ℝ ⊗ A` carried to placewise unitary matrices. -/
def placewiseUnitaryAlgebraUnits : PlacewiseUnitary D C →* (ℝ ⊗[ℚ] A)ˣ :=
  (Units.map (D.realMatrixEquiv C).symm.toMonoidHom).comp (placewiseUnitaryUnits D C)

theorem placewiseUnitaryAlgebraUnits_mem (k : PlacewiseUnitary D C) :
    placewiseUnitaryAlgebraUnits D C k ∈ (AlgebraInvolution.baseChange σ ℝ).unitary := by
  let u := placewiseUnitaryUnits D C k
  have hu : (u : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) *
      harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished u = 1 := funext fun τ =>
    ((signatureAdjoint n (if τ = C.distinguished then n - 1 else n)).mem_unitary_iff
      (k τ).val).mp (k τ).property
  let e := D.realMatrixEquiv C
  have hv : e (placewiseUnitaryAlgebraUnits D C k : ℝ ⊗[ℚ] A) = (u : _) :=
    e.apply_symm_apply _
  apply ((AlgebraInvolution.baseChange σ ℝ).mem_unitary_iff _).mpr
  apply e.injective
  rw [map_mul, D.realMatrixEquiv_involution C, hv, map_one]
  exact hu

/-- **Lifting placewise unitary matrices** to points of the Harris group with multiplier
one. -/
def unitaryPointHom : PlacewiseUnitary D C →* G :=
  (AlgebraInvolution.baseChange σ ℝ).unitaryInclusion.comp
    ((placewiseUnitaryAlgebraUnits D C).codRestrict _ (placewiseUnitaryAlgebraUnits_mem D C))

theorem pointMatrices_unitaryPointHom (k : PlacewiseUnitary D C) (τ : E →+* ℝ) :
    pointMatrices D C (unitaryPointHom D C k) τ =
      ((k τ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) := by
  change (D.realMatrixEquiv C) ((D.realMatrixEquiv C).symm
    ((placewiseUnitaryUnits D C k : ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)ˣ) :
      (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)) τ = _
  rw [AlgEquiv.apply_symm_apply]
  rfl

theorem multiplier_unitaryPointHom (k : PlacewiseUnitary D C) :
    multiplier σ (unitaryPointHom D C k) = 1 := rfl

/-- The lift lands in the norm-one section. -/
def unitaryPoint : PlacewiseUnitary D C →* G₁ :=
  (unitaryPointHom D C).codRestrict _ fun k => by
    change (multiplier σ (unitaryPointHom D C k)) ^ 2 = 1
    rw [multiplier_unitaryPointHom, one_pow]

theorem pointMatrices_unitaryPoint (k : PlacewiseUnitary D C) (τ : E →+* ℝ) :
    pointMatrices D C (unitaryPoint D C k).val τ =
      ((k τ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ) :=
  pointMatrices_unitaryPointHom D C k τ

end Lift

section Frame

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "P" => pointMatrices D C
local notation "J" => fun τ => signatureMatrix n (if τ = C.distinguished then n - 1 else n)
local notation "c" => fun γ => ((multiplier σ γ : ℝˣ) : ℝ)

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
private theorem harris_rank_le (τ : E →+* ℝ) :
    n ≤ (if τ = C.distinguished then n - 1 else n) + 1 := by
  split <;> omega

/-- Placewise eigenframes of a non-elliptic semisimple Harris point. Their Gram matrices
have the standard hyperbolic pair at the distinguished place and are identities elsewhere. -/
structure NonEllipticFrame (γ : G) where
  basis : (E →+* ℝ) → Mˣ
  eigenvalue : (E →+* ℝ) → Fin n → ℂ
  intertwine : ∀ τ, P γ τ * (basis τ : M) = basis τ * diagonal (eigenvalue τ)
  gram : ∀ τ, (basis τ : M)ᴴ * J τ * basis τ = similitudeFrameGram (c γ) (eigenvalue τ)
  leftIndex : Fin n
  rightIndex : Fin n
  indices_ne : rightIndex ≠ leftIndex
  left_off : Complex.normSq (eigenvalue C.distinguished leftIndex) ≠ c γ
  right_off : Complex.normSq (eigenvalue C.distinguished rightIndex) ≠ c γ
  off_indices : ∀ k, Complex.normSq (eigenvalue C.distinguished k) ≠ c γ →
    k = leftIndex ∨ k = rightIndex

theorem nonempty_nonEllipticFrame {γ : G} (hγ : IsSemisimple D C γ)
    (he : ¬ IsElliptic D C γ) : Nonempty (NonEllipticFrame D C γ) := by
  obtain ⟨z, hz, hzoff⟩ := exists_root_distinguished_of_not_isElliptic D C hγ he
  choose U₀ d hd using fun τ => exists_eigenframe_of_isSemisimple _ (hγ τ)
  obtain ⟨i₀, hi₀⟩ := exists_eq_of_mem_charpoly_roots _ (hd C.distinguished) hz
  have h₀ : Complex.normSq (d C.distinguished i₀) ≠ c γ := hi₀ ▸ hzoff
  have hne (τ : E →+* ℝ) :
      n ≤ (if τ = C.distinguished then n - 1 else n) ∨ ∃ i, Complex.normSq (d τ i) ≠ c γ := by
    by_cases hτ : τ = C.distinguished
    · subst τ
      exact Or.inr ⟨i₀, h₀⟩
    · exact Or.inl (by simp [hτ])
  have hc : c γ ≠ 0 := (multiplier σ γ).ne_zero
  choose U hU hGram using fun τ => exists_similitudeFrame (harris_rank_le D C τ) hc
    (conjTranspose_pointMatrices_similitude D C γ τ) (U₀ τ) (hd τ) (hne τ)
  obtain ⟨i₁, h10, h₁, -, -, hS⟩ :=
    exists_hyperbolic_partner (harris_rank_le D C C.distinguished) hc
      (conjTranspose_pointMatrices_similitude D C γ C.distinguished) _ (hU C.distinguished) h₀
  exact ⟨⟨U, d, hU, hGram, i₀, i₁, h10, h₀, h₁, hS⟩⟩

end Frame

end Geometry

namespace NonEllipticFrame

variable {D C}

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "P" => pointMatrices D C
local notation "c" => fun γ => ((multiplier σ γ : ℝˣ) : ℝ)

variable {γ : AlgebraInvolution.Points D.rationalInvolution ℝ} (F₀ : NonEllipticFrame D C γ)

/-- A placewise diagonal matrix preserving the frame Gram matrices lifts to the
multiplier-one subgroup at the real points. -/
def diagonalPoint (d : (E →+* ℝ) → Fin n → ℂ) (hd : ∀ τ i, d τ i ≠ 0)
    (hGram : ∀ τ i j, similitudeFrameGram (c γ) (F₀.eigenvalue τ) i j ≠ 0 →
      star (d τ i) * d τ j = 1) : G₁ :=
  unitaryPoint D C fun τ =>
    let X := GroupScheme.GeneralLinear.diagonalMatrixUnits ℂ
      (fun i => Units.mk0 (d τ i) (hd τ i))
    ⟨F₀.basis τ * X * (F₀.basis τ)⁻¹,
      conj_mem_signatureUnitary_of_gram _ _ (F₀.gram τ) (by
        rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
        exact diagonal_conjTranspose_mul_mul_diagonal (hGram τ))⟩

theorem pointMatrices_diagonalPoint (d : (E →+* ℝ) → Fin n → ℂ) (hd) (hGram)
    (τ : E →+* ℝ) :
    P (F₀.diagonalPoint d hd hGram).val τ =
      F₀.basis τ * diagonal (d τ) * ((F₀.basis τ)⁻¹ : Mˣ).val := by
  rw [diagonalPoint, pointMatrices_unitaryPoint]
  change F₀.basis τ * (GroupScheme.GeneralLinear.diagonalMatrixUnits ℂ
    (fun i => Units.mk0 (d τ i) (hd τ i)) : M) * ((F₀.basis τ)⁻¹ : Mˣ).val = _
  rw [GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
  rfl

/-- The multiplier-one rotation of the self-paired eigenlines. -/
def rotation (s : ℝ) : G₁ :=
  F₀.diagonalPoint (fun τ => frameRotation (c γ) (F₀.eigenvalue τ) s)
    (fun _ _ => Complex.exp_ne_zero _)
    (fun τ => similitudeFrameGram_rotation (c γ) (F₀.eigenvalue τ) s)

theorem pointMatrices_rotation (s : ℝ) (τ : E →+* ℝ) :
    P (F₀.rotation s).val τ = F₀.basis τ *
      diagonal (frameRotation (c γ) (F₀.eigenvalue τ) s) * ((F₀.basis τ)⁻¹ : Mˣ).val :=
  F₀.pointMatrices_diagonalPoint _ _ _ τ

theorem multiplier_rotation (s : ℝ) : multiplier σ (F₀.rotation s).val = 1 := rfl

theorem rotation_zero : F₀.rotation 0 = 1 := by
  apply Subtype.ext
  apply pointMatrices_injective D C
  funext τ
  have hr : frameRotation (c γ) (F₀.eigenvalue τ) 0 = 1 :=
    funext (frameRotation_zero _ _)
  simp [F₀.pointMatrices_rotation, hr, pointMatrices_one]

/-- The product of two diagonal matrices conjugated by the same frame. -/
theorem conj_diagonal_mul_conj_diagonal (U : Mˣ) (d e : Fin n → ℂ) :
    (U * diagonal d * (U⁻¹ : Mˣ).val) * (U * diagonal e * (U⁻¹ : Mˣ).val) =
      U * diagonal (d * e) * (U⁻¹ : Mˣ).val := by
  calc
    _ = U * (diagonal d * diagonal e) * (U⁻¹ : Mˣ).val := by
      simp only [mul_assoc, Units.inv_mul_cancel_left]
    _ = _ := by rw [diagonal_mul_diagonal]; rfl

theorem rotation_inv (s : ℝ) : (F₀.rotation s)⁻¹ = F₀.rotation (-s) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  apply pointMatrices_injective D C
  funext τ
  change P ((F₀.rotation s).val * (F₀.rotation (-s)).val) τ = P 1 τ
  rw [pointMatrices_mul_apply, F₀.pointMatrices_rotation, F₀.pointMatrices_rotation,
    conj_diagonal_mul_conj_diagonal, pointMatrices_one]
  have h : frameRotation (c γ) (F₀.eigenvalue τ) s *
      frameRotation (c γ) (F₀.eigenvalue τ) (-s) = 1 := by
    funext i
    simp only [Pi.mul_apply, Pi.one_apply, frameRotation, neg_mul, Complex.ofReal_neg,
      ← Complex.exp_add]
    rw [add_neg_cancel, Complex.exp_zero]
  simp [h]

theorem continuous_rotation : Continuous F₀.rotation := by
  let B := ((E →+* ℝ) → M) × ℝ
  let e : G → B × Bᵐᵒᵖ := Units.embedProduct B ∘ realPointMatrixUnit D C
  have he := Units.isClosedEmbedding_embedProduct.isInducing.comp
    (isClosedEmbedding_realPointMatrixUnit D C).isInducing
  have hP : Continuous (fun s : ℝ => P (F₀.rotation s).val) := by
    apply continuous_pi
    intro τ
    simp only [F₀.pointMatrices_rotation]
    exact (continuous_const.mul
      (continuous_pi fun i => continuous_frameRotation _ _ i).matrix_diagonal).mul
      continuous_const
  apply continuous_induced_rng.mpr
  apply he.continuous_iff.mpr
  change Continuous (fun s : ℝ => e (F₀.rotation s).val)
  have h : ∀ s : ℝ, e (F₀.rotation s).val =
      ((P (F₀.rotation s).val, (1 : ℝ)), MulOpposite.op (P (F₀.rotation (-s)).val, (1 : ℝ))) := by
    intro s
    change ((↑(realPointMatrixUnit D C (F₀.rotation s).val) : B),
      MulOpposite.op (↑((realPointMatrixUnit D C (F₀.rotation s).val)⁻¹) : B)) = _
    rw [← map_inv]
    change ((P (F₀.rotation s).val, ((multiplier σ (F₀.rotation s).val : ℝˣ) : ℝ)),
      MulOpposite.op (P ((F₀.rotation s)⁻¹).val,
        ((multiplier σ ((F₀.rotation s)⁻¹).val : ℝˣ) : ℝ))) = _
    rw [F₀.rotation_inv, F₀.multiplier_rotation, F₀.multiplier_rotation]
    rfl
  simp only [h]
  exact (hP.prodMk continuous_const).prodMk (MulOpposite.continuous_op.comp
    ((hP.comp continuous_neg).prodMk continuous_const))

/-- The deformation of the original point at parameter `s`. -/
def deformed (s : ℝ) : G := γ * (F₀.rotation s).val

theorem multiplier_deformed (s : ℝ) : multiplier σ (F₀.deformed s) = multiplier σ γ := by
  simp [deformed, F₀.multiplier_rotation]

theorem scale_deformed (s : ℝ) : scale σ (F₀.deformed s) = scale σ γ := by
  apply Units.ext
  change Real.sqrt |(multiplier σ (F₀.deformed s) : ℝ)| = _
  rw [F₀.multiplier_deformed]
  rfl

theorem normalized_deformed (s : ℝ) :
    normalized σ (F₀.deformed s) = normalized σ γ * F₀.rotation s := by
  apply Subtype.ext
  change (scalarPoint σ (scale σ (F₀.deformed s)))⁻¹ * F₀.deformed s =
    ((scalarPoint σ (scale σ γ))⁻¹ * γ) * (F₀.rotation s).val
  rw [F₀.scale_deformed, deformed, mul_assoc]

theorem orbitalTest_deformed (s : ℝ) (f : G → ℂ) :
    orbitalTest D (F₀.deformed s) f = orbitalTest D γ f := by
  funext x
  rw [orbitalTest, orbitalTest, F₀.scale_deformed]

/-- Eigenvalues after the rotation. -/
def rotatedEigenvalue (s : ℝ) (τ : E →+* ℝ) (i : Fin n) : ℂ :=
  F₀.eigenvalue τ i * frameRotation (c γ) (F₀.eigenvalue τ) s i

theorem pointMatrices_deformed_conj (s : ℝ) (τ : E →+* ℝ) :
    P (F₀.deformed s) τ = F₀.basis τ * diagonal (F₀.rotatedEigenvalue s τ) *
      ((F₀.basis τ)⁻¹ : Mˣ).val := by
  rw [deformed, pointMatrices_mul_apply, F₀.pointMatrices_rotation,
    ← mul_assoc, ← mul_assoc, F₀.intertwine]
  calc
    _ = F₀.basis τ * (diagonal (F₀.eigenvalue τ) *
        diagonal (frameRotation (c γ) (F₀.eigenvalue τ) s)) *
        ((F₀.basis τ)⁻¹ : Mˣ).val := by simp only [mul_assoc]
    _ = _ := by rw [diagonal_mul_diagonal]; rfl

theorem deformed_intertwine (s : ℝ) (τ : E →+* ℝ) :
    P (F₀.deformed s) τ * (F₀.basis τ : M) = F₀.basis τ *
      diagonal (F₀.rotatedEigenvalue s τ) := by
  rw [F₀.pointMatrices_deformed_conj, mul_assoc, Units.inv_mul, mul_one]

theorem eventually_injective_rotatedEigenvalue :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ τ, Function.Injective (F₀.rotatedEigenvalue s τ) := by
  apply Filter.eventually_all.mpr
  intro τ
  exact eventually_injective_rotation (multiplier σ γ).ne_zero fun i j hij hd =>
    normSq_eq_of_eq_of_ne (harris_rank_le D C τ) (multiplier σ γ).ne_zero
      (conjTranspose_pointMatrices_similitude D C γ τ) _ (F₀.intertwine τ) hij hd

theorem isRegularSemisimple_deformed (s : ℝ)
    (hs : ∀ τ, Function.Injective (F₀.rotatedEigenvalue s τ)) :
    IsRegularSemisimple D C (F₀.deformed s) :=
  fun τ => charpoly_roots_nodup_of_frame _ (F₀.deformed_intertwine s τ) (hs τ)

theorem not_isElliptic_deformed (s : ℝ) : ¬ IsElliptic D C (F₀.deformed s) := by
  intro he
  have h := he C.distinguished _ (mem_charpoly_roots_of_frame _
    (F₀.deformed_intertwine s C.distinguished) F₀.leftIndex)
  rw [rotatedEigenvalue, Complex.normSq_mul, normSq_frameRotation, mul_one,
    F₀.multiplier_deformed] at h
  exact F₀.left_off h

theorem pointMatrices_conj (τ : E →+* ℝ) :
    P γ τ = F₀.basis τ * diagonal (F₀.eigenvalue τ) * ((F₀.basis τ)⁻¹ : Mˣ).val := by
  rw [← F₀.intertwine, mul_assoc, Units.mul_inv, mul_one]

theorem mem_sliceCentralizer_deformed_iff (s : ℝ) (x : G₁) :
    x ∈ sliceCentralizer D (F₀.deformed s) ↔
      ∀ τ i j, F₀.rotatedEigenvalue s τ i ≠ F₀.rotatedEigenvalue s τ j →
        (((F₀.basis τ)⁻¹ : Mˣ).val * P x.val τ * F₀.basis τ) i j = 0 := by
  rw [mem_sliceCentralizer_iff_commute, commute_iff_pointMatrices]
  exact forall_congr' fun τ => by
    rw [F₀.pointMatrices_deformed_conj, commute_conj_diagonal_iff]

theorem mem_sliceCentralizer_deformed_iff_diagonal (s : ℝ)
    (hs : ∀ τ, Function.Injective (F₀.rotatedEigenvalue s τ)) (x : G₁) :
    x ∈ sliceCentralizer D (F₀.deformed s) ↔
      ∀ τ i j, i ≠ j → (((F₀.basis τ)⁻¹ : Mˣ).val * P x.val τ * F₀.basis τ) i j = 0 := by
  rw [F₀.mem_sliceCentralizer_deformed_iff]
  exact forall_congr' fun τ => forall_congr' fun i => forall_congr' fun j =>
    imp_congr (not_congr (hs τ).eq_iff) Iff.rfl

theorem sliceCentralizer_deformed_eq (s t : ℝ)
    (hs : ∀ τ, Function.Injective (F₀.rotatedEigenvalue s τ))
    (ht : ∀ τ, Function.Injective (F₀.rotatedEigenvalue t τ)) :
    sliceCentralizer D (F₀.deformed s) = sliceCentralizer D (F₀.deformed t) := by
  ext x
  rw [F₀.mem_sliceCentralizer_deformed_iff_diagonal s hs,
    F₀.mem_sliceCentralizer_deformed_iff_diagonal t ht]

theorem sliceCentralizer_deformed_le (s : ℝ)
    (hs : ∀ τ, Function.Injective (F₀.rotatedEigenvalue s τ)) :
    sliceCentralizer D (F₀.deformed s) ≤ sliceCentralizer D γ := by
  intro x hx
  rw [mem_sliceCentralizer_iff_commute, commute_iff_pointMatrices]
  intro τ
  rw [F₀.pointMatrices_conj, commute_conj_diagonal_iff]
  exact fun i j hij => (F₀.mem_sliceCentralizer_deformed_iff_diagonal s hs x).mp hx τ i j
    (ne_of_apply_ne _ hij)

/-- Eigenvalues of the split torus on the two isotropic eigenlines. -/
def splitEigenvalue (r : ℝˣ) (τ : E →+* ℝ) (i : Fin n) : ℂ :=
  if τ = C.distinguished then splitDiagonal F₀.leftIndex F₀.rightIndex (r : ℝ) i else 1

theorem splitEigenvalue_distinguished (r : ℝˣ) :
    F₀.splitEigenvalue r C.distinguished = splitDiagonal F₀.leftIndex F₀.rightIndex (r : ℝ) := by
  funext i
  simp [splitEigenvalue]

theorem splitEigenvalue_of_ne (r : ℝˣ) {τ : E →+* ℝ} (hτ : τ ≠ C.distinguished) :
    F₀.splitEigenvalue r τ = 1 := by
  funext i
  simp [splitEigenvalue, hτ]

/-- Diagonal scaling by `r` and `r⁻¹` on the hyperbolic pair, and by `1` on its complement. -/
def splitPoint (r : ℝˣ) : G₁ :=
  F₀.diagonalPoint (F₀.splitEigenvalue r)
    (fun τ i => by
      have hr : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.ne_zero
      by_cases hτ : τ = C.distinguished
      · subst τ
        rw [F₀.splitEigenvalue_distinguished]
        unfold splitDiagonal
        split
        · exact hr
        · split
          · exact inv_ne_zero (star_ne_zero.mpr hr)
          · exact one_ne_zero
      · rw [F₀.splitEigenvalue_of_ne r hτ]
        exact one_ne_zero) (by
    intro τ i j hij
    by_cases hτ : τ = C.distinguished
    · subst τ
      rw [F₀.splitEigenvalue_distinguished]
      exact similitudeFrameGram_splitDiagonal F₀.indices_ne F₀.left_off F₀.right_off
        F₀.off_indices (Complex.ofReal_ne_zero.mpr r.ne_zero) i j hij
    · rw [F₀.splitEigenvalue_of_ne r hτ]
      simp)

theorem pointMatrices_splitPoint (r : ℝˣ) (τ : E →+* ℝ) :
    P (F₀.splitPoint r).val τ = F₀.basis τ * diagonal (F₀.splitEigenvalue r τ) *
      ((F₀.basis τ)⁻¹ : Mˣ).val :=
  F₀.pointMatrices_diagonalPoint _ _ _ τ

theorem splitPoint_inv (r : ℝˣ) : (F₀.splitPoint r)⁻¹ = F₀.splitPoint r⁻¹ := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  apply pointMatrices_injective D C
  funext τ
  change P ((F₀.splitPoint r).val * (F₀.splitPoint r⁻¹).val) τ = P 1 τ
  rw [pointMatrices_mul_apply, F₀.pointMatrices_splitPoint, F₀.pointMatrices_splitPoint,
    conj_diagonal_mul_conj_diagonal, pointMatrices_one]
  have hr : ((r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr r.ne_zero
  have h : F₀.splitEigenvalue r τ * F₀.splitEigenvalue r⁻¹ τ = 1 := by
    by_cases hτ : τ = C.distinguished
    · subst τ
      rw [F₀.splitEigenvalue_distinguished, F₀.splitEigenvalue_distinguished]
      funext i
      by_cases h₀ : i = F₀.leftIndex <;> by_cases h₁ : i = F₀.rightIndex <;>
        simp [Pi.mul_apply, splitDiagonal, h₀, h₁, hr, Units.val_inv_eq_inv_val,
          Complex.ofReal_inv, F₀.indices_ne]
    · simp [F₀.splitEigenvalue_of_ne r hτ, F₀.splitEigenvalue_of_ne r⁻¹ hτ]
  simp [h]

theorem splitPoint_mem_sliceCentralizer_deformed (r : ℝˣ) (s : ℝ) :
    F₀.splitPoint r ∈ sliceCentralizer D (F₀.deformed s) := by
  rw [F₀.mem_sliceCentralizer_deformed_iff]
  intro τ i j hij
  rw [F₀.pointMatrices_splitPoint]
  have h := ne_of_apply_ne _ hij
  simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
    using diagonal_apply_ne (d := F₀.splitEigenvalue r τ) h

theorem sliceCentralizer_le_splitPoint (r : ℝˣ) :
    sliceCentralizer D γ ≤ sliceCentralizer D (F₀.splitPoint r).val := by
  intro x hx
  rw [mem_sliceCentralizer_iff_commute, commute_iff_pointMatrices] at hx ⊢
  intro τ
  rw [F₀.pointMatrices_splitPoint]
  apply commute_conj_diagonal_of_commute (F₀.basis τ)
    (d := F₀.eigenvalue τ)
  · intro i j h
    by_cases e : i = j
    · rw [e]
    · by_cases hτ : τ = C.distinguished
      · subst τ
        have hi := normSq_eq_of_eq_of_ne (harris_rank_le D C C.distinguished)
          (multiplier σ γ).ne_zero (conjTranspose_pointMatrices_similitude D C γ C.distinguished)
          _ (F₀.intertwine C.distinguished) e h
        have hj := h ▸ hi
        have hi₀ : i ≠ F₀.leftIndex := fun e => F₀.left_off (e ▸ hi)
        have hi₁ : i ≠ F₀.rightIndex := fun e => F₀.right_off (e ▸ hi)
        have hj₀ : j ≠ F₀.leftIndex := fun e => F₀.left_off (e ▸ hj)
        have hj₁ : j ≠ F₀.rightIndex := fun e => F₀.right_off (e ▸ hj)
        rw [F₀.splitEigenvalue_distinguished,
          splitDiagonal_other hi₀ hi₁, splitDiagonal_other hj₀ hj₁]
      · rw [F₀.splitEigenvalue_of_ne r hτ]
        rfl
  · rw [← F₀.pointMatrices_conj]
    exact hx τ

end NonEllipticFrame

end Langlands.Shimura.KottwitzReal
