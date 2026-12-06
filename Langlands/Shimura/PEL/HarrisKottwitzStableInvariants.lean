import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.ComplexGroupSplitting
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.Shimura.Unitary.DefinitePositivity
import Langlands.Representation.Archimedean.ComplexDuality.UnitaryHaar
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic

/-! # Matrix invariants of Harris stable conjugacy -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped TensorProduct BigOperators Polynomial Pointwise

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

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Gℂ" => AlgebraInvolution.Points σ ℂ
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private abbrev realToComplex : G →* Gℂ :=
  AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)

private def complexPlace (τ : E →+* ℝ) : Gℂ →* Mˣ :=
  ((Pi.evalMonoidHom (fun _ : E →+* ℝ => Mˣ) τ).comp
    (MonoidHom.fst _ _)).comp (C.scalarGroupSplitting D.totallyRealBasis ℂ).toMonoidHom

private theorem complexPlace_realToComplex (γ : G) (τ : E →+* ℝ) :
    (complexPlace D C τ (realToComplex D γ) : M) = pointMatrices D C γ τ := by
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  have h (x : ℝ ⊗[ℚ] A) :
      (C.scalarMatrixEquiv D.totallyRealBasis ℂ (AlgebraInvolution.changeCoefficients j x) τ).1 =
        D.realMatrixEquiv C x τ := by
    induction x using TensorProduct.inductionOn with
    | tmul r a =>
      rw [AlgebraInvolution.changeCoefficients_tmul, C.scalarMatrixEquiv_tmul]
      have hsmul : r ⊗ₜ[ℚ] a = r • ((1 : ℝ) ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, map_smul]
      change (r : ℂ) • (C.evaluation a τ).map (algebraMap ℂ ℂ) =
        r • C.realMatrixEquiv D.totallyRealBasis ((1 : ℝ) ⊗ₜ[ℚ] a) τ
      rw [C.realMatrixEquiv_one_tmul]
      ext i k
      simp [Matrix.smul_apply, Complex.real_smul]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply, Prod.fst_add, hx, hy]
  unfold complexPlace
  change (((C.scalarGroupSplitting D.totallyRealBasis ℂ) (realToComplex D γ)).1 τ : M) =
    pointMatrices D C γ τ
  exact h γ.realElement

/-- Stable conjugacy preserves the common real multiplier. -/
theorem multiplier_eq_of_isStablyConjugate {γ δ : G} (h : IsStablyConjugate D γ δ) :
    multiplier σ γ = multiplier σ δ := by
  change IsConj (realToComplex D γ) (realToComplex D δ) at h
  have h₀ := isConj_iff_eq.mp ((AlgebraInvolution.Points.multiplier σ ℂ).map_isConj h)
  apply Units.ext
  apply Complex.ofReal_injective
  exact congrArg (fun r : ℂˣ => (r : ℂ)) h₀

/-- The placewise unit underlying the matrix of a Harris point. -/
def pointMatrixUnitAt (γ : G) (τ : E →+* ℝ) : Mˣ :=
  MulEquiv.piUnits (Units.map (D.realMatrixEquiv C).toMonoidHom γ.val.1) τ

@[simp] theorem pointMatrixUnitAt_val (γ : G) (τ : E →+* ℝ) :
    (pointMatrixUnitAt D C γ τ : M) = pointMatrices D C γ τ :=
  rfl

/-- The complex splitting keeps the matrices of a real point and extends
its multiplier from real to complex units. -/
theorem scalarGroupSplitting_pointsMap_real (γ : G) :
    (C.scalarGroupSplitting D.totallyRealBasis ℂ)
      (AlgebraInvolution.pointsMap σ ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) γ) =
      ((fun τ => pointMatrixUnitAt D C γ τ),
        Units.map Complex.ofRealHom.toMonoidHom (multiplier σ γ)) := by
  apply Prod.ext
  · funext τ
    exact Units.ext (complexPlace_realToComplex D C γ τ)
  · exact Units.ext rfl

/-- Stable conjugacy gives complex matrix conjugacy at every real place. -/
theorem isConj_pointMatrixUnitAt_of_isStablyConjugate {γ δ : G}
    (h : IsStablyConjugate D γ δ) (τ : E →+* ℝ) :
    IsConj (pointMatrixUnitAt D C γ τ) (pointMatrixUnitAt D C δ τ) := by
  have he (x : G) : complexPlace D C τ (realToComplex D x) = pointMatrixUnitAt D C x τ :=
    Units.ext (complexPlace_realToComplex D C x τ)
  change IsConj (realToComplex D γ) (realToComplex D δ) at h
  simpa only [he] using (complexPlace D C τ).map_isConj h

/-- Semisimplicity is constant on a Harris stable class. -/
theorem isSemisimple_of_isStablyConjugate {γ δ : G}
    (h : IsStablyConjugate D γ δ) (hγ : IsSemisimple D C γ) : IsSemisimple D C δ := by
  intro τ
  obtain ⟨k, hk⟩ := isConj_iff.mp (isConj_pointMatrixUnitAt_of_isStablyConjugate D C h τ)
  have he := mul_inv_eq_iff_eq_mul.mp hk
  let w := Units.map Matrix.toLinAlgEquiv'.toMonoidHom k
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv w
  have hlin : e.toLinearMap ∘ₗ (pointMatrices D C γ τ).toLin' =
      (pointMatrices D C δ τ).toLin' ∘ₗ e.toLinearMap := by
    change Matrix.toLinAlgEquiv' (k : M) * Matrix.toLinAlgEquiv' (pointMatrices D C γ τ) =
      Matrix.toLinAlgEquiv' (pointMatrices D C δ τ) * Matrix.toLinAlgEquiv' (k : M)
    have he' := congrArg (fun u : Mˣ => Matrix.toLinAlgEquiv' (u : M)) he
    simpa only [Units.val_mul, map_mul, pointMatrixUnitAt_val] using he'
  exact (LinearEquiv.isSemisimple_iff _ _ e hlin).mp (hγ τ)

/-- Stable conjugacy preserves the placewise characteristic polynomials in the
Harris real charts. -/
theorem charpoly_eq_of_isStablyConjugate {γ δ : G} (h : IsStablyConjugate D γ δ)
    (τ : E →+* ℝ) : (pointMatrices D C γ τ).charpoly = (pointMatrices D C δ τ).charpoly := by
  change IsConj (realToComplex D γ) (realToComplex D δ) at h
  obtain ⟨s, hs⟩ := isConj_iff.mp ((complexPlace D C τ).map_isConj h)
  have hp := congrArg (fun m : Mˣ => (m : M).charpoly) hs
  change ((s : M) * (complexPlace D C τ (realToComplex D γ) : M) *
    ((s⁻¹ : Mˣ) : M)).charpoly = (complexPlace D C τ (realToComplex D δ) : M).charpoly at hp
  rw [Matrix.coe_units_inv, Matrix.charpoly_units_conj] at hp
  simpa only [complexPlace_realToComplex] using hp

/-- The spectral ellipticity criterion is constant on a stable class. -/
theorem isElliptic_iff_of_isStablyConjugate {γ δ : G} (h : IsStablyConjugate D γ δ) :
    IsElliptic D C γ ↔ IsElliptic D C δ := by
  unfold IsElliptic
  simp only [charpoly_eq_of_isStablyConjugate D C h, multiplier_eq_of_isStablyConjugate D h]

/-- The orbital centralizer is closed in the norm-one group. -/
theorem isClosed_sliceCentralizer (γ : G) :
    IsClosed (sliceCentralizer D γ : Set (normOne σ)) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  change IsClosed {g : normOne σ | g⁻¹ * normalized σ γ * g = normalized σ γ}
  exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const

theorem pointMatrices_normalized (γ : G) (τ : E →+* ℝ) :
    pointMatrices D C (normalized σ γ).val τ =
      (scale σ γ : ℝ)⁻¹ • pointMatrices D C γ τ := by
  unfold pointMatrices
  change D.realMatrixEquiv C ((scalarPoint σ (scale σ γ))⁻¹ * γ).realElement τ = _
  rw [← map_inv, AlgebraInvolution.Points.realElement_mul]
  change D.realMatrixEquiv C (algebraMap ℝ (ℝ ⊗[ℚ] A)
      (((scale σ γ)⁻¹ : ℝˣ) : ℝ) * γ.realElement) τ = _
  rw [← Algebra.smul_def, Units.val_inv_eq_inv_val, map_smul]
  rfl

theorem normSq_root_normalized_of_isElliptic {γ : G} (h : IsElliptic D C γ)
    {τ : E →+* ℝ} {z : ℂ}
    (hz : z ∈ (pointMatrices D C (normalized σ γ).val τ).charpoly.roots) :
    Complex.normSq z = 1 := by
  let r : ℂˣ := Units.map Complex.ofRealHom.toMonoidHom (scale σ γ)
  have hnorm : pointMatrices D C (normalized σ γ).val τ = r⁻¹ • pointMatrices D C γ τ := by
    rw [pointMatrices_normalized, Units.smul_def, Units.val_inv_eq_inv_val,
      RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_inv (K := ℂ)] <;> rfl
  have hspec : z ∈ spectrum ℂ (r⁻¹ • pointMatrices D C γ τ) := by
    rw [← hnorm, Matrix.mem_spectrum_iff_isRoot_charpoly]
    exact (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mp hz
  rw [spectrum.unit_smul_eq_smul] at hspec
  obtain ⟨w, hw, rfl⟩ := Set.mem_smul_set.mp hspec
  have hwroot : w ∈ (pointMatrices D C γ τ).charpoly.roots :=
    (Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hw)
  have hν := h τ w hwroot
  have hscale : (scale σ γ : ℝ) ^ 2 = (multiplier σ γ : ℝ) := by
    change (Real.sqrt |(multiplier σ γ : ℝ)|) ^ 2 = _
    rw [Real.sq_sqrt (abs_nonneg _), abs_of_nonneg (hν ▸ Complex.normSq_nonneg w)]
  change Complex.normSq (((r⁻¹ : ℂˣ) : ℂ) * w) = 1
  rw [Complex.normSq_mul, Units.val_inv_eq_inv_val, Complex.normSq_inv]
  change (Complex.normSq ((scale σ γ : ℝ) : ℂ))⁻¹ * Complex.normSq w = 1
  rw [Complex.normSq_ofReal, ← pow_two, hscale, hν, inv_mul_cancel₀ (multiplier σ γ).ne_zero]

private theorem exists_root_list (p : ℂ[X]) {m : ℕ} (hm : p.natDegree = m) :
    ∃ d : Fin m → ℂ, ((List.ofFn d : List ℂ) : Multiset ℂ) = p.roots := by
  classical
  let xs := p.roots.toList
  have hx : xs.length = m := (Multiset.length_toList p.roots).trans
    ((IsAlgClosed.splits p).natDegree_eq_card_roots.symm.trans hm)
  cases hx
  exact ⟨xs.get, by rw [List.ofFn_get]; exact Multiset.coe_toList p.roots⟩

private theorem exists_definiteUnitary_charpoly (x : M)
    (h : ∀ z ∈ x.charpoly.roots, Complex.normSq z = 1) :
    ∃ g : signatureUnitary n n, (g.val : M).charpoly = x.charpoly := by
  classical
  have hx : x.charpoly.natDegree = n := by simp
  obtain ⟨d, hd⟩ := exists_root_list x.charpoly hx
  have hd' (i : Fin n) : Complex.normSq (d i) = 1 := by
    apply h
    rw [← hd, Multiset.mem_coe, List.mem_ofFn']
    exact ⟨i, rfl⟩
  have hu : Matrix.diagonal d ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    simp [Complex.mul_conj, hd' i]
  let g : Mˣ := Unitary.toUnits ⟨Matrix.diagonal d, hu⟩
  have hg : g ∈ signatureUnitary n n := by
    change g ∈ (signatureAdjoint n n).unitary
    rw [(signatureAdjoint n n).mem_unitary_iff, signatureAdjoint_self_apply]
    exact Matrix.mem_unitaryGroup_iff.mp hu
  refine ⟨⟨g, hg⟩, ?_⟩
  change (Matrix.diagonal d).charpoly = x.charpoly
  rw [Matrix.charpoly_diagonal,
    (IsAlgClosed.splits x.charpoly).eq_prod_roots_of_monic (Matrix.charpoly_monic x), ← hd,
    Multiset.map_coe, Multiset.prod_coe, List.map_ofFn, List.prod_ofFn]
  rfl

/-- Every normalized elliptic point has a placewise definite unitary point
with the same characteristic polynomials, with multiplicities. -/
def HarrisKottwitzCompactSpectrumStatement : Prop :=
  ∀ γ : G, IsElliptic D C γ →
    ∃ δ : CompactUnitaryPoints E n, ∀ τ,
      ((δ τ).val : M).charpoly = (pointMatrices D C (normalized σ γ).val τ).charpoly

theorem harrisKottwitzCompactSpectrum : HarrisKottwitzCompactSpectrumStatement D C := by
  intro γ h
  choose δ hδ using fun τ : E →+* ℝ =>
    exists_definiteUnitary_charpoly (pointMatrices D C (normalized σ γ).val τ)
      (fun _ hz => normSq_root_normalized_of_isElliptic D C h hz)
  exact ⟨δ, hδ⟩

open Langlands.Archimedean in
private theorem compactSpace_signatureUnitary_definite (m : ℕ) :
    CompactSpace (signatureUnitary m m) := by
  have he : signatureUnitary m m = unitaryCompact ℂ m := by
    ext g
    change g ∈ (signatureAdjoint m m).unitary ↔ g ∈ unitaryCompact ℂ m
    rw [(signatureAdjoint m m).mem_unitary_iff, signatureAdjoint_self_apply]
    exact Matrix.mem_unitaryGroup_iff.symm
  rw [he]
  infer_instance

/-- The centralizer in the definite model is compact. -/
theorem compactSpace_compactCentralizer (δ : CompactUnitaryPoints E n) :
    CompactSpace (compactCentralizer δ) := by
  let : CompactSpace (signatureUnitary n n) := compactSpace_signatureUnitary_definite n
  have h : IsClosed (compactCentralizer δ : Set (CompactUnitaryPoints E n)) :=
    Set.isClosed_centralizer _
  exact isCompact_iff_compactSpace.mp h.isCompact

/-- A Haar measure on the definite model's centralizer has positive finite mass. -/
theorem compactCentralizer_volume_pos (δ : CompactUnitaryPoints E n)
    (μ : Measure (compactCentralizer δ)) [IsHaarMeasure μ] : 0 < (μ Set.univ).toReal := by
  let : CompactSpace (compactCentralizer δ) := compactSpace_compactCentralizer δ
  exact ENNReal.toReal_pos (measure_univ_pos.mpr (NeZero.ne μ)).ne'
    (isCompact_univ.measure_lt_top).ne

end Langlands.Shimura.KottwitzReal
