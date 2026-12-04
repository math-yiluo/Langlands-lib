import Langlands.Shimura.PEL.HarrisKottwitzStableInvariants
import Langlands.Shimura.PEL.HarrisKottwitzTraceHaarTransport
import Langlands.Geometry.Manifold.AdaptedCasimirAssembly

/-! # The trace normalization on the definite centralizer -/

noncomputable section

open NumberField Algebra NormedSpace MeasureTheory MeasureTheory.Measure
open Langlands.LinearLieGroup
open scoped BigOperators Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} [Field E] [NumberField E] [NumberField.IsTotallyReal E] {n : ℕ}

local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → M₀)
local notation "s" => AlgebraInvolution.pi fun _ : I => signatureAdjoint n n

/-- The pointwise unit groups realized as units in the product matrix algebra. -/
def definitePointUnit : CompactUnitaryPoints E n →* Mˣ where
  toFun g := MulEquiv.piUnits.symm fun i => (g i).val
  map_one' := MulEquiv.piUnits.symm.map_one
  map_mul' g h := MulEquiv.piUnits.symm.map_mul (fun i => (g i).val) (fun i => (h i).val)

private theorem definitePointUnit_injective :
    Function.Injective (definitePointUnit (E := E) (n := n)) := by
  intro x y he
  apply funext
  intro i
  exact Subtype.ext (congrFun (MulEquiv.piUnits.symm.injective he) i)

private theorem continuous_definitePointUnit :
    Continuous (definitePointUnit (E := E) (n := n)) :=
  ContinuousMulEquiv.piUnits.symm.continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))

variable (δ : CompactUnitaryPoints E n)

local notation "g" => definitePointUnit δ
local notation "H" => compactCentralizer δ
private abbrev compactCentralizerUnit : H →* Mˣ := definitePointUnit.comp
  (Subgroup.centralizer ({δ} : Set (CompactUnitaryPoints E n))).subtype
local notation "J" => (compactCentralizerUnit δ).range
local notation "V" => skewCommutant s (g : M)

private theorem isClosed_compactCentralizerUnit : IsClosed (J : Set Mˣ) := by
  letI : CompactSpace H := compactSpace_compactCentralizer δ
  exact (isCompact_range (continuous_definitePointUnit.comp continuous_subtype_val)).isClosed

private def compactCentralizerEquiv : H ≃ₜ* J := by
  letI : CompactSpace H := compactSpace_compactCentralizer δ
  let f := compactCentralizerUnit δ
  let e := MulEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => Subtype.ext (definitePointUnit_injective (congrArg Subtype.val h)),
      f.rangeRestrict_surjective⟩
  have he : Continuous e :=
    (continuous_definitePointUnit.comp continuous_subtype_val).subtype_mk _
  exact ⟨e, he, he.continuous_symm_of_equiv_compact_to_t2⟩

private theorem mem_compactCentralizerUnit_iff (U : Mˣ) :
    U ∈ J ↔ U.val * s U.val = 1 ∧ Commute U.val (g : M) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨funext (fun i => ?_), ?_⟩
    · exact (signatureAdjoint n n).mem_unitary_iff (x.val i).val |>.mp (x.val i).property
    · exact congrArg Units.val
        (((Subgroup.mem_centralizer_singleton_iff.mp x.property) :
          x.val * δ = δ * x.val) |> congrArg definitePointUnit)
  · rintro ⟨hU, hc⟩
    let x : CompactUnitaryPoints E n := fun i =>
      ⟨MulEquiv.piUnits U i, ((signatureAdjoint n n).mem_unitary_iff _).mpr (congrFun hU i)⟩
    have hx : definitePointUnit x = U := MulEquiv.piUnits.symm_apply_apply U
    have hxδ : x ∈ Subgroup.centralizer ({δ} : Set (CompactUnitaryPoints E n)) := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      apply definitePointUnit_injective
      rw [map_mul, map_mul, hx]
      exact Units.ext hc.eq
    exact ⟨⟨x, hxδ⟩, hx⟩

local notation "L" => lieSubmodule J (isClosed_compactCentralizerUnit δ)

private theorem compactCentralizerLie_eq : L = V := by
  ext X
  refine (mem_lieSubmodule _).trans ?_
  change (∀ t : ℝ, expUnit M (t • X) ∈ J) ↔ s X = -X ∧ Commute X (g : M)
  simp only [mem_compactCentralizerUnit_iff]
  constructor
  · intro hX
    have hd : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
      have h := hasDerivAt_exp_smul_const X (0 : ℝ)
      simp only [zero_smul, exp_zero, one_mul] at h
      exact h
    have hs : HasDerivAt (fun t : ℝ => s (exp (t • X))) (s X) 0 := by
      have h := (AlgebraInvolution.pi fun _ : I => signatureAdjoint n n).linear.toContinuousLinearMap
        |>.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
      exact h
    have hde : HasDerivAt (fun t : ℝ => exp (t • X) * s (exp (t • X))) (X + s X) 0 := by
      have h := hd.mul hs
      simp only [zero_smul, exp_zero, AlgebraInvolution.apply_one, mul_one, one_mul] at h
      exact h
    have he (t : ℝ) : exp (t • X) * s (exp (t • X)) = 1 := (hX t).1
    rw [funext he] at hde
    have hdL := hd.mul_const (g : M)
    have hdR := hd.const_mul (g : M)
    have hc (t : ℝ) : exp (t • X) * (g : M) = (g : M) * exp (t • X) := (hX t).2.eq
    rw [funext hc] at hdL
    exact ⟨eq_neg_of_add_eq_zero_right (hde.unique (hasDerivAt_const _ _)), hdL.unique hdR⟩
  · rintro ⟨hs, hc⟩ t
    simp only [coe_expUnit]
    refine ⟨?_, (hc.smul_left t).exp_left⟩
    rw [AlgebraInvolution.apply_exp, AlgebraInvolution.apply_smul, hs, smul_neg,
      ← exp_add_of_commute (Commute.refl (t • X)).neg_right, add_neg_cancel, exp_zero]

/-- The real product trace is nondegenerate on the definite skew-adjoint commutant. -/
theorem productMatrixTraceForm_nondegenerate_definite :
    ((productMatrixTraceForm : LinearMap.BilinForm ℝ M).restrict V).Nondegenerate := by
  classical
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro X hX
  have h := hX X
  change productMatrixTraceForm X.val X.val = 0 at h
  have hx (τ : I) : (X.val τ).conjTranspose = -(X.val τ) := by
    have hc := (mem_productSkewCommutant_iff (fun _ : I => n) (g : M) X.val).mp X.property τ
    simpa only [signatureAdjoint_self_apply, Matrix.star_eq_conjTranspose] using hc.1
  have he (τ : I) : (Matrix.trace (X.val τ * X.val τ)).re =
      -(∑ i, ∑ j, ‖X.val τ i j‖ ^ 2) := by
    have ht := Langlands.Geometry.Manifold.AdaptedCasimirAssembly.re_trace_mul_conjTranspose
      (X.val τ)
    rw [hx, mul_neg, Matrix.trace_neg, map_neg] at ht
    exact neg_eq_iff_eq_neg.mp ht
  rw [productMatrixTraceForm_apply] at h
  simp only [he, Finset.sum_neg_distrib, neg_eq_zero] at h
  have h₁ := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun τ : I => ∑ i, ∑ j, ‖X.val τ i j‖ ^ 2)
    (fun τ (_ : τ ∈ Finset.univ) => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      sq_nonneg ‖X.val τ i j‖)).mp h
  apply Subtype.ext
  funext τ
  ext i j
  have h₂ := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun i : Fin n => ∑ j, ‖X.val τ i j‖ ^ 2)
    (fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j _ => sq_nonneg ‖X.val τ i j‖)).mp
      (h₁ τ (Finset.mem_univ _)) i (Finset.mem_univ _)
  have h₃ := (Finset.sum_eq_zero_iff_of_nonneg
    (f := fun j : Fin n => ‖X.val τ i j‖ ^ 2)
    (fun j (_ : j ∈ Finset.univ) => sq_nonneg ‖X.val τ i j‖)).mp
      h₂ j (Finset.mem_univ _)
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h₃)

/-- Every definite centralizer has trace-normalized Haar measure. -/
theorem exists_normalized_compactCentralizerHaar :
    ∃ η : Measure H, IsHaarMeasure η ∧
      HasTraceDensity η (fun x => (definitePointUnit x.val : M)) V 1 := by
  letI : BorelSpace H := ⟨rfl⟩
  let h := isExpLieAlgebra_of_isClosed J (isClosed_compactCentralizerUnit δ)
  let e := LinearEquiv.ofEq L V (compactCentralizerLie_eq δ)
  obtain ⟨η, hη, _, hden⟩ :=
    exists_normalized_traceHaar_borel h (compactCentralizerEquiv δ) (AlgHom.id ℝ M) e
      (fun _ _ he => Subtype.ext (Units.ext he)) (fun _ => rfl)
      (productMatrixTraceForm_nondegenerate_definite δ)
  exact ⟨η, hη, hden⟩

variable {F : Type v} {A : Type w}
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The compact form of an elliptic centralizer has Haar measure with the
same trace density scale one as the real centralizer. -/
theorem nonempty_normalized_compactFormMeasure
    (γ : AlgebraInvolution.Points D.rationalInvolution ℝ) (he : IsElliptic D C γ) :
    Nonempty (CompactFormMeasure D C γ 1) := by
  obtain ⟨δ, hs⟩ := harrisKottwitzCompactSpectrum D C γ he
  obtain ⟨η, hη, hd⟩ := exists_normalized_compactCentralizerHaar δ
  letI : IsHaarMeasure η := hη
  exact ⟨{
    point := δ
    spectrum := hs
    measure := η
    haar := hη
    normalizedDensity := hd
    volume_pos := compactCentralizer_volume_pos δ η }⟩

end Langlands.Shimura.KottwitzReal
