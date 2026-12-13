import Langlands.Shimura.Unitary.HarrisClozelSignaturePlaceChart

/-! # A real place of the fixed field from a root on the unit circle -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false

open NumberField Langlands.JacquetLanglands Langlands.CentralSimple
open scoped TensorProduct ComplexConjugate

namespace Langlands.Shimura.HarrisClozel

open AlgebraInvolution

section Root


variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F]
  [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  (σ : SecondKindInvolution E F A) (δ : Aˣ)

set_option hygiene false in
local notation "s" => σ.involution
set_option hygiene false in
local notation "a" => (s).twistedNorm δ
set_option hygiene false in
local notation "C" => (s).normCentralizer δ
set_option hygiene false in
local notation "CF" => Subalgebra.centralizer F {(a).val}


private local instance : Algebra F C := regularNormCentralizerCMAlgebra σ δ
private local instance : IsScalarTower E F C where
  smul_assoc x y z := Subtype.ext (smul_assoc x y z.val)
private local instance : FiniteDimensional F C :=
  FiniteDimensional.of_injective (CF).val.toLinearMap Subtype.val_injective

variable [hreg : Fact (IsRegular F A (σ.involution.twistedNorm δ))]

private local instance : Field C := regularNormCentralizerField σ δ hreg.out
private local instance : FiniteDimensional E C := regularNormCentralizer_finite σ δ

set_option hygiene false in
local notation "C₀" => regularNormFixedField σ δ

private local instance : NumberField C₀ := NumberField.of_module_finite E _

/-- The twisted norm as an element of its centralizer algebra. -/
def normCentralizerGenerator : C :=
  ⟨(a).val, ((s).mem_normCentralizer_iff δ _).mpr (Commute.refl _)⟩

set_option hygiene false in
local notation "b" => normCentralizerGenerator σ δ

private theorem conjugation_generator : regularNormCentralizerConjugation σ δ b = (b)⁻¹ := by
  apply Subtype.ext
  change (s).twistLinear δ (a).val = (a).val⁻¹
  rw [twistLinear_twistedNorm, Units.val_inv_eq_inv_val]

private theorem complexEmbedding_conjugation [Algebra F ℂ] (j : C →ₐ[F] ℂ)
    (hj : ‖j b‖ = 1) (x : C) :
    j (regularNormCentralizerConjugation σ δ x) = conj (j x) := by
  let r := regularNormCentralizerConjugation σ δ
  have hscalar (t : F) : r (algebraMap F C t) = algebraMap F C (cmConjugation E F t) :=
    normCentralizerInvolution_onCM σ δ t
  have hgen : j (r b) = conj (j b) := by
    rw [show r b = (b)⁻¹ from conjugation_generator σ δ, map_inv₀, Complex.inv_eq_conj hj]
  obtain ⟨p, hp⟩ := exists_sum_pow_of_commute_regular_division F A hreg.out
    (((s).mem_normCentralizer_iff δ _).mp x.2)
  have hx : x = ∑ i, algebraMap F C (p i) * (b) ^ (i : ℕ) := by
    apply Subtype.ext
    change (CF).val x = (CF).val _
    rw [_root_.map_sum]
    refine hp.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [_root_.map_mul, _root_.map_pow, Algebra.smul_def]
    rfl
  change j (r x) = _
  rw [hx, _root_.map_sum, _root_.map_sum, _root_.map_sum, _root_.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [_root_.map_mul, _root_.map_pow, hscalar, hgen, AlgHom.commutes,
    embedding_cmConjugation, Complex.star_def]

/-- A root of modulus one in a complex embedding of the CM field produces
a real place of the fixed field above the same base place. -/
theorem exists_regularNormFixedField_realPlace_of_root (φ : F →+* ℂ) (z : ℂ)
    (hz : z ∈ ((reducedCharpoly F A (a).val).map φ).roots) (hn : ‖z‖ = 1) :
    ∃ w : NumberField.InfinitePlace C₀, w.IsReal ∧
      (NumberField.InfinitePlace.mk φ).comap (algebraMap E F) = infinitePlaceBelow (K := E) w := by
  let _ : Algebra F ℂ := φ.toAlgebra
  have hmin : minpoly F b = reducedCharpoly F A (a).val := by
    rw [reducedCharpoly_eq_minpoly_of_separable F A _ hreg.out]
    exact (minpoly.algHom_eq (CF).val Subtype.val_injective b).symm
  have he : Polynomial.aeval z (minpoly F b) = 0 := by
    rw [hmin, Polynomial.aeval_def, ← Polynomial.eval_map]
    exact Polynomial.isRoot_of_mem_roots hz
  obtain ⟨j, hj⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun x : C => ⟨IsIntegral.of_finite F x, IsAlgClosed.splits _⟩) he
  let ψ : C₀ →+* ℂ := j.toRingHom.comp (C₀).val.toRingHom
  refine ⟨NumberField.InfinitePlace.mk ψ, NumberField.InfinitePlace.isReal_mk_iff.mpr ?_, ?_⟩
  · apply ComplexEmbedding.isReal_iff.mpr
    ext x
    rw [ComplexEmbedding.conjugate_coe_eq]
    change conj (j x.val) = j x.val
    rw [← complexEmbedding_conjugation σ δ j (hj.symm ▸ hn) x.val,
      (mem_regularNormFixedField σ δ x.val).mp x.property]
  · ext x
    change ‖φ (algebraMap E F x)‖ = ‖j (algebraMap E C x)‖
    rw [IsScalarTower.algebraMap_apply E F C, j.commutes]
    rfl

end Root

open MeasureTheory Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Shimura.ClozelRealPlace
open scoped CategoryTheory.MonObj

attribute [local instance] complexGroup_borelSpace

/-- The characteristic polynomial has at least one root on the unit circle. -/
def HasUnitCircleRoot {n : ℕ} (g : ComplexGroup n) : Prop :=
  ∃ z ∈ (matrixOf g).charpoly.roots, ‖z‖ = 1

theorem hasUnitCircleRoot_of_elliptic {n : ℕ} (hn : 0 < n) {g : ComplexGroup n}
    (hg : IsElliptic g) : HasUnitCircleRoot g := by
  have h : 0 < (matrixOf g).charpoly.roots.card := by
    rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact hn
  obtain ⟨z, hz⟩ := Multiset.card_pos_iff_exists_mem.mp h
  exact ⟨z, hz, hg z hz⟩

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  (δ : Aˣ) [Fact (JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ))]
  (τ : E →+* ℝ)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "vτ" => NumberField.InfinitePlace.mk (Φ τ)

private local instance : FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

/-- A unit-circle eigenvalue of the signature chart gives a real place of the fixed field. -/
theorem exists_regularNormFixedField_realPlace_of_realFactorPoint
    (h : HasUnitCircleRoot (realFactorPoint D C (D.involution.twistedNorm δ) τ)) :
    ∃ w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ),
      w.IsReal ∧ (vτ).comap (algebraMap E F) = infinitePlaceBelow (K := E) w := by
  let _ : Algebra E ℝ := τ.toAlgebra
  let _ : Algebra F ℂ := (Φ τ).toAlgebra
  obtain ⟨z, hz, hn⟩ := h
  refine exists_regularNormFixedField_realPlace_of_root D.toSecondKindInvolution δ (Φ τ) z ?_ hn
  unfold realFactorPoint matrixOf at hz
  rw [realFactorsEquiv_point] at hz
  have hp := FiniteUnitary.reducedCharpoly_eq_of_centerCompatibleChart D.dimension
    (C.equiv τ).toAlgHom (C.equiv τ).surjective (C.center τ) (D.involution.twistedNorm δ).val
  change z ∈ ((reducedCharpoly F A (D.involution.twistedNorm δ).val).map (algebraMap F ℂ)).roots
  rw [hp]
  exact hz

/-- At a place with elliptic twisted orbital integral identities, one unit-circle
root of the norm suffices to obtain the sign data. -/
theorem hasAlgebraChartTwistedData_of_unitCircleRoot
    (S : Finset (Place F)) (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (μG : Measure (ComplexGroup n)) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
    (hv : (.inl vτ : Place F) ∈ S)
    (hep : HasEllipticTwistedOrbitalIntegrals (realFactorInvolution D C τ) μG
      (fLocal (.inl vτ) ∘ (signaturePlaceChart D C τ).symm))
    (h : HasUnitCircleRoot (realFactorPoint D C (D.involution.twistedNorm δ) τ)) :
    HasAlgebraChartTwistedData D S fLocal μG δ := by
  obtain ⟨w, hw, hwv⟩ := exists_regularNormFixedField_realPlace_of_realFactorPoint D C δ τ h
  let _ : IsCMField F := IsCMField.ofCMExtension E F
  let _ : FiniteDimensional E A := Module.Finite.trans F A
  exact hasAlgebraChartTwistedData_of_realFactorChart D C S fLocal δ μG
    (isRealFactorChart_signaturePlaceChart D C τ) hv hep w hw hwv

end Langlands.Shimura.HarrisClozel
