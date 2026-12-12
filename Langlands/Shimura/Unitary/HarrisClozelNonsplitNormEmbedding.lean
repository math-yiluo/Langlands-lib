import Langlands.Algebra.UnitaryDiscriminant.Splitting
import Langlands.Shimura.Unitary.HarrisClozelNonsplitPlaceMatching
import Langlands.Shimura.Unitary.HarrisClozelPowerBasisHermitian
import Langlands.Shimura.Unitary.HarrisClozelRegularNormEmbeddings

/-! # Unitary embeddings of regular twisted norms at nonsplit finite places -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxHeartbeats 400000
set_option linter.unusedSectionVars false

open NumberField Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.JacquetLanglands
open scoped Matrix TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.HarrisClozel

open AlgebraInvolution FiniteUnitary ClozelPadicPlace
open Langlands.CentralSimple Langlands.GroupScheme.SU3Root

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n) (δ : Aˣ)
  [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]
  (v : Langlands.Global.FinitePlace E) (hv : ¬ IsSplitPlace E F v)

set_option hygiene false in
local notation "C" => D.involution.normCentralizer δ
set_option hygiene false in
local notation "c" => D.involution.normCentralizerInvolution δ
set_option hygiene false in
local notation "C₀" => regularNormFixedField D.toSecondKindInvolution δ

private local instance : Field C :=
  regularNormCentralizerField D.toSecondKindInvolution δ hreg.out
private local instance : Algebra F C := regularNormCentralizerCMAlgebra D.toSecondKindInvolution δ
private local instance : FiniteDimensional E C :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance : IsScalarTower E F C where
  smul_assoc a b x := Subtype.ext (smul_assoc a b x.val)

local notation "R" => FiniteCompletion E v
local notation "L" => FiniteCompletion F (placeAbove F v).val

private def normFixedFieldTensorAssoc : (R ⊗[E] F) ⊗[E] C₀ ≃ₐ[R] R ⊗[E] C :=
  (Algebra.TensorProduct.assoc E E R R F C₀).trans (Algebra.TensorProduct.congr
    (AlgEquiv.refl : R ≃ₐ[R] R)
    ((regularNormFixedFieldCMBaseChangeEquiv D.toSecondKindInvolution δ).restrictScalars E))

private theorem normFixedFieldTensorAssoc_tmul (r : R) (f : F) (z : C₀) :
    normFixedFieldTensorAssoc D δ v ((r ⊗ₜ[E] f) ⊗ₜ[E] z) =
      r ⊗ₜ[E] (algebraMap F C f * z.val) := by
  simp only [normFixedFieldTensorAssoc, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_tmul,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change r ⊗ₜ[E] (regularNormFixedFieldCMBaseChangeEquiv D.toSecondKindInvolution δ
    (f ⊗ₜ[E] z)) = _
  rw [regularNormFixedFieldCMBaseChangeEquiv_tmul]

private theorem normFixedFieldTensorAssoc_conj (x : R ⊗[E] F) (z : C₀) :
    (c).baseChange R (normFixedFieldTensorAssoc D δ v (x ⊗ₜ[E] z)) =
      normFixedFieldTensorAssoc D δ v (localConjugation E F v x ⊗ₜ[E] z) := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | tmul r f =>
    have hz : (c) z.val = z.val :=
      (mem_regularNormFixedField D.toSecondKindInvolution δ z.val).mp z.property
    rw [normFixedFieldTensorAssoc_tmul, localConjugation_tmul, normFixedFieldTensorAssoc_tmul,
      baseChange_tmul, apply_mul, hz, normCentralizerInvolution_onCM, mul_comm]

/-- In the nonsplit local center chart, the regular norm centralizer is the
extension of its fixed field by the completed CM scalars. -/
def nonsplitRegularNormTensorEquiv : L ⊗[E] C₀ ≃ₐ[R] R ⊗[E] C :=
  (Algebra.TensorProduct.congr (nonsplitCompletionCenterEquiv v hv).symm
    (AlgEquiv.refl : C₀ ≃ₐ[E] C₀)).trans (normFixedFieldTensorAssoc D δ v)

local notation "T" => nonsplitRegularNormTensorEquiv D δ v hv
local notation "κ" => nonsplitCoefficientInvolution v hv

private theorem nonsplitRegularNormTensorEquiv_conj (l : L) (z : C₀) :
    (c).baseChange R (T (l ⊗ₜ[E] z)) = T ((κ) l ⊗ₜ[E] z) := by
  let e := nonsplitCompletionCenterEquiv v hv
  obtain ⟨x, rfl⟩ := e.surjective l
  have ht (x : R ⊗[E] F) :
      T (e x ⊗ₜ[E] z) = normFixedFieldTensorAssoc D δ v (x ⊗ₜ[E] z) := by
    simp only [nonsplitRegularNormTensorEquiv, AlgEquiv.trans_apply,
      Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
    change normFixedFieldTensorAssoc D δ v (e.symm (e x) ⊗ₜ[E] z) = _
    rw [e.symm_apply_apply]
  rw [nonsplitCoefficientInvolution, AlgebraInvolution.transport_equiv, ht, ht]
  exact normFixedFieldTensorAssoc_conj D δ v x z

private theorem nonsplitRegularNormTensorEquiv_scalar (f : F) :
    T (algebraMap L (L ⊗[E] C₀) (algebraMap F L f)) =
      (1 : R) ⊗ₜ[E] algebraMap F C f := by
  let e := nonsplitCompletionCenterEquiv v hv
  have he : e ((1 : R) ⊗ₜ[E] f) = algebraMap F L f := by
    rw [nonsplitCompletionCenterEquiv_apply, completedCenterMap_tmul, _root_.map_one, one_mul]
  change T (algebraMap F L f ⊗ₜ[E] (1 : C₀)) = _
  rw [← he]
  simp only [nonsplitRegularNormTensorEquiv, AlgEquiv.trans_apply,
    Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul]
  change normFixedFieldTensorAssoc D δ v (e.symm (e ((1 : R) ⊗ₜ[E] f)) ⊗ₜ[E] (1 : C₀)) = _
  rw [e.symm_apply_apply, normFixedFieldTensorAssoc_tmul, OneMemClass.coe_one, mul_one]

variable [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A] [Algebra ℚ (Adeles E)]

private theorem nonsplitCoefficientInvolution_apply (l : L) : (κ) l = nonsplitConj v hv l := by
  obtain ⟨z, rfl⟩ := (nonsplitCompletionCenterEquiv v hv).surjective l
  exact (AlgebraInvolution.transport_equiv _ _ z).trans
    (nonsplitCompletionCenterEquiv_conjugation v hv z)

variable (hqs : IsQuasiSplitAt D.toSecondKindInvolution n v)

private theorem nonsplitPlaceChart_adjoint (x : R ⊗[E] A) :
    nonsplitPlaceChart D v hv hqs (D.involution.baseChange R x) =
      maxWittAdjoint (κ) n (nonsplitPlaceChart D v hv hqs x) := by
  rw [nonsplitPlaceChart_involution, maxWittAdjoint_formula]
  set X := nonsplitPlaceChart D v hv hqs x
  have hJ : antidiagonal (E := L) n = maxWittGram L n := by
    apply Matrix.ext
    intro i j
    simp [antidiagonal, maxWittGram, eq_comm]
  have ht : matrixTranspose (κ) n X = (X.map (nonsplitConj v hv))ᵀ := by
    apply Matrix.ext
    intro i j
    exact nonsplitCoefficientInvolution_apply v hv (X j i)
  change antidiagonal n * (X.map (nonsplitConj v hv))ᵀ * antidiagonal n = _
  rw [hJ, ← ht]

include hv hqs in
/-- At a nonsplit finite place with the prescribed maximal-Witt chart, the
regular norm centralizer has a CM-linear embedding compatible with involution. -/
theorem hasRegularNormUnitaryEmbeddingAt_nonsplit :
    HasRegularNormUnitaryEmbeddingAt D.toSecondKindInvolution δ R := by
  let : ValuativeRel R := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField R := FiniteCompletion.isNonarchimedeanLocalField v
  let : Algebra.IsQuadraticExtension R L := ⟨nonsplitCompletion_finrank v hv⟩
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap F L).injective
  let : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  have hbar (l : L) : (fieldInvolution R L).bar l = (κ) l := by
    rw [nonsplitCoefficientInvolution_apply, fieldInvolution_bar,
      conjugation_unique R L (nonsplitConj v hv) (nonsplitConj_ne_refl v hv)]
  let b := Field.powerBasisOfFiniteOfSeparable E C₀
  have hn : b.dim = n := calc
    b.dim = Module.finrank E C₀ := b.finrank.symm
    _ = Module.finrank F (F ⊗[E] C₀) := Module.finrank_baseChange.symm
    _ = Module.finrank F C :=
      (regularNormFixedFieldCMBaseChangeEquiv D.toSecondKindInvolution δ).toLinearEquiv.finrank_eq
    _ = reducedDegree F A := regularNormCentralizer_finrank_cm D.toSecondKindInvolution δ
    _ = n := Langlands.UnitaryDiscriminant.reducedDegree_eq_of_finrank F A D.dimension
  have hemb : ∃ ρ : L ⊗[E] C₀ →ₐ[L] Matrix (Fin n) (Fin n) L,
      Function.Injective ρ ∧
      ∀ (l : L) (z : C₀), ρ ((κ) l ⊗ₜ[E] z) = maxWittAdjoint (κ) n (ρ (l ⊗ₜ[E] z)) := by
    have h := exists_powerBasis_unitaryRegularRepresentation b (κ) hbar
    rw [hn] at h
    exact h
  obtain ⟨ρ, hρinj, hρ⟩ := hemb
  let e := nonsplitPlaceChart D v hv hqs
  let j := e.symm.toAlgHom.comp ((ρ.restrictScalars R).comp (T).symm.toAlgHom)
  refine ⟨j, e.symm.injective.comp (hρinj.comp (T).symm.injective), ?_, ?_⟩
  · intro f
    apply e.injective
    change e (e.symm (ρ ((T).symm ((1 : R) ⊗ₜ[E] algebraMap F C f)))) = _
    rw [e.apply_symm_apply, ← nonsplitRegularNormTensorEquiv_scalar D δ v hv,
      (T).symm_apply_apply, ρ.commutes, nonsplitPlaceChart_center]
  · intro y
    obtain ⟨y, rfl⟩ := (T).surjective y
    apply e.injective
    change e (e.symm (ρ ((T).symm ((c).baseChange R (T y))))) =
      e (D.involution.baseChange R (e.symm (ρ ((T).symm (T y)))))
    rw [e.apply_symm_apply, nonsplitPlaceChart_adjoint, e.apply_symm_apply, (T).symm_apply_apply]
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul l z =>
      rw [nonsplitRegularNormTensorEquiv_conj D δ v hv, (T).symm_apply_apply]
      exact hρ l z

end Langlands.Shimura.HarrisClozel
