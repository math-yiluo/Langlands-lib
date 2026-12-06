import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction
import Langlands.Shimura.PEL.HarrisKottwitzCompactVolumeIndependence
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerLie
import Langlands.Shimura.Unitary.KottwitzSplitChartDescent
import Langlands.Shimura.Unitary.HermitianCongruence
import Langlands.TraceFormula.UnitDiscriminantCosetProof
import Langlands.BaseChange.AuxiliaryTransferInvariance

/-! # The trace-density volume of a regular elliptic Harris centralizer -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Topology
open scoped Classical Matrix Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

section MatrixAdjoint

variable {n : ℕ}

local notation "M₀" => Matrix (Fin n) (Fin n) ℂ

private theorem unitsConj_signatureAdjoint_of_commute (r : ℕ) {a b p : M₀ˣ}
    (hab : p⁻¹ * a * p = b) (ha : signatureAdjoint n r (a : M₀) = (a⁻¹ : M₀ˣ))
    (hb : star (b : M₀) = (b⁻¹ : M₀ˣ)) (hsep : (b : M₀).charpoly.Separable)
    {X : M₀} (hX : Commute X (a : M₀)) :
    unitsConjAlgEquiv p (signatureAdjoint n r X) = star (unitsConjAlgEquiv p X) := by
  let θ := AlgebraInvolution.ofStar (R := ℝ) (A := M₀)
  let J := signatureUnit n r
  let K := θ.units p * J * p
  let e := unitsConjAlgEquiv p
  have hJ : θ (J : M₀) = J := signatureMatrix_star n r
  have hK : θ (K : M₀) = K := by
    change θ (θ (p : M₀) * (J : M₀) * (p : M₀)) = θ (p : M₀) * (J : M₀) * (p : M₀)
    simp only [θ.apply_mul, θ.apply_apply, hJ, mul_assoc]
  have hAdjoint (Y : M₀) : e (signatureAdjoint n r Y) = θ.adjoint K hK (e Y) :=
    FiniteUnitary.matrixBasisChange_adjoint θ J K p hJ hK rfl Y
  have he : e (a : M₀) = b := congrArg Units.val hab
  have hInv : e (↑(a⁻¹ : M₀ˣ)) = (b⁻¹ : M₀ˣ) := by
    have h := congrArg (fun q : M₀ˣ => (↑q⁻¹ : M₀)) hab
    simpa only [e, unitsConjAlgEquiv_apply, mul_inv_rev, inv_inv, Units.val_mul, mul_assoc] using h
  have hAdjointB : (↑(K⁻¹ : M₀ˣ) : M₀) * (↑(b⁻¹ : M₀ˣ) : M₀) * (K : M₀) = (b⁻¹ : M₀ˣ) := by
    have h := hAdjoint (a : M₀)
    rw [ha, hInv, he, AlgebraInvolution.adjoint_apply,
      show θ (b : M₀) = star (b : M₀) from rfl, hb] at h
    exact h.symm
  have hCommuteK : Commute (K : M₀) (b : M₀) := by
    apply Commute.units_inv_right_iff.mp
    calc
      (K : M₀) * (↑(b⁻¹ : M₀ˣ) : M₀) =
          K.val * ((↑(K⁻¹ : M₀ˣ) : M₀) * (↑(b⁻¹ : M₀ˣ) : M₀) * K.val) :=
        congrArg (K.val * ·) hAdjointB.symm
      _ = _ := by rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]
  have hY : Commute (e X) (b : M₀) := he ▸ hX.map e
  have hStar : Commute (star (e X)) (b : M₀) := by
    apply Commute.units_inv_right_iff.mp
    change star (e X) * (↑(b⁻¹ : M₀ˣ) : M₀) = (↑(b⁻¹ : M₀ˣ) : M₀) * star (e X)
    simpa only [star_mul, hb] using (congrArg star hY.eq).symm
  have hCommute := KottwitzLocal.commute_of_separable_charpoly_of_isAlgClosed hsep
    hCommuteK.symm hStar.symm
  change e (signatureAdjoint n r X) = star (e X)
  rw [hAdjoint, AlgebraInvolution.adjoint_apply]
  change (↑(K⁻¹ : M₀ˣ) : M₀) * star (e X) * (K : M₀) = star (e X)
  rw [mul_assoc, ← hCommute.eq, ← mul_assoc, Units.inv_mul, one_mul]

end MatrixAdjoint

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → M₀)
local notation "s" => harrisArchimedeanInvolution n I C.distinguished
local notation "t" => AlgebraInvolution.pi fun _ : I => signatureAdjoint n n

private theorem normalized_charpoly_separable {γ : G} (hγ : IsRegularSemisimple D C γ)
    (τ : I) : (pointMatrices D C (normalized σ γ).val τ).charpoly.Separable := by
  let z : ℂ := ↑((scale σ γ : ℝ)⁻¹)
  have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (scale σ γ).ne_zero)
  apply (Polynomial.nodup_roots_iff_of_splits (Matrix.charpoly_monic _).ne_zero
    (IsAlgClosed.splits _)).mp
  rw [pointMatrices_normalized, RCLike.real_smul_eq_coe_smul (K := ℂ)]
  change (z • pointMatrices D C γ τ).charpoly.roots.Nodup
  rw [BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots hz,
    Polynomial.roots_scaleRoots _ hz.isUnit, Multiset.nodup_map_iff_of_injective]
  · exact hγ τ
  · exact mul_right_injective₀ hz

omit C [IsScalarTower E F A] in
/-- A positive-multiplier point normalizes to multiplier one. -/
theorem multiplier_normalized_eq_one {γ : G} (h : 0 < (multiplier σ γ : ℝ)) :
    multiplier σ (normalized σ γ).val = 1 := by
  change multiplier σ ((scalarPoint σ (scale σ γ))⁻¹ * γ) = 1
  rw [map_mul, map_inv, multiplier_scalarPoint]
  apply Units.ext
  push_cast
  change ((Real.sqrt |(multiplier σ γ : ℝ)|) ^ 2)⁻¹ * (multiplier σ γ : ℝ) = 1
  rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos h, inv_mul_cancel₀ (multiplier σ γ).ne_zero]

/-- Real ellipticity forces the multiplier to be positive. -/
theorem multiplier_pos_of_isElliptic {γ : G} (h : IsElliptic D C γ) :
    0 < (multiplier σ γ : ℝ) := by
  let A₀ := pointMatrices D C γ C.distinguished
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root A₀.charpoly (by
    rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
    exact_mod_cast (Nat.zero_lt_of_lt D.rank_gt_one).ne')
  have hroot := (Polynomial.mem_roots (Matrix.charpoly_monic A₀).ne_zero).mpr hz
  have hn := h C.distinguished z hroot
  exact lt_of_le_of_ne (hn ▸ Complex.normSq_nonneg z) (multiplier σ γ).ne_zero.symm

private theorem exists_regular_elliptic_centralizer_conjugator {γ : G}
    (hγ : IsRegularSemisimple D C γ) (hEll : IsElliptic D C γ)
    {δ : CompactUnitaryPoints E n} (hδ : ∀ τ, ((δ τ).val : M₀).charpoly =
      (pointMatrices D C (normalized σ γ).val τ).charpoly) :
    ∃ k : Mˣ,
      unitsConjAlgEquiv k (pointMatrices D C (normalized σ γ).val) =
        (definitePointUnit δ : M) ∧
      ∀ X : M, Commute X (pointMatrices D C (normalized σ γ).val) →
        unitsConjAlgEquiv k (s X) = t (unitsConjAlgEquiv k X) := by
  let γ₁ := (normalized σ γ).val
  let a := pointMatrixUnit D C γ₁
  let aτ := MulEquiv.piUnits a
  have hν : multiplier σ γ₁ = 1 :=
    multiplier_normalized_eq_one D (multiplier_pos_of_isElliptic D C hEll)
  have ha : s (a : M) = (a⁻¹ : Mˣ) := by
    have h := pointMatrices_similitude D C γ₁
    rw [hν, Units.val_one, map_one, ← pointMatrixUnit_val] at h
    calc
      s (a : M) = (↑(a⁻¹ : Mˣ) : M) * (a.val * s (a : M)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (a⁻¹ : Mˣ) := by rw [h, mul_one]
  have hsep (τ : I) : ((aτ τ : M₀)).charpoly.Separable :=
    normalized_charpoly_separable D C hγ τ
  choose p hp using fun τ : I =>
    TraceFormula.exists_units_conj_of_charpoly_separable (hδ τ).symm (hsep τ)
  let k := MulEquiv.piUnits.symm p
  have hk (τ : I) : (p τ)⁻¹ * aτ τ * p τ = (δ τ).val := by
    have h := hp τ
    change (aτ τ : M₀) * (p τ : M₀) = (p τ : M₀) * (δ τ).val.val at h
    apply Units.ext
    change (↑((p τ)⁻¹) : M₀) * (aτ τ : M₀) * (p τ : M₀) = (δ τ).val.val
    rw [mul_assoc, h, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨k, funext fun τ => congrArg Units.val (hk τ), ?_⟩
  intro X hX
  funext τ
  have haτ : signatureAdjoint n (if τ = C.distinguished then n - 1 else n) (aτ τ : M₀) =
      ((aτ τ)⁻¹ : M₀ˣ) := congrFun ha τ
  have hbτ : star ((δ τ).val : M₀) = ((δ τ).val⁻¹ : M₀ˣ) := by
    have h := ((signatureAdjoint n n).mem_unitary_iff (δ τ).val).mp (δ τ).property
    rw [signatureAdjoint_self_apply] at h
    calc
      star ((δ τ).val : M₀) =
          (↑((δ τ).val⁻¹) : M₀) * ((δ τ).val.val * star ((δ τ).val : M₀)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [h, mul_one]
  have hsepδ : ((δ τ).val : M₀).charpoly.Separable := hδ τ ▸ hsep τ
  have hCommute : Commute (X τ) (aτ τ : M₀) := congrFun hX.eq τ
  change unitsConjAlgEquiv (p τ)
      (signatureAdjoint n (if τ = C.distinguished then n - 1 else n) (X τ)) =
    signatureAdjoint n n (unitsConjAlgEquiv (p τ) (X τ))
  rw [signatureAdjoint_self_apply]
  exact unitsConj_signatureAdjoint_of_commute _ (hk τ) haτ hbτ hsepδ hCommute

private theorem commute_pointMatrices_normalized_iff (γ : G) (X : M) :
    Commute X (pointMatrices D C (normalized σ γ).val) ↔ Commute X (pointMatrices D C γ) := by
  have hnorm : pointMatrices D C (normalized σ γ).val =
      (scale σ γ : ℝ)⁻¹ • pointMatrices D C γ :=
    funext (pointMatrices_normalized D C γ)
  rw [hnorm]
  refine ⟨fun h => ?_, fun h => h.smul_right _⟩
  have he := h.smul_right (scale σ γ : ℝ)
  rwa [smul_smul, mul_inv_cancel₀ (scale σ γ).ne_zero, one_smul] at he

private theorem commute_of_conjugated_normalized {γ : G} {δ : CompactUnitaryPoints E n}
    {k : Mˣ} (hk : unitsConjAlgEquiv k (pointMatrices D C (normalized σ γ).val) =
      (definitePointUnit δ : M)) (X : M) :
    Commute X (pointMatrices D C γ) ↔ Commute (unitsConjAlgEquiv k X) (definitePointUnit δ : M) := by
  let e := unitsConjAlgEquiv k
  rw [← hk, ← commute_pointMatrices_normalized_iff D C]
  refine ⟨fun h => h.map e, fun h => ?_⟩
  change X * pointMatrices D C (normalized σ γ).val =
    pointMatrices D C (normalized σ γ).val * X
  apply e.injective
  simpa only [map_mul] using h.eq

omit [NumberField E] [IsTotallyReal E] in
private theorem definitePointUnit_injective :
    Function.Injective (definitePointUnit (E := E) (n := n)) := by
  intro x y he
  exact funext fun τ => Subtype.ext (congrFun (MulEquiv.piUnits.symm.injective he) τ)

omit [NumberField E] [IsTotallyReal E] in
private theorem definitePointUnit_mul_adjoint (x : CompactUnitaryPoints E n) :
    (definitePointUnit x : M) * t (definitePointUnit x : M) = 1 :=
  funext fun τ => ((signatureAdjoint n n).mem_unitary_iff (x τ).val).mp (x τ).property

omit [NumberField E] [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] in
include D C in
private theorem multiplier_nonneg_of_definiteGram (r : ℝ) (X : M)
    (hX : X * t X = algebraMap ℝ M r) : 0 ≤ r := by
  let j : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  let Y := X C.distinguished
  have h := congrArg (fun U : M => (U C.distinguished j j).re) hX
  change ((Y * signatureAdjoint n n Y) j j).re = ((algebraMap ℝ M₀ r) j j).re at h
  rw [signatureAdjoint_self_apply] at h
  have he : ((Y * star Y) j j).re = r := by
    simpa [Matrix.algebraMap_matrix_apply] using h
  rw [← he, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_nonneg fun l _ => ?_
  rw [Matrix.star_apply, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private theorem exists_sliceCentralizer_equiv_of_conjugation {γ : G}
    {δ : CompactUnitaryPoints E n} {k : Mˣ}
    (hk : unitsConjAlgEquiv k (pointMatrices D C (normalized σ γ).val) =
      (definitePointUnit δ : M))
    (hAdjoint : ∀ X : M, Commute X (pointMatrices D C (normalized σ γ).val) →
      unitsConjAlgEquiv k (s X) = t (unitsConjAlgEquiv k X)) :
    ∃ φ : sliceCentralizer D γ ≃ₜ* compactCentralizer δ,
      ∀ x, (definitePointUnit (φ x).val : M) =
        unitsConjAlgEquiv k (pointMatrices D C x.val.val) := by
  let e := unitsConjAlgEquiv k
  let U := Units.mapEquiv e.toMulEquiv
  let J := (normOneSubgroupMatrixUnit D C (sliceCentralizer D γ)).range
  have hAdjoint' (X : M) (hX : Commute X (pointMatrices D C γ)) :
      e (s X) = t (e X) := hAdjoint X ((commute_pointMatrices_normalized_iff D C γ X).mpr hX)
  have hCommute (X : M) : Commute X (pointMatrices D C γ) ↔
      Commute (e X) (definitePointUnit δ : M) := commute_of_conjugated_normalized D C hk X
  let fUnit : compactCentralizer δ →* (M × ℝ)ˣ :=
    MulEquiv.prodUnits.symm.toMonoidHom.comp
      (((U.symm.toMonoidHom.comp definitePointUnit).comp (compactCentralizer δ).subtype).prod 1)
  have hfMem (y : compactCentralizer δ) : fUnit y ∈ J := by
    let X := e.symm (definitePointUnit y.val : M)
    have hX : e X = (definitePointUnit y.val : M) := e.apply_symm_apply _
    have hy : Commute y.val δ := Subgroup.mem_centralizer_singleton_iff.mp y.property
    have hY : Commute (definitePointUnit y.val : M) (definitePointUnit δ : M) := by
      exact congrArg Units.val (hy.map definitePointUnit).eq
    have hXcomm := (hCommute X).mpr (hX.symm ▸ hY)
    apply (mem_sliceCentralizerMatrixRange_iff D C γ _).mpr
    change (1 : ℝ) ^ 2 = 1 ∧ X * s X = algebraMap ℝ M 1 ∧ Commute X (pointMatrices D C γ)
    refine ⟨one_pow _, ?_, hXcomm⟩
    apply e.injective
    rw [map_mul, hAdjoint' X hXcomm, hX, map_one, map_one]
    exact definitePointUnit_mul_adjoint y.val
  let f : compactCentralizer δ →* J := fUnit.codRestrict J hfMem
  have hinj : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply definitePointUnit_injective
    apply Units.ext
    apply e.symm.injective
    exact congrArg (fun V : J => (V.val.val : M × ℝ).1) h
  have hsurj : Function.Surjective f := by
    intro V
    let a := (MulEquiv.prodUnits V.val).1
    let b := U a
    let r := (V.val.val : M × ℝ).2
    obtain ⟨hr, hsim, ha⟩ := (mem_sliceCentralizerMatrixRange_iff D C γ V.val).mp V.property
    change r ^ 2 = 1 at hr
    change (a : M) * s (a : M) = algebraMap ℝ M r at hsim
    change Commute (a : M) (pointMatrices D C γ) at ha
    have hsim' : (b : M) * t (b : M) = algebraMap ℝ M r := by
      have h := congrArg e hsim
      rw [map_mul, hAdjoint' _ ha, e.commutes] at h
      exact h
    have hnonneg := multiplier_nonneg_of_definiteGram D C r (b : M) hsim'
    have hrone : r = 1 := (sq_eq_one_iff.mp hr).resolve_right (by linarith)
    rw [hrone, map_one] at hsim'
    let y : CompactUnitaryPoints E n := fun τ =>
      ⟨MulEquiv.piUnits b τ, ((signatureAdjoint n n).mem_unitary_iff _).mpr (congrFun hsim' τ)⟩
    have hy : definitePointUnit y = b := MulEquiv.piUnits.symm_apply_apply b
    have hycomm : y ∈ compactCentralizer δ := by
      apply Subgroup.mem_centralizer_singleton_iff.mpr
      change y * δ = δ * y
      apply definitePointUnit_injective
      apply Units.ext
      simp only [map_mul, Units.val_mul, hy]
      exact ((hCommute (a : M)).mp ha).eq
    refine ⟨⟨y, hycomm⟩, ?_⟩
    apply Subtype.ext
    apply MulEquiv.prodUnits.injective
    apply Prod.ext
    · change U.symm (definitePointUnit y) = a
      rw [hy, U.symm_apply_apply]
    · apply Units.ext
      exact hrone.symm
  let fEquiv := MulEquiv.ofBijective f ⟨hinj, hsurj⟩
  have hfcont : Continuous fEquiv := by
    have hDefinite : Continuous (fun y : compactCentralizer δ => definitePointUnit y.val) :=
      ContinuousMulEquiv.piUnits.symm.continuous.comp
        (continuous_pi fun τ => continuous_subtype_val.comp
          ((continuous_apply τ).comp continuous_subtype_val))
    have hConj : Continuous (fun a : Mˣ => U.symm a) :=
      e.symm.toLinearMap.continuous_of_finiteDimensional.units_map _
    exact (Homeomorph.prodUnits.symm.continuous.comp
      ((hConj.comp hDefinite).prodMk continuous_const)).subtype_mk _
  let : CompactSpace (compactCentralizer δ) := compactSpace_compactCentralizer δ
  let toReal : compactCentralizer δ ≃ₜ* J :=
    ⟨fEquiv, hfcont, hfcont.continuous_symm_of_equiv_compact_to_t2⟩
  let fromReal := normOneSubgroupMatrixEquiv D C (sliceCentralizer D γ)
    (isClosed_sliceCentralizer D γ)
  let φ := fromReal.trans toReal.symm
  refine ⟨φ, fun x => ?_⟩
  have h := congrArg (fun V : J => (V.val.val : M × ℝ).1) (toReal.apply_symm_apply (fromReal x))
  change e.symm (definitePointUnit (φ x).val : M) = pointMatrices D C x.val.val at h
  rw [← h, e.apply_symm_apply]

private theorem map_skewCommutant_of_conjugated_normalized {γ : G}
    {δ : CompactUnitaryPoints E n} {k : Mˣ}
    (hk : unitsConjAlgEquiv k (pointMatrices D C (normalized σ γ).val) =
      (definitePointUnit δ : M))
    (hAdjoint : ∀ X : M, Commute X (pointMatrices D C (normalized σ γ).val) →
      unitsConjAlgEquiv k (s X) = t (unitsConjAlgEquiv k X)) :
    (skewCommutant s (pointMatrices D C γ)).map (unitsConjAlgEquiv k).toLinearMap =
      skewCommutant t (definitePointUnit δ : M) := by
  let e := unitsConjAlgEquiv k
  have hAdjoint' (X : M) (hX : Commute X (pointMatrices D C γ)) :
      e (s X) = t (e X) := hAdjoint X ((commute_pointMatrices_normalized_iff D C γ X).mpr hX)
  apply Submodule.ext
  intro Y
  rw [Submodule.mem_map]
  change (∃ X ∈ skewCommutant s (pointMatrices D C γ), e X = Y) ↔
    t Y = -Y ∧ Commute Y (definitePointUnit δ : M)
  constructor
  · rintro ⟨X, ⟨hskew, hcomm⟩, rfl⟩
    refine ⟨?_, (commute_of_conjugated_normalized D C hk X).mp hcomm⟩
    rw [← hAdjoint' X hcomm, hskew, map_neg]
  · rintro ⟨hskew, hcomm⟩
    let X := e.symm Y
    have hXY : e X = Y := e.apply_symm_apply _
    have hX : Commute X (pointMatrices D C γ) :=
      (commute_of_conjugated_normalized D C hk X).mpr (hXY.symm ▸ hcomm)
    refine ⟨X, ⟨?_, hX⟩, hXY⟩
    change s X = -X
    apply e.injective
    rw [hAdjoint' X hX, map_neg, hXY, hskew]

variable [Module.Finite ℚ A] in
private theorem regularEllipticCentralizer_volume_eq {μ : Measure G₁} {γ : G} {c : ℝ}
    (hγ : IsRegularSemisimple D C γ) (hEll : IsElliptic D C γ)
    (hc : 0 < c) (O : OrbitalMeasures D C μ γ c) (P : CompactFormMeasure D C γ c) :
    (O.centralizer Set.univ).toReal = (P.measure Set.univ).toReal := by
  let : BorelSpace (compactCentralizer P.point) := ⟨rfl⟩
  let : CompactSpace (compactCentralizer P.point) := compactSpace_compactCentralizer P.point
  let : SecondCountableTopology M₀ := inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  let : SecondCountableTopology M₀ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph : M₀ ≃ₜ M₀ᵐᵒᵖ).symm.secondCountableTopology
  let : SecondCountableTopology M₀ˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology (signatureUnitary n n) :=
    TopologicalSpace.Subtype.secondCountableTopology (signatureUnitary n n : Set M₀ˣ)
  let : SecondCountableTopology (compactCentralizer P.point) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (compactCentralizer P.point : Set (CompactUnitaryPoints E n))
  obtain ⟨k, hk, hAdjoint⟩ := exists_regular_elliptic_centralizer_conjugator D C hγ hEll P.spectrum
  obtain ⟨φ, hmat⟩ := exists_sliceCentralizer_equiv_of_conjugation D C hk hAdjoint
  let e := unitsConjAlgEquiv k
  have hLie := map_skewCommutant_of_conjugated_normalized D C hk hAdjoint
  have hTrace (X Y : M) : productMatrixTraceForm (e X) (e Y) = productMatrixTraceForm X Y :=
    productMatrixTraceForm_units_conj k⁻¹ X Y
  let : IsHaarMeasure O.centralizer := O.haar
  let : IsHaarMeasure P.measure := P.haar
  let : IsHaarMeasure (O.centralizer.map φ) := φ.isHaarMeasure_map O.centralizer
  have hDensity := HasTraceDensity.map_of_algEquiv
    (mat' := fun x : compactCentralizer P.point => (definitePointUnit x.val : M))
    φ.toHomeomorph e hLie hmat hTrace O.normalizedDensity
  have hMap : O.centralizer.map φ = P.measure :=
    eq_of_hasTraceDensity (productMatrixTraceForm_nondegenerate_definite P.point)
      hc hDensity P.normalizedDensity
  rw [← hMap, show O.centralizer.map φ = O.centralizer.map φ.toHomeomorph.toMeasurableEquiv from rfl,
    MeasurableEquiv.map_apply, Set.preimage_univ]

/-- Every real centralizer in the regular elliptic stable class has the volume
of the compact form with the given common trace-density normalization. -/
theorem harrisRegularEllipticCentralizerVolume :
    HarrisRegularEllipticCentralizerVolumeStatement D C := by
  let : Module.Finite ℚ A := D.finite_rat
  intro μ _ γ hγ hEll measures i
  let δ := measures.representatives i
  have hStable : IsStablyConjugate D γ δ := measures.inStableClass i
  have hRegular := hγ.of_isStablyConjugate D C hStable
  have hElliptic := (isElliptic_iff_of_isStablyConjugate D C hStable).mp hEll
  let P := measures.compactForm hEll
  have hscale : scale σ γ = scale σ δ := by
    apply Units.ext
    simp only [scale, Units.val_mk0, multiplier_eq_of_isStablyConjugate D hStable]
  have hpoly (τ : I) : (pointMatrices D C (normalized σ γ).val τ).charpoly =
      (pointMatrices D C (normalized σ δ).val τ).charpoly := by
    rw [pointMatrices_normalized, pointMatrices_normalized, hscale]
    let z : ℂ := ↑((scale σ δ : ℝ)⁻¹)
    have hz : z ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (scale σ δ).ne_zero)
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change (z • pointMatrices D C γ τ).charpoly = (z • pointMatrices D C δ τ).charpoly
    rw [BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots hz,
      BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots hz,
      charpoly_eq_of_isStablyConjugate D C hStable τ]
  let Q : CompactFormMeasure D C δ measures.densityScale :=
    { point := P.point
      spectrum := fun τ => (P.spectrum τ).trans (hpoly τ)
      measure := P.measure
      haar := P.haar
      normalizedDensity := P.normalizedDensity
      volume_pos := P.volume_pos }
  exact regularEllipticCentralizer_volume_eq D C hRegular hElliptic
    measures.densityScale_pos (measures.orbital i) Q

end Langlands.Shimura.KottwitzReal
