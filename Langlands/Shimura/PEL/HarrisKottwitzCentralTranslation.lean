import Langlands.Shimura.PEL.HarrisCentralAverage
import Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalConjugacy
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration
import Mathlib.RingTheory.Polynomial.ScaleRoots

/-! # Central translation of Harris stable orbital integrals -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical Matrix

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
local notation "G₁" => ↥(normOne σ)
local notation "Z₁" => ↥(Subgroup.center G ⊓ normOne σ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "Places" => (E →+* ℝ)

private theorem matrix_scalar_of_mem_centre (z : Z₁) (τ : Places) :
    ∃ c : ℂ, pointMatrices D C (z : G) τ = Matrix.scalar (Fin n) c ∧
      Complex.normSq c = (multiplier σ (z : G) : ℝ) := by
  have hz : pointMatrices D C (z : G) τ ∈ Set.center M := by
    apply Semigroup.mem_center_iff.mpr
    intro x
    let e := D.realMatrixEquiv C
    have hc := (realElement_commute_of_mem_center D C ⟨z.val, z.property.1⟩
      (e.symm fun _ => x)).map e
    have h := congrFun hc.eq τ
    change x * e z.val.realElement τ = e z.val.realElement τ * x
    simpa only [Pi.mul_apply, AlgEquiv.apply_symm_apply] using h.symm
  rw [Matrix.center_eq_range] at hz
  obtain ⟨c, hc⟩ := hz
  refine ⟨c, hc.symm, ?_⟩
  have he := congrFun (pointMatrices_similitude D C z.val) τ
  change pointMatrices D C z.val τ * signatureAdjoint n
    (if τ = C.distinguished then n - 1 else n) (pointMatrices D C z.val τ) =
      algebraMap ℝ M (multiplier σ z.val : ℝ) at he
  rw [← hc, Matrix.scalar_apply, signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal] at he
  let i : Fin n := ⟨0, Nat.zero_lt_of_lt D.rank_gt_one⟩
  exact Complex.ofReal_injective (by
    simpa only [Matrix.diagonal_apply_eq, Complex.star_def, Complex.mul_conj,
      Matrix.algebraMap_matrix_apply, ite_eq_left rfl, ite_true, Complex.coe_algebraMap] using
        congrArg (fun x : M => x i i) he)

private theorem charpoly_smul (c : ℂ) (hc : c ≠ 0) (X : M) :
    (c • X).charpoly = X.charpoly.scaleRoots c := by
  apply Polynomial.funext
  intro a
  obtain ⟨b, rfl⟩ := (IsUnit.isUnit_iff_mulLeft_bijective.mp hc.isUnit).2 a
  rw [Polynomial.scaleRoots_eval_mul, Matrix.charpoly_natDegree_eq_dim,
    Matrix.eval_charpoly, Matrix.eval_charpoly, ← Matrix.det_smul, smul_sub]
  congr 2
  ext i j
  simp [Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite (c * ·)]

private theorem pointMatrices_central_mul (z : Z₁) (γ : G) (τ : Places) :
    ∃ c : ℂ, c ≠ 0 ∧ Complex.normSq c = (multiplier σ (z : G) : ℝ) ∧
      pointMatrices D C ((z : G) * γ) τ = c • pointMatrices D C γ τ := by
  obtain ⟨c, hc, hν⟩ := matrix_scalar_of_mem_centre D C z τ
  have hn : c ≠ 0 := by
    intro h
    rw [h, Complex.normSq_zero] at hν
    exact (multiplier σ z.val).ne_zero hν.symm
  refine ⟨c, hn, hν, ?_⟩
  rw [pointMatrices_mul, Pi.mul_apply, hc, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.smul_mul, one_mul]

/-- Central translation preserves semisimplicity in the Harris real charts. -/
theorem isSemisimple_central_mul (z : Z₁) {γ : G} (hγ : IsSemisimple D C γ) :
    IsSemisimple D C ((z : G) * γ) := by
  intro τ
  obtain ⟨c, _, _, hc⟩ := pointMatrices_central_mul D C z γ τ
  rw [hc, map_smul]
  exact Module.End.IsSemisimple_smul c (hγ τ)

private def hasNegativeEigenvector (γ : G) (τ : Places) (a : ℂ) : Prop :=
  ∃ x : Fin n → ℂ, pointMatrices D C γ τ *ᵥ x = a • x ∧
    (dotProduct (star x)
      ((signatureMatrix n (if τ = C.distinguished then n - 1 else n)) *ᵥ x)).re < 0

private def fixedRootSum (weight : ℕ → Prop → ℕ) (γ : G) : ℕ :=
  ∑ τ : Places, ∑ a ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset,
    if Complex.normSq a = (multiplier σ γ : ℝ) then
      weight ((pointMatrices D C γ τ).charpoly.rootMultiplicity a) (hasNegativeEigenvector D C γ τ a)
    else 0

private theorem fixedRootSum_central_mul (z : Z₁) (γ : G) (weight : ℕ → Prop → ℕ) :
    fixedRootSum D C weight ((z : G) * γ) = fixedRootSum D C weight γ := by
  unfold fixedRootSum
  apply Finset.sum_congr rfl
  intro τ _
  obtain ⟨c, hn, hν, hc⟩ := pointMatrices_central_mul D C z γ τ
  have he : ∀ a : ℂ, hasNegativeEigenvector D C ((z : G) * γ) τ (c * a) ↔
      hasNegativeEigenvector D C γ τ a := by
    intro a
    unfold hasNegativeEigenvector
    apply exists_congr
    intro x
    apply and_congr_left'
    rw [hc, Matrix.smul_mulVec, ← smul_smul]
    exact smul_right_injective _ hn |>.eq_iff
  let e : ℂ ↪ ℂ := ⟨(c * ·), mul_right_injective₀ hn⟩
  have hpoly := congrArg Matrix.charpoly hc |>.trans (charpoly_smul c hn _)
  have hr : ((pointMatrices D C ((z : G) * γ) τ).charpoly.roots).toFinset =
      ((pointMatrices D C γ τ).charpoly.roots).toFinset.map e := by
    rw [hpoly, Polynomial.roots_scaleRoots _ hn.isUnit, Multiset.toFinset_map]
    rw [Finset.map_eq_image]
    rfl
  rw [hr, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro a _
  have hea : e a = c * a := rfl
  rw [hea, he, hpoly, Polynomial.rootMultiplicity_scaleRoots _ hn.isUnit.isRegular.left,
    (multiplier σ).map_mul, Units.val_mul, Complex.normSq_mul, ← hν]
  simp only [mul_right_inj' (show Complex.normSq c ≠ 0 from (Complex.normSq_pos.mpr hn).ne')]

/-- The signed centralizer weight is invariant under translation by the compact centre. -/
theorem centralizerSign_central_mul (z : Z₁) (γ : G) :
    centralizerSign D C ((z : G) * γ) = centralizerSign D C γ := by
  let first : ℕ → Prop → ℕ := fun m _ => (m / 2) * (m - m / 2)
  let second : ℕ → Prop → ℕ := fun m p => if p then m - 1 else 0
  change (-1 : ℂ) ^ (fixedRootSum D C first ((z : G) * γ) +
      fixedRootSum D C second ((z : G) * γ)) =
    (-1 : ℂ) ^ (fixedRootSum D C first γ + fixedRootSum D C second γ)
  rw [fixedRootSum_central_mul, fixedRootSum_central_mul]

private theorem semiconjBy_central_mul_iff {H : Type*} [Group H]
    {x z a b : H} (hz : Commute x z) :
    SemiconjBy x (z * a) (z * b) ↔ SemiconjBy x a b := by
  change x * (z * a) = (z * b) * x ↔ x * a = b * x
  rw [← mul_assoc x z a, hz.eq, mul_assoc z x a, mul_assoc z b x, mul_left_cancel_iff]

private theorem isConj_central_mul_iff {H : Type*} [Group H]
    {z a b : H} (hz : z ∈ Subgroup.center H) :
    IsConj (z * a) (z * b) ↔ IsConj a b :=
  exists_congr fun x => semiconjBy_central_mul_iff (Subgroup.mem_center_iff.mp hz (x : H))

open scoped TensorProduct

local notation "complexInclusion" => ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
local notation "realToComplex" => AlgebraInvolution.pointsMap σ complexInclusion

include C in
private theorem pointsMap_mem_center (z : Subgroup.center G) :
    realToComplex z.val ∈ Subgroup.center (AlgebraInvolution.Points σ ℂ) := by
  let f := AlgebraInvolution.changeCoefficients (A := A) complexInclusion
  have ha (a : A) : Commute (f z.val.realElement) ((1 : ℂ) ⊗ₜ[ℚ] a) := by
    simpa [f] using (realElement_commute_of_mem_center D C z ((1 : ℝ) ⊗ₜ[ℚ] a)).map f
  have h (y : ℂ ⊗[ℚ] A) : Commute (f z.val.realElement) y := by
    induction y using TensorProduct.inductionOn with
    | tmul c a =>
      have he : c ⊗ₜ[ℚ] a = c • ((1 : ℂ) ⊗ₜ[ℚ] a) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he]
      exact (ha a).smul_right c
    | add x y hx hy => exact hx.add_right hy
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (h (g.1.1 : ℂ ⊗[ℚ] A)).eq.symm
  · exact mul_comm _ _

include C in
/-- Translation by a compact central point preserves and reflects stable conjugacy. -/
theorem isStablyConjugate_central_mul_iff (z : Z₁) (γ δ : G) :
    IsStablyConjugate D ((z : G) * γ) ((z : G) * δ) ↔ IsStablyConjugate D γ δ := by
  change IsConj (realToComplex ((z : G) * γ)) (realToComplex ((z : G) * δ)) ↔ _
  rw [map_mul, map_mul]
  exact isConj_central_mul_iff (pointsMap_mem_center D C (centreNormOneToCentre D z))

omit [IsScalarTower E F A] in
private theorem scale_central_mul (z : Z₁) (γ : G) :
    scale σ ((z : G) * γ) = scale σ γ := by
  have hz : scale σ (z : G) = 1 := scale_normOne σ ⟨z.val, z.property.2⟩
  rw [scale_mul, hz, one_mul]

omit [IsScalarTower E F A] in
private theorem normalized_central_mul (z : Z₁) (γ : G) :
    normalized σ ((z : G) * γ) = centreNormOneToNormOne D z * normalized σ γ := by
  apply Subtype.ext
  change (scalarPoint σ (scale σ ((z : G) * γ)))⁻¹ * ((z : G) * γ) =
    (z : G) * ((scalarPoint σ (scale σ γ))⁻¹ * γ)
  rw [scale_central_mul, ← mul_assoc, ← mul_assoc,
    Subgroup.mem_center_iff.mp z.property.1 ((scalarPoint σ (scale σ γ))⁻¹)]

private theorem sliceCentralizer_central_mul (z : Z₁) (γ : G) :
    sliceCentralizer D ((z : G) * γ) = sliceCentralizer D γ := by
  ext x
  rw [mem_sliceCentralizer_iff_commute, mem_sliceCentralizer_iff_commute]
  exact semiconjBy_central_mul_iff (Subgroup.mem_center_iff.mp z.property.1 x.val)

local notation "V" γ:max => skewCommutant
  (harrisArchimedeanInvolution n Places C.distinguished) (pointMatrices D C γ)

private theorem skewCommutant_central_mul (z : Z₁) (γ : G) :
    V ((z : G) * γ) = V γ := by
  ext X
  change (_ ∧ Commute X (pointMatrices D C ((z : G) * γ))) ↔
    (_ ∧ Commute X (pointMatrices D C γ))
  apply and_congr_right'
  change (X * pointMatrices D C ((z : G) * γ) = pointMatrices D C ((z : G) * γ) * X) ↔
    (X * pointMatrices D C γ = pointMatrices D C γ * X)
  simp only [funext_iff, Pi.mul_apply]
  apply forall_congr'
  intro τ
  obtain ⟨c, hc, _, he⟩ := pointMatrices_central_mul D C z γ τ
  rw [he, mul_smul_comm, smul_mul_assoc, (smul_right_injective M hc).eq_iff]

section MeasureTransport

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

local instance subgroupMeasurableSpace (H : Subgroup Γ) : MeasurableSpace H := borel H
local instance subgroupBorelSpace (H : Subgroup Γ) : BorelSpace H := ⟨rfl⟩
local instance quotientMeasurableSpace (H : Subgroup Γ) : MeasurableSpace (LeftQuotient H) := borel _
local instance quotientBorelSpace (H : Subgroup Γ) : BorelSpace (LeftQuotient H) := ⟨rfl⟩

variable [IsTopologicalGroup Γ] [MeasurableSpace Γ] [BorelSpace Γ]

omit [IsTotallyReal E] [BorelSpace Γ] in
private theorem quotient_integral_eq_of_centralizer_eq
    [LocallyCompactSpace Γ] [T2Space Γ] [SecondCountableTopology Γ]
    {H K : Subgroup Γ} (e : H = K) (hK : IsClosed (K : Set Γ))
    {μ : Measure Γ} {η : Measure H} {η' : Measure K}
    [IsHaarMeasure η] [IsHaarMeasure η'] [IsMulRightInvariant η] [IsMulRightInvariant η']
    {ν : Measure (LeftQuotient H)} {ν' : Measure (LeftQuotient K)}
    (hν : IsCompatible H μ η ν) (hν' : IsCompatible K μ η' ν')
    {mat : Γ → Places → M} {V₀ : Submodule ℝ (Places → M)} {c : ℝ} (hc : 0 < c)
    (hB : ((productMatrixTraceForm (I := Places) (n := n)).restrict V₀).Nondegenerate)
    (hη : HasTraceDensity η (fun x => mat x.val) V₀ c)
    (hη' : HasTraceDensity η' (fun x => mat x.val) V₀ c)
    (p : LeftQuotient H → ℂ) (q : LeftQuotient K → ℂ)
    (hp : ∀ x : Γ, p (Quotient.mk _ x) = q (Quotient.mk _ x)) :
    (∫ x, p x ∂ν) = ∫ x, q x ∂ν' := by
  subst H
  let : LocallyCompactSpace K := hK.locallyCompactSpace
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set Γ)
  have he := eq_of_hasTraceDensity hB hc hη hη'
  subst η
  rw [IsCompatible.unique hK hν hν']
  congr 1
  exact funext fun a => Quotient.inductionOn a hp

end MeasureTransport

omit [IsScalarTower E F A] in
private theorem orbitalTest_central_mul_on_cosets (z : Z₁) (γ : G) (f : G → ℂ) (x : G₁) :
    twistedOrbitFunction (MonoidHom.id G₁) (normalized σ ((z : G) * γ))
      (orbitalTest D ((z : G) * γ) f) (Quotient.mk _ x) =
    twistedOrbitFunction (MonoidHom.id G₁) (normalized σ γ)
      (orbitalTest D γ (fun a => f ((z : G) * a))) (Quotient.mk _ x) := by
  simp only [twistedOrbitFunction_mk, MonoidHom.id_apply]
  unfold orbitalTest
  rw [scale_central_mul, normalized_central_mul]
  change f (scalarPoint σ (scale σ γ) *
    (x.val⁻¹ * ((z : G) * (normalized σ γ).val) * x.val)) =
    f ((z : G) * (scalarPoint σ (scale σ γ) * (x.val⁻¹ * (normalized σ γ).val * x.val)))
  congr 1
  rw [← mul_assoc x.val⁻¹, Subgroup.mem_center_iff.mp z.property.1 x.val⁻¹,
    mul_assoc (z : G) x.val⁻¹, mul_assoc (z : G) _ x.val,
    ← mul_assoc (scalarPoint σ (scale σ γ)), Subgroup.mem_center_iff.mp z.property.1
      (scalarPoint σ (scale σ γ)), mul_assoc (z : G)]

variable [Module.Finite ℚ A]

private theorem translated_hasTraceDensity {μ : Measure G₁} {γ : G} {c : ℝ} (z : Z₁)
    (P : OrbitalMeasures D C μ ((z : G) * γ) c) :
    HasTraceDensity P.centralizer (fun x => pointMatrices D C x.val.val) (V γ) c := by
  rw [← skewCommutant_central_mul D C z γ]
  exact P.normalizedDensity

set_option maxHeartbeats 500000 in
private theorem orbitalIntegral_central_mul {μ : Measure G₁} {γ : G} {c : ℝ}
    (hγ : IsSemisimple D C γ) (hc : 0 < c)
    (O : OrbitalMeasures D C μ γ c) (z : Z₁) (P : OrbitalMeasures D C μ ((z : G) * γ) c)
    (f : G → ℂ) :
    orbitalIntegral (normalized σ ((z : G) * γ)) P.quotient
      (orbitalTest D ((z : G) * γ) f) =
    orbitalIntegral (normalized σ γ) O.quotient (orbitalTest D γ (fun a => f ((z : G) * a))) := by
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : T2Space G₁ := t2Space_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : IsHaarMeasure P.centralizer := P.haar
  let : IsHaarMeasure O.centralizer := O.haar
  let : IsMulRightInvariant P.centralizer := P.rightInvariant
  let : IsMulRightInvariant O.centralizer := O.rightInvariant
  have hB : ((productMatrixTraceForm (I := Places) (n := n)).restrict (V γ)).Nondegenerate :=
    productMatrixTraceForm_nondegenerate_skewCommutant
      (fun τ => if τ = C.distinguished then n - 1 else n) (pointMatrixUnit D C γ)
      (multiplier σ γ) hγ (pointMatrices_similitude D C γ)
  let mat : G₁ → Places → M := fun x => pointMatrices D C x.val
  have hP : HasTraceDensity P.centralizer (fun x => mat x.val) (V γ) c :=
    translated_hasTraceDensity D C z P
  have hO : HasTraceDensity O.centralizer (fun x => mat x.val) (V γ) c :=
    O.normalizedDensity
  exact quotient_integral_eq_of_centralizer_eq
    (Γ := G₁) (H := sliceCentralizer D ((z : G) * γ)) (K := sliceCentralizer D γ)
    (μ := μ) (η := P.centralizer) (η' := O.centralizer) (ν := P.quotient) (ν' := O.quotient)
    (mat := mat) (V₀ := V γ)
    (sliceCentralizer_central_mul D z γ) (isClosed_sliceCentralizer D γ)
    P.compatible O.compatible hc hB hP hO _ _ (orbitalTest_central_mul_on_cosets D z γ f)

private theorem castDensity_quotient {μ : Measure G₁} {γ : G} {c c' : ℝ}
    (h : c = c') (O : OrbitalMeasures D C μ γ c) :
    (show OrbitalMeasures D C μ γ c' from h ▸ O).quotient = O.quotient := by
  subst c'
  rfl

/-- Translate the stable representatives and choose measures of density scale one
for their centralizers. -/
def StableClassMeasures.centralMul {μ : Measure G₁} [IsHaarMeasure μ] {γ : G}
    (N : StableClassMeasures D C μ γ) (z : Z₁) : StableClassMeasures D C μ ((z : G) * γ) where
  densityScale := 1
  densityScale_pos := zero_lt_one
  size := N.size
  representatives i := (z : G) * N.representatives i
  semisimple i := isSemisimple_central_mul D C z (N.semisimple i)
  inStableClass i := (isStablyConjugate_central_mul_iff D C z γ _).mpr (N.inStableClass i)
  distinct _ _ hij h := N.distinct hij ((isConj_central_mul_iff z.property.1).mp h)
  exhaustive δ h := by
    have h' : IsStablyConjugate D ((z : G) * γ) ((z : G) * ((z : G)⁻¹ * δ)) := by
      simpa only [mul_inv_cancel_left] using h
    obtain ⟨i, hi⟩ := N.exhaustive _ ((isStablyConjugate_central_mul_iff D C z _ _).mp h')
    exact ⟨i, by simpa only [mul_inv_cancel_left] using (isConj_central_mul_iff z.property.1).mpr hi⟩
  orbital i := Classical.choice (nonempty_normalized_orbitalMeasures D C μ _
    (isSemisimple_central_mul D C z (N.semisimple i)))
  compactForm h := Classical.choice (nonempty_normalized_compactFormMeasure D C _ h)

/-- In the translated stable class, the orbital measures can be chosen so that the signed
integral evaluates the centrally translated test function on the original class. -/
theorem exists_stableClassMeasures_central_mul {μ : Measure G₁} [IsHaarMeasure μ] {γ : G}
    (N : StableClassMeasures D C μ γ) (hN : N.densityScale = 1) (z : Z₁) :
    ∃ N' : StableClassMeasures D C μ ((z : G) * γ), ∀ f : G → ℂ,
      stableOrbitalIntegral D C N' f =
        stableOrbitalIntegral D C N (fun g => f ((z : G) * g)) := by
  refine ⟨N.centralMul D C z, fun f => ?_⟩
  unfold stableOrbitalIntegral
  apply Finset.sum_congr rfl
  intro i _
  change centralizerSign D C ((z : G) * N.representatives i) *
    orbitalIntegral (normalized σ ((z : G) * N.representatives i))
      ((N.centralMul D C z).orbital i).quotient
      (orbitalTest D ((z : G) * N.representatives i) f) = _
  rw [centralizerSign_central_mul]
  let O : OrbitalMeasures D C μ (N.representatives i) 1 := hN ▸ N.orbital i
  have hO : O.quotient = (N.orbital i).quotient := castDensity_quotient D C hN (N.orbital i)
  rw [← hO]
  exact congrArg (centralizerSign D C (N.representatives i) * ·)
    (orbitalIntegral_central_mul D C (N.semisimple i) zero_lt_one O z
      ((N.centralMul D C z).orbital i) f)

end Langlands.Shimura.KottwitzReal
