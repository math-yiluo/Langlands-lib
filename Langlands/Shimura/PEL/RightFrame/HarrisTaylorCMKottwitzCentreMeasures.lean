import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCentreTranslation
import Langlands.Shimura.PEL.HarrisCentralAverage

/-! # Centralizer measures under compact central translation -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 650000

open NumberField Matrix MeasureTheory MeasureTheory.Measure
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

namespace Langlands.Shimura.KottwitzReal

open private skewCentralizer compactMatrices from Langlands.Shimura.PEL.HarrisKottwitzRealTests
open private realToComplex complexPlace complexPlace_realToComplex
  from Langlands.Shimura.PEL.HarrisKottwitzStableInvariants

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F]
    [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
    [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => normOne σ
local notation "Z₁" => (Subgroup.center G ⊓ normOne σ : Subgroup G)
local notation "I" => E →+* ℝ
local notation "M" => Matrix (Fin n) (Fin n) ℂ

omit [IsScalarTower E F A] in
private theorem commute_centreNormOne (z : Z₁) (g : G) : Commute g z.val :=
  Subgroup.mem_center_iff.mp z.property.1 g

include C in
theorem scale_centreNormOne_mul (z : Z₁) (γ : G) :
    scale σ (z.val * γ) = scale σ γ := by
  apply Units.ext
  change Real.sqrt |(multiplier σ (z.val * γ) : ℝ)| = Real.sqrt |(multiplier σ γ : ℝ)|
  rw [map_mul, multiplier_centreNormOne D C z, one_mul]

include C in
theorem normalized_centreNormOne_mul (z : Z₁) (γ : G) :
    normalized σ (z.val * γ) = centreNormOneToNormOne D z * normalized σ γ := by
  apply Subtype.ext
  change (scalarPoint σ (scale σ (z.val * γ)))⁻¹ * (z.val * γ) =
    z.val * ((scalarPoint σ (scale σ γ))⁻¹ * γ)
  rw [scale_centreNormOne_mul D C z γ, ← mul_assoc, (commute_centreNormOne D z _).eq, mul_assoc]

private theorem commute_mul_iff_of_commute {H : Type*} [Group H] {x z y : H}
    (h : Commute x z) : Commute x (z * y) ↔ Commute x y := by
  change x * (z * y) = (z * y) * x ↔ x * y = y * x
  rw [← mul_assoc x, h.eq, mul_assoc z x, mul_assoc z y, mul_right_inj]

theorem sliceCentralizer_centreNormOne_mul (z : Z₁) (γ : G) :
    sliceCentralizer D (z.val * γ) = sliceCentralizer D γ := by
  ext x
  simp only [mem_sliceCentralizer_iff_commute]
  exact commute_mul_iff_of_commute (commute_centreNormOne D z x.val)

private theorem isConj_mul_iff_of_central {H : Type*} [Group H] {z x y : H}
    (hz : ∀ h : H, Commute h z) : IsConj (z * x) (z * y) ↔ IsConj x y := by
  simp only [isConj_iff]
  apply exists_congr
  intro h
  rw [← mul_assoc h, (hz h).eq, mul_assoc z h, mul_assoc z (h * x), mul_right_inj]

include C in
private theorem commute_complex_centreNormOne (z : Z₁) (g : AlgebraInvolution.Points σ ℂ) :
    Commute g (realToComplex D z.val) := by
  let e : AlgebraInvolution.Points σ ℂ ≃* (I → Mˣ) × ℂˣ :=
    C.scalarGroupSplitting D.totallyRealBasis ℂ
  change g * realToComplex D z.val = realToComplex D z.val * g
  apply e.injective
  rw [e.map_mul, e.map_mul]
  apply Prod.ext
  · funext τ
    apply Units.ext
    have hs : ((e (realToComplex D z.val)).1 τ : M) =
        Matrix.scalar (Fin n) (centreMatrixScalar D C z τ) :=
      (complexPlace_realToComplex D C z.val τ).trans (pointMatrices_centreNormOne D C z τ)
    change ((e g).1 τ : M) * ((e (realToComplex D z.val)).1 τ : M) =
      ((e (realToComplex D z.val)).1 τ : M) * ((e g).1 τ : M)
    rw [hs]
    exact (Matrix.scalar_comm _ (fun r => Commute.all _ _) _).symm
  · exact mul_comm _ _

include C in
theorem isStablyConjugate_centreNormOne_mul_iff (z : Z₁) (γ δ : G) :
    IsStablyConjugate D (z.val * γ) (z.val * δ) ↔ IsStablyConjugate D γ δ := by
  change IsConj (realToComplex D (z.val * γ)) (realToComplex D (z.val * δ)) ↔ _
  simp only [map_mul]
  exact isConj_mul_iff_of_central (commute_complex_centreNormOne D C z)

private theorem commute_smul_placewise_iff (z : Z₁) (X Y : I → M) :
    Commute X (fun τ => centreMatrixScalar D C z τ • Y τ) ↔ Commute X Y := by
  change X * _ = _ * X ↔ X * Y = Y * X
  simp only [funext_iff, Pi.mul_apply, Matrix.mul_smul, Matrix.smul_mul]
  exact forall_congr' fun τ => (smul_right_injective M (centreMatrixScalar_ne_zero D C z τ)).eq_iff

private theorem skewCentralizer_smul_placewise (s : AlgebraInvolution ℝ (I → M))
    (z : Z₁) (Y : I → M) :
    skewCentralizer s (fun τ => centreMatrixScalar D C z τ • Y τ) = skewCentralizer s Y := by
  ext X
  change (s X = -X ∧ Commute X (fun τ => centreMatrixScalar D C z τ • Y τ)) ↔
    (s X = -X ∧ Commute X Y)
  rw [commute_smul_placewise_iff D C z X Y]

private def compactCentrePoint (z : Z₁) : CompactUnitaryPoints E n := fun τ => by
  let u := Matrix.scalar (Fin n) (centreMatrixScalar D C z τ)
  have hu : u ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    simp only [u, Matrix.scalar_apply, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    change centreMatrixScalar D C z τ * star (centreMatrixScalar D C z τ) = 1
    rw [Complex.star_def, Complex.mul_conj, normSq_centreMatrixScalar D C z, Complex.ofReal_one]
  refine ⟨Unitary.toUnits ⟨u, hu⟩, ?_⟩
  change Unitary.toUnits ⟨u, hu⟩ ∈ (signatureAdjoint n n).unitary
  rw [(signatureAdjoint n n).mem_unitary_iff, signatureAdjoint_self_apply]
  exact Matrix.mem_unitaryGroup_iff.mp hu

private theorem compactMatrices_centreNormOne_mul (z : Z₁) (p : CompactUnitaryPoints E n) :
    compactMatrices (compactCentrePoint D C z * p) =
      fun τ => centreMatrixScalar D C z τ • compactMatrices p τ := by
  funext τ
  exact (Matrix.smul_eq_diagonal_mul _ _).symm

private theorem compactCentralizer_centreNormOne_mul (z : Z₁) (p : CompactUnitaryPoints E n) :
    compactCentralizer (compactCentrePoint D C z * p) = compactCentralizer p := by
  ext x
  simp only [compactCentralizer, Subgroup.mem_centralizer_singleton_iff]
  apply commute_mul_iff_of_commute
  change x * compactCentrePoint D C z = compactCentrePoint D C z * x
  funext τ
  apply Subtype.ext
  apply Units.ext
  exact (Matrix.scalar_comm _ (fun r => Commute.all _ _) _).symm

private abbrev realDensitySpace (γ : G) : Submodule ℝ (I → M) :=
  skewCentralizer (harrisArchimedeanInvolution n I C.distinguished) (pointMatrices D C γ)

private abbrev compactDensitySpace (p : CompactUnitaryPoints E n) : Submodule ℝ (I → M) :=
  skewCentralizer (AlgebraInvolution.pi fun _ : I => signatureAdjoint n n) (compactMatrices p)

private theorem realDensitySpace_centreNormOne_mul (z : Z₁) (γ : G) :
    realDensitySpace D C (z.val * γ) = realDensitySpace D C γ := by
  have hm : pointMatrices D C (z.val * γ) =
      fun τ => centreMatrixScalar D C z τ • pointMatrices D C γ τ :=
    funext (pointMatrices_centreNormOne_mul D C z γ)
  unfold realDensitySpace
  rw [hm, skewCentralizer_smul_placewise D C]

private theorem compactDensitySpace_centreNormOne_mul (z : Z₁) (p : CompactUnitaryPoints E n) :
    compactDensitySpace (compactCentrePoint D C z * p) = compactDensitySpace p := by
  unfold compactDensitySpace
  rw [compactMatrices_centreNormOne_mul D C, skewCentralizer_smul_placewise D C]

variable [Module.Finite ℚ A]

private local instance (H : Subgroup G₁) : MeasurableSpace H := borel H
private local instance (H : Subgroup G₁) : MeasurableSpace (LeftQuotient H) := borel _
private local instance (H : Subgroup (CompactUnitaryPoints E n)) : MeasurableSpace H := borel H
private local instance (H : Subgroup G₁) : BorelSpace H := ⟨rfl⟩
private local instance (H : Subgroup G₁) : BorelSpace (LeftQuotient H) := ⟨rfl⟩
private local instance (H : Subgroup (CompactUnitaryPoints E n)) : BorelSpace H := ⟨rfl⟩
local instance : SecondCountableTopology G₁ := secondCountableTopology_normOne σ

private def castCentralizerMeasure {J : Type*} [Group J] [TopologicalSpace J] {H H' : Subgroup J}
    (h : H = H') (ν : @Measure H (borel H)) : @Measure H' (borel H') :=
  Eq.ndrec (motive := fun K : Subgroup J => @Measure K (borel K)) ν h

private def castOrbitalQuotientMeasure {H H' : Subgroup G₁} (h : H = H')
    (ν : Measure (LeftQuotient H)) : Measure (LeftQuotient H') :=
  Eq.ndrec (motive := fun K : Subgroup G₁ => Measure (LeftQuotient K)) ν h

/-- Translation transports the real Haar and quotient measures along the equality of
centralizers. The trace-density subspace is preserved. -/
def OrbitalMeasures.centreTranslate {μ : Measure G₁} {c : ℝ} {γ : G} (z : Z₁)
    (P : OrbitalMeasures D C μ γ c) :
    OrbitalMeasures D C μ (z.val * γ) c := by
  have hdata (H : Subgroup G₁) (hH : sliceCentralizer D γ = H)
      (V : Submodule ℝ (I → M)) (hV : realDensitySpace D C γ = V) :
      let μH := castCentralizerMeasure hH P.centralizer
      let μQ := castOrbitalQuotientMeasure D hH P.quotient
      IsHaarMeasure μH ∧ ∃ hr : IsMulRightInvariant μH,
        letI := hr
        HasTraceDensity μH (fun g => pointMatrices D C (g.1.1)) V c ∧ IsCompatible H μ μH μQ := by
    subst H
    subst V
    exact ⟨P.haar, P.rightInvariant, P.normalizedDensity, P.compatible⟩
  exact
    let hH := (sliceCentralizer_centreNormOne_mul D z γ).symm
    let hV := (realDensitySpace_centreNormOne_mul D C z γ).symm
    let h := hdata _ hH _ hV
    let hr := h.2.choose
    let hs := h.2.choose_spec
    { centralizer := castCentralizerMeasure hH P.centralizer
      haar := h.1
      rightInvariant := hr
      normalizedDensity := hs.1
      quotient := castOrbitalQuotientMeasure D hH P.quotient
      compatible := hs.2 }

/-- The quotient measure of the translated real package is the original measure on the
identified quotient. -/
private theorem OrbitalMeasures.centreTranslate_quotient {μ : Measure G₁} {c : ℝ} {γ : G} (z : Z₁)
    (P : OrbitalMeasures D C μ γ c) :
    (P.centreTranslate D C z).quotient =
      castOrbitalQuotientMeasure D (sliceCentralizer_centreNormOne_mul D z γ).symm P.quotient :=
  rfl

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem integral_castOrbitalQuotientMeasure {H H' : Subgroup G₁} (h : H = H')
    (ν : Measure (LeftQuotient H)) (f : LeftQuotient H → ℂ) (f' : LeftQuotient H' → ℂ)
    (hf : ∀ x : G₁, f' (Quotient.mk _ x) = f (Quotient.mk _ x)) :
    (∫ x, f' x ∂castOrbitalQuotientMeasure D h ν) = ∫ x, f x ∂ν := by
  subst H'
  change (∫ x, f' x ∂ν) = ∫ x, f x ∂ν
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => Quotient.inductionOn x hf)

/-- In the translated measure package, the orbital integral of `f` equals the
original integral of `g ↦ f (z * g)`. -/
theorem OrbitalMeasures.orbitalIntegral_centreTranslate {μ : Measure G₁} {c : ℝ} {γ : G}
    (z : Z₁) (P : OrbitalMeasures D C μ γ c) (f : G → ℂ) :
    orbitalIntegral (normalized σ (z.val * γ)) (P.centreTranslate D C z).quotient
        (orbitalTest D (z.val * γ) f) =
      orbitalIntegral (normalized σ γ) P.quotient (orbitalTest D γ fun g => f (z.val * g)) := by
  unfold orbitalIntegral
  rw [P.centreTranslate_quotient D C z]
  apply integral_castOrbitalQuotientMeasure
  intro x
  simp only [twistedOrbitFunction_mk, MonoidHom.id_apply, orbitalTest, normalized_centreNormOne_mul D C,
    scale_centreNormOne_mul D C, Subgroup.coe_mul, Subgroup.coe_inv]
  congr 1
  change scalarPoint σ (scale σ γ) * (x.val⁻¹ * (z.val * (normalized σ γ).val) * x.val) =
    z.val * (scalarPoint σ (scale σ γ) * (x.val⁻¹ * (normalized σ γ).val * x.val))
  rw [← mul_assoc x.val⁻¹, (commute_centreNormOne D z x.val⁻¹).eq,
    mul_assoc z.val x.val⁻¹, mul_assoc z.val, ← mul_assoc (scalarPoint σ (scale σ γ)),
    (commute_centreNormOne D z (scalarPoint σ (scale σ γ))).eq, mul_assoc]

/-- In the compact form, scalar translation preserves the centralizer, the trace-density
subspace and the volume. -/
def CompactFormMeasure.centreTranslate {c : ℝ} {γ : G} (z : Z₁)
    (P : CompactFormMeasure D C γ c) :
    CompactFormMeasure D C (z.val * γ) c := by
  let p := compactCentrePoint D C z * P.point
  let hH : compactCentralizer P.point = compactCentralizer p :=
    (compactCentralizer_centreNormOne_mul D C z P.point).symm
  have hdata (H : Subgroup (CompactUnitaryPoints E n)) (h : compactCentralizer P.point = H)
      (V : Submodule ℝ (I → M)) (hV : compactDensitySpace P.point = V) :
      let ν := castCentralizerMeasure h P.measure
      IsHaarMeasure ν ∧
        HasTraceDensity ν (fun g => compactMatrices g.val) V c ∧
        ν Set.univ = P.measure Set.univ := by
    subst H
    subst V
    exact ⟨P.haar, P.normalizedDensity, rfl⟩
  have h := hdata _ hH _ (compactDensitySpace_centreNormOne_mul D C z P.point).symm
  refine { point := p
           spectrum := ?_
           measure := castCentralizerMeasure hH P.measure
           haar := h.1
           normalizedDensity := h.2.1
           volume_pos := ?_ }
  · intro τ
    change (compactMatrices (compactCentrePoint D C z * P.point) τ).charpoly = _
    rw [compactMatrices_centreNormOne_mul D C z P.point,
      Langlands.BaseChange.AuxiliaryTransfer.charpoly_smul_eq_scaleRoots
        (centreMatrixScalar_ne_zero D C z τ),
      P.spectrum, normalized_centreNormOne_mul D C z γ]
    exact (charpoly_centreNormOne_mul D C z (normalized σ γ).val τ).symm
  · change 0 < (castCentralizerMeasure hH P.measure Set.univ).toReal
    rw [h.2.2]
    exact P.volume_pos

omit [Module.Finite ℚ A] in
theorem CompactFormMeasure.centreTranslate_volume {c : ℝ} {γ : G} (z : Z₁)
    (P : CompactFormMeasure D C γ c) :
    (P.centreTranslate D C z).measure Set.univ = P.measure Set.univ := by
  have hvol (H : Subgroup (CompactUnitaryPoints E n)) (h : compactCentralizer P.point = H) :
      castCentralizerMeasure h P.measure Set.univ = P.measure Set.univ := by
    subst H
    rfl
  exact hvol _ (compactCentralizer_centreNormOne_mul D C z P.point).symm

/-- Multiplication by a compact central element sends the representatives and Haar
measures of a stable class to those of the translated stable class. -/
def StableClassMeasures.centreTranslate {μ : Measure G₁} {γ : G} (z : Z₁)
    (P : StableClassMeasures D C μ γ) : StableClassMeasures D C μ (z.val * γ) where
  densityScale := P.densityScale
  densityScale_pos := P.densityScale_pos
  size := P.size
  representatives i := z.val * P.representatives i
  semisimple i := isSemisimple_centreNormOne_mul D C z (P.semisimple i)
  inStableClass i := (isStablyConjugate_centreNormOne_mul_iff D C z _ _).mpr (P.inStableClass i)
  distinct := fun _ _ h hconj =>
    P.distinct h ((isConj_mul_iff_of_central (commute_centreNormOne D z)).mp hconj)
  exhaustive := by
    intro δ h
    have hd : z.val * (z.val⁻¹ * δ) = δ := mul_inv_cancel_left _ _
    rw [← hd, isStablyConjugate_centreNormOne_mul_iff D C] at h
    obtain ⟨i, hi⟩ := P.exhaustive _ h
    exact ⟨i, hd ▸ (isConj_mul_iff_of_central (commute_centreNormOne D z)).mpr hi⟩
  orbital i := (P.orbital i).centreTranslate D C z
  compactForm h := (P.compactForm ((isElliptic_centreNormOne_mul_iff D C z γ).mp h)).centreTranslate D C z

theorem StableClassMeasures.stableOrbitalIntegral_centreTranslate {μ : Measure G₁} {γ : G}
    (z : Z₁) (P : StableClassMeasures D C μ γ) (f : G → ℂ) :
    stableOrbitalIntegral D C (P.centreTranslate D C z) f =
      stableOrbitalIntegral D C P (fun g => f (z.val * g)) := by
  unfold stableOrbitalIntegral
  apply Finset.sum_congr rfl
  intro i _
  change centralizerSign D C (z.val * P.representatives i) *
    orbitalIntegral (normalized σ (z.val * P.representatives i))
      ((P.orbital i).centreTranslate D C z).quotient (orbitalTest D (z.val * P.representatives i) f) = _
  rw [centralizerSign_centreNormOne_mul D C, (P.orbital i).orbitalIntegral_centreTranslate D C z]

end Langlands.Shimura.KottwitzReal
