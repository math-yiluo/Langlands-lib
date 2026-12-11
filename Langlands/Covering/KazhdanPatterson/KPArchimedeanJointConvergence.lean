import Langlands.Covering.KazhdanPatterson.KPStarSectionIntegralMajorant
import Langlands.Global.IwasawaWeightPlaceFactorization
import Langlands.LocalFactor.ArchimedeanScaling
import Langlands.Representation.NormalizedIntertwining.Archimedean.PositiveIntertwiningConvergence
import Mathlib.MeasureTheory.Integral.Pi

/-! # Absolute convergence on the joint archimedean inversion coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open PrimitiveAdelicHeight IwasawaWeightPlaceFactorization
open Langlands.LocalFactor.Archimedean Langlands.NormalizedIntertwining.Archimedean
open PositiveIntertwining SphericalWeight
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {m : ℕ}

set_option quotPrecheck false

local notation "r" => (m + 1)
local notation "R" => {q : NumberField.InfinitePlace K // q.IsReal}
local notation "C" => {q : NumberField.InfinitePlace K // q.IsComplex}
local notation "W" => Equiv.Perm (Fin r)

set_option quotPrecheck true

/-- Inversion coordinates with a possibly different Weyl element at each infinite place. -/
abbrev KPArchimedeanJointCoordinates (wR : R → W) (wC : C → W) :=
  (∀ q : R, InversionRoot (wR q) → ℝ) × (∀ q : C, InversionRoot (wC q) → ℂ)

/-- The product of the chosen real and complex additive Haar measures. -/
abbrev kpArchimedeanJointMeasure (wR : R → W) (wC : C → W) :
    Measure (KPArchimedeanJointCoordinates wR wC) :=
  (Measure.pi fun q : R => Measure.pi fun _ : InversionRoot (wR q) => (volume : Measure ℝ)).prod
    (Measure.pi fun q : C => Measure.pi fun _ : InversionRoot (wC q) => complexStandardMeasure.measure)

/-- Local spherical weights are integrable along inversion coordinates when
the inducing exponents are strictly decreasing. -/
theorem integrable_sphericalWeight_inversionCoordinates {F : Type} [RCLike F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    (μ : Measure F) [μ.IsAddHaarMeasure] (w : W) (l : Fin r → ℝ)
    (hl : ∀ i j : Fin r, i < j → l j < l i) (y : GeneralLinear r F) :
    Integrable (fun x => sphericalWeight (fun i => (Module.finrank ℝ F : ℝ) * (l i + borelRho r i))
      ((permutation r F w)⁻¹ * ((inversionCoordinates w).symm x).val * y))
      (Measure.pi fun _ : InversionRoot w => μ) := by
  let e (i : Fin r) := (Module.finrank ℝ F : ℝ) * (l i + borelRho r i)
  let g (x : InversionRoot w → F) := (permutation r F w)⁻¹ * ((inversionCoordinates w).symm x).val * y
  have hg : Continuous g := (continuous_const.mul
    (continuous_subtype_val.comp (inversionCoordinates w).symm.continuous)).mul continuous_const
  have hre : RootCondition F w e := by
    intro i j hij _
    change (Module.finrank ℝ F : ℝ) * ((j.val : ℝ) - i.val) <
      (Module.finrank ℝ F : ℝ) * (l i + borelRho r i) -
        (Module.finrank ℝ F : ℝ) * (l j + borelRho r j)
    rw [← mul_sub]
    apply mul_lt_mul_of_pos_left _ (Nat.cast_pos.mpr Module.finrank_pos)
    simp only [borelRho]
    linarith [hl i j hij]
  refine ⟨((continuous_sphericalWeight e).comp hg).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => (sphericalWeight_pos e (g x)).le)]
  exact positiveIntegral_spherical_lt_top μ w hre y

/-- Trivial finite projection implies integrality at every finite place. -/
theorem isIntegralOutside_of_finite_eq_one {p : AdelicGL K r}
    (hp : AdelicGL.finite K r p = 1) : IsIntegralOutside ∅ p := by
  intro q _
  have hq : finiteComponent q p = 1 := by
    apply Matrix.GeneralLinearGroup.ext
    intro i j
    change (AdelicGL.finite K r p i j) q = _
    rw [hp]
    by_cases hij : i = j <;> simp [hij] <;> rfl
  rw [hq]
  exact one_mem _

variable {E : Type v} [TopologicalSpace E]

/-- A spherical bound on the purely archimedean arguments gives absolute
convergence in all the archimedean inversion coordinates. -/
def KPArchimedeanJointConvergenceStatement (p : E → AdelicGL K r) : Prop :=
  ∀ (l : Fin r → ℝ), (∀ i j : Fin r, i < j → l j < l i) →
  ∀ (f : E → ℂ), Continuous f →
  ∀ (M : ℝ), (∀ e : E, AdelicGL.finite K r (p e) = 1 →
    ‖f e‖ ≤ M * iwasawaWeight K r (fun i => l i + borelRho r i) (p e)) →
  ∀ (wR : R → W) (wC : C → W) (yR : R → GeneralLinear r ℝ) (yC : C → GeneralLinear r ℂ)
    (g : KPArchimedeanJointCoordinates wR wC → E), Continuous g →
    (∀ x, AdelicGL.finite K r (p (g x)) = 1) →
    (∀ x q, realPart q (p (g x)) =
      (permutation r ℝ (wR q))⁻¹ * ((inversionCoordinates (wR q)).symm (x.1 q)).val * yR q) →
    (∀ x q, complexPart q (p (g x)) =
      (permutation r ℂ (wC q))⁻¹ * ((inversionCoordinates (wC q)).symm (x.2 q)).val * yC q) →
    Integrable (fun x => f (g x)) (kpArchimedeanJointMeasure wR wC)

set_option maxHeartbeats 850000 in
theorem kpArchimedeanJointConvergence (p : E → AdelicGL K r) :
    KPArchimedeanJointConvergenceStatement p := by
  intro l hl f hf M hM wR wC yR yC g hg hfin hR hC
  let e (i : Fin r) := l i + borelRho r i
  let φR (q : R) (x : InversionRoot (wR q) → ℝ) :=
    sphericalWeight e ((permutation r ℝ (wR q))⁻¹ * ((inversionCoordinates (wR q)).symm x).val * yR q)
  let φC (q : C) (x : InversionRoot (wC q) → ℂ) :=
    sphericalWeight (fun i => 2 * e i)
      ((permutation r ℂ (wC q))⁻¹ * ((inversionCoordinates (wC q)).symm x).val * yC q)
  have hφR (q : R) : Integrable (φR q) (Measure.pi fun _ : InversionRoot (wR q) => volume) := by
    simpa only [Module.finrank_self, Nat.cast_one, one_mul, φR, e] using
      integrable_sphericalWeight_inversionCoordinates volume (wR q) l hl (yR q)
  let : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  have hφC (q : C) : Integrable (φC q)
      (Measure.pi fun _ : InversionRoot (wC q) => complexStandardMeasure.measure) := by
    simpa only [Complex.finrank_real_complex, Nat.cast_ofNat, φC, e] using
      integrable_sphericalWeight_inversionCoordinates complexStandardMeasure.measure (wC q) l hl (yC q)
  have hφ := (Integrable.fintype_prod_dep hφR).mul_prod (Integrable.fintype_prod_dep hφC)
  refine (hφ.const_mul M).mono' (hf.comp hg).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  have hx := hM (g x) (hfin x)
  rw [iwasawaWeight_eq_prod ∅ e (isIntegralOutside_of_finite_eq_one (hfin x)),
    Finset.univ_eq_empty_iff.mpr (inferInstance : IsEmpty (↑(∅ : Finset (FinitePlace K))))] at hx
  simp only [Finset.prod_empty, mul_one, hR, hC] at hx
  exact hx

section PowerCenter

variable {n : ℕ} [NeZero n] {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (c : ℤ)
  (σ : RationalGL K (m + 1) →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (m + 1) γ)

set_option maxHeartbeats 1000000 in
/-- The power-center induced space has the spherical bound needed on purely
archimedean arguments. -/
theorem kpPowerCenterInduced_archimedeanSphericalBound {ε : A →* ℂˣ}
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {f : D.cocycle.Extension → ℂ}
    (hf : f ∈ (letI := D.adelicTopology; borelInducedFunctions (kpNumberFieldAdelicProjection D)
      (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) (kpPowerCenterPreimage D c)
      (kpPowerCenterPreimage_le_borelPreimage D c) ω)) :
    ∃ M : ℝ, 0 < M ∧ ∀ e : D.cocycle.Extension,
      AdelicGL.finite K r (kpNumberFieldAdelicProjection D e) = 1 →
      ‖f e‖ ≤ M * iwasawaWeight K r (fun i => l i + borelRho r i)
        (kpNumberFieldAdelicProjection D e) := by
  have hStar : IsKPStarCharacter D c σ (kpPowerCenterPreimage D c) le_rfl ω ω := by
    refine ⟨hω.1, ?_, hω.2.2⟩
    intro z
    rfl
  have hB := kpStarSection_exists_norm_le_iwasawaWeight D hA hOpen hπ c σ hσ
    (H := kpPowerCenterPreimage D c) (ω := ω) (ω' := ω) (l := l)
    le_rfl (kpPowerCenterPreimage_le_borelPreimage D c) hl hStar hf ∅
  obtain ⟨M, hM, hbound⟩ := hB
  refine ⟨M, hM, ?_⟩
  intro e he
  exact hbound e (isIntegralOutside_of_finite_eq_one he)

end PowerCenter

end Langlands.KazhdanPatterson
