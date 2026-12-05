import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Global.AdelicBlockCompactProduct
import Langlands.Global.AdelicBlockSmoothScalarSections
import Langlands.Representation.Archimedean.CompactPolynomialSections
import Langlands.Representation.Archimedean.RealInductionStagesFamily

/-! # Averaged compact tests for adelic block sections -/

noncomputable section

open MeasureTheory NumberField
open scoped BigOperators Classical ContDiff Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 85000

namespace Langlands.Global.AdelicBlockScalarSections

open Langlands.Archimedean Langlands.Automorphic Langlands.GeneralLinear
  AdelicBlockParabolic AdelicBlockDeterminantCharacter PrimitiveAdelicHeight

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)

local notation "H" => compactIntersection B F
local notation "K" => standardCompact F n
local notation "M" => FullLevi F B
local notation "projM" => B.leviProjection (Adeles F)

local instance : T2Space (Adeles F) := adeles_t2Space F

instance compactIntersectionMeasurableSpace : MeasurableSpace H := borel H

instance compactIntersectionBorelSpace : BorelSpace H := ⟨rfl⟩

private instance compactSpace_compactIntersection : CompactSpace H :=
  isCompact_iff_compactSpace.mp
    ((B.isClosed_parabolic (Adeles F)).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_standardCompact F n))

/-- Haar probability on the intersection of the actual block parabolic and the standard
adelic compact subgroup. -/
def compactIntersectionHaar : Measure H :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H)

instance compactIntersectionHaar_isHaarMeasure : (compactIntersectionHaar F B).IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))

instance compactIntersectionHaar_isProbabilityMeasure :
    IsProbabilityMeasure (compactIntersectionHaar F B) :=
  ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))⟩

instance compactIntersectionHaar_isMulRightInvariant :
    (compactIntersectionHaar F B).IsMulRightInvariant :=
  Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace _

/-- The inclusion from the compact parabolic intersection into the standard compact. -/
def compactIntersectionInclusion : H →ₜ* K where
  toFun h := ⟨h.val.val, h.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

local notation "ι" => compactIntersectionInclusion F B
local notation "dh" => compactIntersectionHaar F B

/-- Average a scalar angular test against a Levi coefficient in the compact picture. -/
def compactAverageSlice (a : K → ℂ) (v : M → ℂ) (k : K) (m : M) : ℂ :=
  ∫ h : H, a (ι h * k) * v (m * (projM h.val)⁻¹) ∂dh

theorem compactAverageSlice_covariance (a : K → ℂ) (v : M → ℂ)
    (h₀ : H) (k : K) (m : M) :
    compactAverageSlice F B a v (ι h₀ * k) m =
      compactAverageSlice F B a v k (m * projM h₀.val) := by
  unfold compactAverageSlice
  rw [← integral_mul_right_eq_self (μ := dh)
    (fun h : H => a (ι h * k) * v ((m * projM h₀.val) * (projM h.val)⁻¹)) h₀]
  apply integral_congr_ae
  filter_upwards with h
  rw [map_mul, Subgroup.coe_mul, map_mul, mul_inv_rev, mul_assoc (ι h),
    mul_assoc m, ← mul_assoc (projM h₀.val), mul_inv_cancel, one_mul]

private theorem integrable_compactAverageSlice (a : K → ℂ) (v : M → ℂ)
    (ha : Continuous a) (hv : Continuous v) (k : K) (m : M) :
    Integrable (fun h : H => a (ι h * k) * v (m * (projM h.val)⁻¹)) dh := by
  have hμ : Continuous fun h : H => projM h.val :=
    (B.leviProjectionContinuous (Adeles F)).continuous.comp continuous_subtype_val
  exact ((ha.comp ((compactIntersectionInclusion F B).continuous.mul continuous_const)).mul
    (hv.comp (continuous_const.mul hμ.inv))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

variable (S : ∀ i : Fin B.length, OperatorRealization F (B.size i))

local notation "W" => coefficientValues F B S

/-- If the coefficient orbit lies in a finite-dimensional subspace of the realized
coefficients, the averaged slices lie in the same coefficient space and extend to a
scalar section. -/
theorem exists_realizedSection_compactAverage (a : K → ℂ) (v : M → ℂ)
    (ha : Continuous a) (hv : Continuous v)
    (V : Submodule ℂ (M → ℂ)) [FiniteDimensional ℂ V] (hV : V ≤ W)
    (hOrbit : ∀ h : H, (fun m => v (m * (projM h.val)⁻¹)) ∈ V) :
    ∃ f : RealizedSections F B S,
      normalizedSlice F B f.val = compactAverageSlice F B a v := by
  have hcoeff (k : K) : compactAverageSlice F B a v k ∈ W :=
    hV (InductionStages.integral_mem dh V
      (fun h => V.smul_mem (a (ι h * k)) (hOrbit h))
      (integrable_compactAverageSlice F B a v ha hv k))
  let A : CompactSections F B W :=
    ⟨compactAverageSlice F B a v, hcoeff, fun p hp k m => by
      rw [parabolicHalfCharacter_eq_one_of_mem_standardCompact B F p hp, Units.val_one, one_mul]
      exact compactAverageSlice_covariance F B a v ⟨p, hp⟩ k m⟩
  exact ⟨(compactPictureEquiv F B W).symm A,
    congrArg Subtype.val ((compactPictureEquiv F B W).apply_symm_apply A)⟩

section PolynomialTests

local notation "G" => AdelicGL F n
local notation "A" => ArchimedeanMatrix F n
local notation "KI" => standardInfiniteCompact F n
local notation "KF" => FiniteAdelicGL.standardIntegral F n
local notation "coords" => standardCompactProductEquiv F n

local instance : IsTopologicalGroup KF :=
  inferInstanceAs (IsTopologicalGroup (FiniteAdelicGL.standardIntegral F n).toSubgroup)

omit [NumberField F] in
private theorem compactMatrix_mul (a b : KI) :
    compactMatrix F (a * b) = compactMatrix F a * compactMatrix F b := by
  simp only [compactMatrix, Subgroup.coe_mul, map_mul, Units.val_mul]

omit [NumberField F] in
private theorem continuous_compactMatrix : Continuous (compactMatrix F (n := n)) :=
  Units.continuous_val.comp ((archimedeanGLCoordinates F n).continuous.comp continuous_subtype_val)

private theorem coords_compactPair (k : KI) (l : KF) : coords (compactPair F k l) = (k, l) :=
  (coords).apply_symm_apply (k, l)

/-- A polynomial of the infinite compact matrix coordinates times a finite compact test. -/
def compactPolynomialTest (p : A → ℂ) (b : KF → ℂ) (k : K) : ℂ :=
  p (compactMatrix F ((coords) k).1) * b ((coords) k).2

private theorem continuous_compactPolynomialTest {p : A → ℂ} {b : KF → ℂ}
    (hp : Continuous p) (hb : Continuous b) : Continuous (compactPolynomialTest F p b) :=
  (hp.comp ((continuous_compactMatrix F).comp (continuous_fst.comp (coords).continuous))).mul
    (hb.comp (continuous_snd.comp (coords).continuous))

private theorem compactAverageSlice_compactPolynomial_mul {I : Type} [Fintype I]
    (p : A → ℂ) (pL pR : I → A → ℂ)
    (hL : ∀ i, Continuous (pL i)) (hp : ∀ x y, p (x * y) = ∑ i, pL i x * pR i y)
    (b : KF → ℂ) (hb : Continuous b) (v : M → ℂ) (hv : Continuous v) (k t : K) (m : M) :
    compactAverageSlice F B (compactPolynomialTest F p b) v (k * t) m =
      ∑ i, pR i (compactMatrix F ((coords) t).1) *
        compactAverageSlice F B
          (compactPolynomialTest F (pL i) (fun l => b (l * ((coords) t).2))) v k m := by
  have he (h : H) : compactPolynomialTest F p b (ι h * (k * t)) =
      ∑ i, pR i (compactMatrix F ((coords) t).1) *
        compactPolynomialTest F (pL i) (fun l => b (l * ((coords) t).2)) (ι h * k) := by
    rw [← mul_assoc, compactPolynomialTest, map_mul (coords), Prod.fst_mul, Prod.snd_mul,
      compactMatrix_mul, hp, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [compactPolynomialTest, mul_left_comm]
    exact mul_assoc _ _ _
  have hint (i : I) :=
    integrable_compactAverageSlice F B _
      v (continuous_compactPolynomialTest F (hL i)
        (hb.comp (continuous_mul_const ((coords) t).2))) hv k m
  simp only [Function.comp_def] at hint
  simp only [compactAverageSlice, he, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ fun i _ =>
    (hint i).const_mul (pR i (compactMatrix F ((coords) t).1))]
  simp only [integral_const_mul]

private theorem hasSmoothCompactSlices_compactPolynomial {p : A → ℂ} {b : KF → ℂ} {v : M → ℂ}
    (hp : p ∈ realCoordinatePolynomials A) (hb : Continuous b) (hv : Continuous v)
    (f : RealizedSections F B S)
    (hf : normalizedSlice F B f.val = compactAverageSlice F B (compactPolynomialTest F p b) v) :
    HasSmoothCompactSlices F B S f := by
  obtain ⟨I, _, pL, pR, hL, hR, hprod⟩ := exists_realCoordinatePolynomials_product_expansion hp
  intro k l m
  let c (i : I) := compactAverageSlice F B (compactPolynomialTest F (pL i) b) v
    (compactPair F 1 l) m
  let φ (x : A) := ∑ i, pR i x * c i
  have hs : ContDiff ℝ ∞ φ :=
    ContDiff.sum (s := Finset.univ) fun i _ =>
      (contDiff_of_mem_realCoordinatePolynomials (hR i)).mul contDiff_const
  refine ⟨φ, hs.contDiffAt, Filter.Eventually.of_forall fun x q hq => ?_⟩
  have hpair : compactPair F 1 l * compactPair F q 1 = compactPair F q l := by
    apply (coords).injective
    rw [map_mul, coords_compactPair, coords_compactPair, coords_compactPair]
    exact Prod.ext (one_mul _) (mul_one _)
  rw [hf, ← hpair, compactAverageSlice_compactPolynomial_mul F B p pL pR
    (fun i => (contDiff_of_mem_realCoordinatePolynomials (hL i)).continuous) hprod b hb v hv,
    coords_compactPair, ← hq]
  simp only [φ, c, mul_one]

variable (J : OpenSubgroup (FiniteAdelicGL F n))
  (hJ : J.toSubgroup ≤ (FiniteAdelicGL.standardIntegral F n).toSubgroup)

private theorem level_compactPolynomialTest {p : A → ℂ} {b : KF → ℂ} {v : M → ℂ}
    (hbJ : ∀ l (j : J), b (l * Subgroup.inclusion hJ j) = b l)
    (f : RealizedSections F B S)
    (hf : normalizedSlice F B f.val = compactAverageSlice F B (compactPolynomialTest F p b) v) :
    ∀ (j : J) g, f.val (g * AdelicGL.ofFinite F n j.val) = f.val g := by
  intro j g
  obtain ⟨q, k, rfl⟩ := exists_parabolic_mul_standardCompact F B g
  let t : K := compactPair F (1 : KI) (Subgroup.inclusion hJ j)
  change f.val (q.val * k.val * t.val) = f.val (q.val * k.val)
  rw [mul_assoc, ← Subgroup.coe_mul, scalarSection_apply_mul, scalarSection_apply_mul, hf]
  congr 1
  unfold compactAverageSlice
  apply integral_congr_ae
  filter_upwards with h
  rw [← mul_assoc (ι h), compactPolynomialTest, compactPolynomialTest, map_mul (coords),
    coords_compactPair, Prod.fst_mul, Prod.snd_mul, mul_one, hbJ]

private theorem finiteDimensional_compactPolynomialTest_translates
    {p : A → ℂ} {b : KF → ℂ} {v : M → ℂ} (hp : p ∈ realCoordinatePolynomials A)
    (hb : Continuous b) (hv : Continuous v)
    (hbJ : ∀ l (j : J), b (l * Subgroup.inclusion hJ j) = b l)
    (f : RealizedSections F B S)
    (hf : normalizedSlice F B f.val = compactAverageSlice F B (compactPolynomialTest F p b) v) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun t : K => fun g => f.val (g * t.val))) := by
  classical
  obtain ⟨I, _, pL, pR, hL, _, hprod⟩ := exists_realCoordinatePolynomials_product_expansion hp
  let D := J.toSubgroup.subgroupOf (FiniteAdelicGL.standardIntegral F n).toSubgroup
  let Q := KF ⧸ D
  let : CompactSpace KF :=
    isCompact_iff_compactSpace.mp (FiniteAdelicGL.standardIntegralCompact F n)
  let : Finite Q := Subgroup.quotient_finite_of_isOpen D
    (Subgroup.subgroupOf_isOpen (FiniteAdelicGL.standardIntegral F n).toSubgroup J.toSubgroup J.isOpen)
  let factor (g : G) := exists_parabolic_mul_standardCompact F B g
  let q (g : G) : Full F B := (factor g).choose
  let k (g : G) : K := (factor g).choose_spec.choose
  have hfactor (g : G) : g = (q g).val * (k g).val := (factor g).choose_spec.choose_spec
  let seed (iQ : I × Q) (g : G) : ℂ :=
    (parabolicHalfCharacter F B (q g) : ℂ) *
      compactAverageSlice F B
        (compactPolynomialTest F (pL iQ.1) (fun l => b (l * iQ.2.out))) v (k g) (projM (q g))
  let E := Submodule.span ℂ (Set.range seed)
  let : FiniteDimensional ℂ E := FiniteDimensional.span_of_finite ℂ (Set.finite_range seed)
  apply Submodule.finiteDimensional_of_le (S₂ := E)
  apply Submodule.span_le.mpr
  rintro _ ⟨t, rfl⟩
  let sl : KF := ((coords) t).2
  let c : Q := QuotientGroup.mk sl
  obtain ⟨d, hd⟩ := QuotientGroup.mk_out_eq_mul D sl
  have hbc (l : KF) : b (l * c.out) = b (l * sl) := by
    let j : J := ⟨d.val.val, d.property⟩
    have hd' : d.val = Subgroup.inclusion hJ j := Subtype.ext rfl
    change b (l * (QuotientGroup.mk sl : Q).out) = _
    rw [hd, ← mul_assoc, hd', hbJ]
  have hsum : (fun g => f.val (g * t.val)) =
      ∑ i, pR i (compactMatrix F ((coords) t).1) • seed (i, c) := by
    funext g
    have hg : g * t.val = (q g).val * (k g * t).val := by
      rw [Subgroup.coe_mul, ← mul_assoc, ← hfactor]
    rw [hg, scalarSection_apply_mul, hf, compactAverageSlice_compactPolynomial_mul F B p pL pR
      (fun i => (contDiff_of_mem_realCoordinatePolynomials (hL i)).continuous) hprod b hb v hv,
      Finset.mul_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hshift : (fun l => b (l * ((coords) t).2)) = fun l => b (l * c.out) :=
      funext fun l => (hbc l).symm
    rw [hshift]
    exact mul_left_comm _ _ _
  change (fun g => f.val (g * t.val)) ∈ E
  rw [hsum]
  exact E.sum_mem fun i _ => E.smul_mem _ (Submodule.subset_span ⟨(i, c), rfl⟩)

/-- A compact polynomial test averaged against a realized Levi coefficient defines a
smooth, compact-finite section at the given finite level. -/
def CompactPolynomialAverageSectionStatement : Prop :=
  ∀ {p : A → ℂ} {b : KF → ℂ} {v : M → ℂ}, p ∈ realCoordinatePolynomials A →
    Continuous b → Continuous v →
    (∀ l (j : J), b (l * Subgroup.inclusion hJ j) = b l) →
    ∀ (V : Submodule ℂ (M → ℂ)) [FiniteDimensional ℂ V], V ≤ W →
    (∀ h : H, (fun m => v (m * (projM h.val)⁻¹)) ∈ V) →
    ∃ f : RealizedSections F B S,
      normalizedSlice F B f.val = compactAverageSlice F B (compactPolynomialTest F p b) v ∧
      (∀ d : FiniteAdelicGL F n,
        (fun a => f.val (AdelicGL.pair F n a d)) ∈ ArchimedeanGL.smoothFunctions F n) ∧
      (∀ (j : J) g, f.val (g * AdelicGL.ofFinite F n j.val) = f.val g) ∧
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun t : K => fun g => f.val (g * t.val)))

theorem exists_smoothRealizedSection_compactPolynomialAverage :
    CompactPolynomialAverageSectionStatement F B S J hJ := by
  intro p b v hp hb hv hbJ V _ hV hOrbit
  obtain ⟨f, hf⟩ := exists_realizedSection_compactAverage F B S (compactPolynomialTest F p b) v
    (continuous_compactPolynomialTest F (contDiff_of_mem_realCoordinatePolynomials hp).continuous hb)
    hv V hV hOrbit
  have hlevel := level_compactPolynomialTest F B S J hJ hbJ f hf
  let E := Submodule.span ℂ (Set.range fun t : K => fun g => f.val (g * t.val))
  let : FiniteDimensional ℂ E :=
    finiteDimensional_compactPolynomialTest_translates F B S J hJ hp hb hv hbJ f hf
  let f₀ : FiniteSmoothRealizedSections F B S :=
    ⟨f, ⟨J, fun j => Subtype.ext (funext (hlevel j))⟩⟩
  let incl : FiniteSmoothRealizedSections F B S →ₗ[ℂ] (G → ℂ) :=
    (RealizedSections F B S).subtype.comp (FiniteSmoothRealizedSections F B S).subtype
  have hincl : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  let D := FiniteVectors.orbitSpan (finiteSmoothCompactAction F B S) f₀
  have hle : D.map incl ≤ E := by
    rw [show D = Submodule.span ℂ (Set.range fun t => finiteSmoothCompactAction F B S t f₀)
      from rfl, Submodule.map_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨infiniteCompactInclusion F t, rfl⟩
  let : FiniteDimensional ℂ (D.map incl) := Submodule.finiteDimensional_of_le hle
  let f₁ : CompactFiniteRealizedSections F B S :=
    ⟨f₀, Module.Finite.equiv (Submodule.equivMapOfInjective incl hincl D).symm⟩
  exact ⟨f, hf, infiniteSlice_mem_smoothFunctions F B S f₁
    (hasSmoothCompactSlices_compactPolynomial F B S hp hb hv f hf), hlevel, inferInstance⟩

end PolynomialTests

end Langlands.Global.AdelicBlockScalarSections
