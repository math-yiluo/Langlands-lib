import Langlands.Representation.RealReductive.UnitaryRegularLimit
import Langlands.Shimura.PEL.HarrisKottwitzCompactVolumeIndependence
import Langlands.Shimura.PEL.HarrisShelstadUnitaryOrbits

/-!
# Compact-form volumes on the product of unitary groups

The definite unitary points `∏_τ U(n)` of the Harris compact inner form are the points of
`productUnitaryGroup I n (definiteSignature I n)`. Under this identification, the centralizer of
a definite point is a centralizer in the product of unitary groups, and its skew commutant is
the centralizer Lie algebra. At a torus point with distinct entries in every factor, the
centralizer is the diagonal torus and its Lie algebra is `torusLie`.

Consequently the volume of a Harris compact-form measure at a point whose normalization has the
spectrum of the torus point with angles `θ` is the volume of the centralizer measure of
`CompactFormMeasures I n θ c`. When `θ` is regular, it is also the volume of the torus measure of
any `CompactFormMeasures I n θ₀ c`. Compact-form measures exist at every positive trace-density
scale.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Filter Set
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical NNReal ContDiff Topology TensorProduct Matrix Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.RealReductive

open Langlands.Shimura

section RegularTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

omit [Fintype ι] [DecidableEq ι] in
/-- Membership in the centralizer of a point is commutation with the point. -/
private theorem mem_pointCentralizer_iff_mul_eq (δ x : productUnitaryGroup ι n p) :
    x ∈ pointCentralizer ι n p δ ↔ x * δ = δ * x := by
  change x⁻¹ * δ * x = δ ↔ _
  rw [mul_assoc, inv_mul_eq_iff_eq_mul, eq_comm]

/-- Two angles at distance less than `2π` with the same circle point are equal. -/
theorem eq_of_circlePoint_eq {x y : ℝ} (h : circlePoint x = circlePoint y)
    (hxy : |x - y| < 2 * Real.pi) : x = y := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have him := congrArg Complex.im hm
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re,
    mul_one, mul_zero, add_zero, Complex.add_im, Complex.intCast_re, Complex.intCast_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.mul_re] at him
  have hm0 : m = 0 := by
    by_contra hne
    have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have h2 : |x - y| = |(m : ℝ)| * (2 * Real.pi) := by
      rw [show x - y = (m : ℝ) * (2 * Real.pi) by linarith, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    nlinarith [Real.pi_pos]
  rw [hm0] at him
  simpa using him

omit [DecidableEq ι] in
/-- Distinct circle points: the angles `k / n` are a regular point of the torus. -/
theorem exists_vandermonde_ne_zero : ∃ θ : TorusAngles ι n, vandermonde ι n θ ≠ 0 := by
  refine ⟨fun r => (r.2 : ℝ) / n, ?_⟩
  unfold vandermonde
  refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun k _ =>
    Finset.prod_ne_zero_iff.mpr fun l _ => ?_
  split_ifs with hkl
  · rw [sub_ne_zero]
    intro h
    have hn : (0 : ℝ) < n := by exact_mod_cast Fin.pos k
    have hk : (k : ℝ) / n < 1 := by
      rw [div_lt_one hn]
      exact_mod_cast k.isLt
    have hl : (l : ℝ) / n < 1 := by
      rw [div_lt_one hn]
      exact_mod_cast l.isLt
    have hk0 : 0 ≤ (k : ℝ) / n := by positivity
    have hl0 : 0 ≤ (l : ℝ) / n := by positivity
    have heq := eq_of_circlePoint_eq h (by
      rw [abs_lt]
      constructor <;> linarith [Real.pi_gt_three])
    have hkl' : ((k : ℕ) : ℝ) = (l : ℕ) := (div_left_inj' hn.ne').mp heq
    exact hkl.ne (Fin.ext (by exact_mod_cast hkl'))
  · exact one_ne_zero

/-- The circle point of the argument of a complex number of absolute value one is the
number. -/
theorem circlePoint_arg {z : ℂ} (hz : Complex.normSq z = 1) : circlePoint z.arg = z := by
  have hs : ‖z‖ ^ 2 = 1 := by
    rw [Complex.sq_norm]
    exact hz
  have hn : ‖z‖ = 1 := by nlinarith [norm_nonneg z]
  simpa only [circlePoint, hn, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

/-- At a regular angle, the centralizer Lie algebra of the torus point is `torusLie`. -/
theorem centralizerLie_torusPoint_eq {θ : TorusAngles ι n} (hθ : vandermonde ι n θ ≠ 0) :
    centralizerLie ι n p (unitaryMatrices ι n p (torusPoint ι n p θ)) = torusLie ι n := by
  change centralizerLie ι n p (angleMatrices ι n θ) = torusLie ι n
  rw [torusLie_eq_range_torusAngleMap]
  exact Submodule.ext (mem_centralizerLie_angleMatrices_iff ι n p hθ)

end RegularTorus

end Langlands.RealReductive

namespace Langlands.Shimura.KottwitzReal

open Langlands.RealReductive

universe u v w

section Definite

variable {E : Type u} [Field E] [NumberField E] [NumberField.IsTotallyReal E] {n : ℕ}

local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → M₀)
local notation "s" => AlgebraInvolution.pi fun _ : I => signatureAdjoint n n
local notation "Ḡ" => productUnitaryGroup I n (definiteSignature I n)

omit [NumberField E] [IsTotallyReal E] in
/-- The definite unitary points are points of the product of definite unitary groups. -/
theorem definitePointUnit_mem (g : CompactUnitaryPoints E n) : definitePointUnit g ∈ Ḡ := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext τ
  exact (AlgebraInvolution.mem_unitary_iff _ _).mp (g τ).property

/-- The definite unitary points of the compact inner form are the points of `∏_τ U(n)`. -/
def definiteUnitaryEquiv : CompactUnitaryPoints E n ≃ₜ* Ḡ where
  toFun g := ⟨definitePointUnit g, definitePointUnit_mem g⟩
  invFun x τ := ⟨ContinuousMulEquiv.piUnits (x : (I → M₀)ˣ) τ,
    (AlgebraInvolution.mem_unitary_iff _ _).mpr
      (congrFun ((AlgebraInvolution.mem_unitary_iff _ _).mp x.property) τ)⟩
  left_inv g := by
    funext τ
    rfl
  right_inv x := by
    apply Subtype.ext
    apply Units.ext
    rfl
  map_mul' g h := Subtype.ext (map_mul definitePointUnit g h)
  continuous_toFun := (ContinuousMulEquiv.piUnits.symm.continuous.comp
    (continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i))).subtype_mk _
  continuous_invFun := continuous_pi fun τ => ((continuous_apply τ).comp
    (ContinuousMulEquiv.piUnits.continuous.comp continuous_subtype_val)).subtype_mk _

/-- The centralizer of a definite unitary point, carried to a subgroup of `∏_τ U(n)` consisting
of the points commuting with the image of the point. -/
def definiteCentralizerEquiv (δ : CompactUnitaryPoints E n) (H : Subgroup Ḡ)
    (hH : ∀ x, x ∈ H ↔ x * definiteUnitaryEquiv δ = definiteUnitaryEquiv δ * x) :
    compactCentralizer δ ≃ₜ* H where
  toFun x := ⟨definiteUnitaryEquiv x.val, (hH _).mpr (by
    rw [← map_mul definiteUnitaryEquiv, ← map_mul definiteUnitaryEquiv,
      Subgroup.mem_centralizer_iff.mp x.property δ (Set.mem_singleton δ)])⟩
  invFun y := ⟨definiteUnitaryEquiv.symm y.val, Subgroup.mem_centralizer_iff.mpr fun h hh => by
    rw [Set.mem_singleton_iff.mp hh]
    apply definiteUnitaryEquiv.injective
    rw [map_mul, map_mul, ContinuousMulEquiv.apply_symm_apply]
    exact ((hH _).mp y.property).symm⟩
  left_inv x := Subtype.ext (definiteUnitaryEquiv.symm_apply_apply x.val)
  right_inv y := Subtype.ext (definiteUnitaryEquiv.apply_symm_apply y.val)
  map_mul' x y := Subtype.ext (map_mul definiteUnitaryEquiv x.val y.val)
  continuous_toFun := (definiteUnitaryEquiv.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (definiteUnitaryEquiv.symm.continuous.comp continuous_subtype_val).subtype_mk _

omit [NumberField E] [IsTotallyReal E] in
/-- The skew commutant of a definite unitary point is the centralizer Lie algebra of its
image in `∏_τ U(n)`. -/
theorem skewCommutant_definitePointUnit (δ : CompactUnitaryPoints E n) :
    skewCommutant s (definitePointUnit δ : M) =
      centralizerLie I n (definiteSignature I n)
        (unitaryMatrices I n (definiteSignature I n) (definiteUnitaryEquiv δ)) := by
  ext X
  change (s X = -X ∧ Commute X (definitePointUnit δ : M)) ↔
    X + s X = 0 ∧ X ∈ Subalgebra.centralizer ℝ {(definitePointUnit δ : M)}
  rw [Subalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq]
  refine and_congr ?_ ⟨fun h => h.eq.symm, fun h => h.symm⟩
  rw [add_eq_zero_iff_eq_neg']

end Definite

section Harris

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
local notation "I" => (E →+* ℝ)
local notation "M₀" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → M₀)
local notation "s" => AlgebraInvolution.pi fun _ : I => signatureAdjoint n n
local notation "Ḡ" => productUnitaryGroup I n (definiteSignature I n)

/-- A Haar measure of trace density `c` on a subgroup of `∏_τ U(n)` that is the centralizer of
the image of a definite point with the spectrum of the normalization of `γ` has the volume of
any Harris compact-form measure at `γ` of the same density. -/
theorem compactFormMeasure_volume_eq_of_subgroup {γ : G} {c : ℝ} (hc : 0 < c)
    (P : CompactFormMeasure D C γ c) (δ : CompactUnitaryPoints E n)
    (hδ : ∀ τ, (((δ τ : signatureUnitary n n) : M₀ˣ) : M₀).charpoly =
      (pointMatrices D C (normalized σ γ).val τ).charpoly)
    (H : Subgroup Ḡ) [MeasurableSpace H] [BorelSpace H]
    (hH : ∀ x, x ∈ H ↔ x * definiteUnitaryEquiv δ = definiteUnitaryEquiv δ * x)
    (ν : Measure H) [IsHaarMeasure ν]
    (hν : KottwitzReal.HasTraceDensity ν
      (fun h => unitaryMatrices I n (definiteSignature I n) h.1)
      (skewCommutant s (definitePointUnit δ : M)) c) :
    (P.measure Set.univ).toReal = (ν Set.univ).toReal := by
  let : BorelSpace (compactCentralizer δ) := ⟨rfl⟩
  let e := definiteCentralizerEquiv δ H hH
  have hden : KottwitzReal.HasTraceDensity (ν.map e.symm)
      (fun x => (definitePointUnit x.val : M)) (skewCommutant s (definitePointUnit δ : M)) c :=
    hν.map_measurableEquiv e.symm.toHomeomorph.toMeasurableEquiv (fun _ => rfl)
  let Q : CompactFormMeasure D C γ c :=
    { point := δ
      spectrum := hδ
      measure := ν.map e.symm
      haar := inferInstance
      normalizedDensity := hden
      volume_pos := compactCentralizer_volume_pos δ _ }
  rw [CompactFormMeasure.volume_eq D C hc rfl P Q]
  change ((ν.map e.symm) Set.univ).toReal = _
  have hm : Measurable (e.symm : H → compactCentralizer δ) := e.symm.continuous.measurable
  rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ]

/-- The volume of a Harris compact-form measure at a point whose normalization has the
spectrum of the torus point with angles `θ` is the volume of the centralizer measure of any
compact-form measures at `θ` of the same density. -/
theorem compactFormMeasure_volume_eq_centralizer {γ : G} {θ : TorusAngles I n} {c : ℝ}
    (hc : 0 < c)
    (hγ : ∀ τ, (pointMatrices D C (normalized σ γ).val τ).charpoly =
      (Matrix.diagonal fun k => circlePoint (θ (τ, k))).charpoly)
    (P : CompactFormMeasure D C γ c) (N : CompactFormMeasures I n θ c) :
    (P.measure Set.univ).toReal = (N.centralizer Set.univ).toReal := by
  let δ : CompactUnitaryPoints E n :=
    definiteUnitaryEquiv.symm (torusPoint I n (definiteSignature I n) θ)
  have hΨ : definiteUnitaryEquiv δ = torusPoint I n (definiteSignature I n) θ :=
    definiteUnitaryEquiv.apply_symm_apply _
  have := N.haar
  refine compactFormMeasure_volume_eq_of_subgroup D C hc P δ (fun τ => (hγ τ).symm) _ ?_
    N.centralizer ?_
  · intro x
    rw [hΨ, mem_pointCentralizer_iff_mul_eq]
  · rw [skewCommutant_definitePointUnit, hΨ]
    exact N.density

/-- At a regular angle `θ`, the volume of a Harris compact-form measure at a point whose
normalization has the spectrum of the torus point with angles `θ` is the volume of the torus
measure of any compact-form measures of the same density. -/
theorem compactFormMeasure_volume_eq_torus {γ : G} {θ θ₀ : TorusAngles I n} {c : ℝ}
    (hc : 0 < c) (hθ : vandermonde I n θ ≠ 0)
    (hγ : ∀ τ, (pointMatrices D C (normalized σ γ).val τ).charpoly =
      (Matrix.diagonal fun k => circlePoint (θ (τ, k))).charpoly)
    (P : CompactFormMeasure D C γ c) (N : CompactFormMeasures I n θ₀ c) :
    (P.measure Set.univ).toReal = (N.torus Set.univ).toReal := by
  let δ : CompactUnitaryPoints E n :=
    definiteUnitaryEquiv.symm (torusPoint I n (definiteSignature I n) θ)
  have hΨ : definiteUnitaryEquiv δ = torusPoint I n (definiteSignature I n) θ :=
    definiteUnitaryEquiv.apply_symm_apply _
  have := N.torusHaar
  refine compactFormMeasure_volume_eq_of_subgroup D C hc P δ (fun τ => (hγ τ).symm) _ ?_
    N.torus ?_
  · intro x
    rw [← pointCentralizer_torusPoint_eq_diagonalTorus hθ, hΨ, mem_pointCentralizer_iff_mul_eq]
  · rw [skewCommutant_definitePointUnit, hΨ, centralizerLie_torusPoint_eq hθ]
    exact N.torusDensity

end Harris

section Existence

variable {E : Type u} [Field E] [NumberField E] [NumberField.IsTotallyReal E] {n : ℕ}

local notation "I" => (E →+* ℝ)

/-- Compact-form measures exist at every torus point and every positive trace-density
scale. -/
theorem nonempty_compactFormMeasures (θ₀ : TorusAngles I n) {c : ℝ} (hc : 0 < c) :
    Nonempty (CompactFormMeasures I n θ₀ c) := by
  let c' : ℝ≥0 := ⟨c, hc.le⟩
  have hc' : c' ≠ 0 := fun h => hc.ne' (congrArg NNReal.toReal h)
  let δ₀ : CompactUnitaryPoints E n :=
    definiteUnitaryEquiv.symm (torusPoint I n (definiteSignature I n) θ₀)
  have hΨ₀ : definiteUnitaryEquiv δ₀ = torusPoint I n (definiteSignature I n) θ₀ :=
    definiteUnitaryEquiv.apply_symm_apply _
  obtain ⟨θr, hθr⟩ := exists_vandermonde_ne_zero (ι := I) (n := n)
  let δr : CompactUnitaryPoints E n :=
    definiteUnitaryEquiv.symm (torusPoint I n (definiteSignature I n) θr)
  have hΨr : definiteUnitaryEquiv δr = torusPoint I n (definiteSignature I n) θr :=
    definiteUnitaryEquiv.apply_symm_apply _
  obtain ⟨η₀, hη₀, hd₀⟩ := exists_normalized_compactCentralizerHaar δ₀
  obtain ⟨ηr, hηr, hdr⟩ := exists_normalized_compactCentralizerHaar δr
  let : BorelSpace (compactCentralizer δ₀) := ⟨rfl⟩
  let : BorelSpace (compactCentralizer δr) := ⟨rfl⟩
  have := hη₀
  have := hηr
  let e₀ := definiteCentralizerEquiv δ₀
    (pointCentralizer I n (definiteSignature I n) (torusPoint I n (definiteSignature I n) θ₀))
    (fun x => by rw [hΨ₀, mem_pointCentralizer_iff_mul_eq])
  let er := definiteCentralizerEquiv δr (diagonalTorus I n (definiteSignature I n))
    (fun x => by
      rw [← pointCentralizer_torusPoint_eq_diagonalTorus hθr, hΨr, mem_pointCentralizer_iff_mul_eq])
  have hden₀ : KottwitzReal.HasTraceDensity (c' • η₀.map e₀)
      (fun h => unitaryMatrices I n (definiteSignature I n) h.1)
      (centralizerLie I n (definiteSignature I n) (unitaryMatrices I n (definiteSignature I n)
        (torusPoint I n (definiteSignature I n) θ₀))) c := by
    have h := (hd₀.map_measurableEquiv e₀.toHomeomorph.toMeasurableEquiv
      (mat' := fun h => unitaryMatrices I n (definiteSignature I n) h.1)
      (fun _ => rfl)).nnreal_smul c'
    rw [mul_one, skewCommutant_definitePointUnit, hΨ₀] at h
    exact h
  have hdenr : KottwitzReal.HasTraceDensity (c' • ηr.map er)
      (fun h => unitaryMatrices I n (definiteSignature I n) h.1) (torusLie I n) c := by
    have h := (hdr.map_measurableEquiv er.toHomeomorph.toMeasurableEquiv
      (mat' := fun h => unitaryMatrices I n (definiteSignature I n) h.1)
      (fun _ => rfl)).nnreal_smul c'
    rw [mul_one, skewCommutant_definitePointUnit, hΨr, centralizerLie_torusPoint_eq hθr] at h
    exact h
  exact ⟨{
    torus := c' • ηr.map er
    torusHaar := IsHaarMeasure.nnreal_smul _ hc'
    torusDensity := hdenr
    centralizer := c' • η₀.map e₀
    haar := IsHaarMeasure.nnreal_smul _ hc'
    density := hden₀ }⟩

/-- The torus measure of a compact-form package has positive finite mass. -/
theorem compactFormMeasures_torus_volume_pos {θ₀ : TorusAngles I n} {c : ℝ}
    (N : CompactFormMeasures I n θ₀ c) : 0 < (N.torus Set.univ).toReal := by
  obtain ⟨θ, hθ⟩ := exists_vandermonde_ne_zero (ι := I) (n := n)
  let δ : CompactUnitaryPoints E n :=
    definiteUnitaryEquiv.symm (torusPoint I n (definiteSignature I n) θ)
  let e := definiteCentralizerEquiv δ (diagonalTorus I n (definiteSignature I n))
    (fun x => by
      rw [← pointCentralizer_torusPoint_eq_diagonalTorus hθ, mem_pointCentralizer_iff_mul_eq]
      simp [δ])
  have := compactSpace_compactCentralizer δ
  have := e.toHomeomorph.compactSpace
  have := N.torusHaar
  exact ENNReal.toReal_pos (measure_univ_pos.mpr (NeZero.ne N.torus)).ne'
    isCompact_univ.measure_lt_top.ne

end Existence

end Langlands.Shimura.KottwitzReal
