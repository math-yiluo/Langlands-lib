import Langlands.Shimura.PEL.HarrisShelstadUnitaryOrbits
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.PEL.HarrisKottwitzConjugationGeometry
import Langlands.Shimura.PEL.HarrisEllipticDiagonalization
import Langlands.Shimura.PEL.HarrisRegularPseudoCoefficientModelReduction
import Langlands.Shimura.PEL.HarrisKottwitzStableClassEnumeration
import Langlands.Shimura.PEL.HarrisKottwitzClosedOrbits
import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.PEL.HarrisKottwitzTraceDensityTransport

/-!
# Stable orbital integrals of the Harris group and of the product of unitary groups

At a regular semisimple Harris point `γ` of positive multiplier, the Harris stable orbital
integral of a function `f` equals the stable orbital integral on `∏_τ U(p_τ, n - p_τ)`, at the
image of the normalization of `γ`, of the restriction of `f` to the multiplier level of `γ`.
-/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Filter Set
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical ContDiff Topology TensorProduct Matrix.Norms.Operator

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open Langlands.RealReductive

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
local notation "I" => (E →+* ℝ)
local notation "U" => normOneUnitary σ
local notation "M" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)
local notation "s" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "p" => harrisSignature n C.distinguished

/-- The Harris chart with the product unitary group as its codomain. -/
private def normOneUnitaryChart : U ≃ₜ* productUnitaryGroup I n p :=
  D.harrisNormOneGroupChart C

local notation "unitaryChart" => normOneUnitaryChart D C

section Normalization

omit [IsScalarTower E F A] in
/-- A point of positive multiplier normalizes into the multiplier-one subgroup. -/
theorem normalized_mem_normOneUnitary {γ : G} (h : 0 < ((multiplier σ γ : ℝˣ) : ℝ)) :
    normalized σ γ ∈ U := by
  rw [mem_normOneUnitary_iff]
  change ((multiplier σ ((scalarPoint σ (scale σ γ))⁻¹ * γ) : ℝˣ) : ℝ) = 1
  rw [map_mul, map_inv, multiplier_scalarPoint]
  push_cast
  change ((Real.sqrt |(multiplier σ γ : ℝ)| ^ 2)⁻¹ * (multiplier σ γ : ℝ)) = 1
  rw [Real.sq_sqrt (abs_nonneg _), abs_of_pos h, inv_mul_cancel₀ h.ne']

omit [IsScalarTower E F A] in
theorem scale_eq_of_multiplier_eq {g h : G} (hgh : multiplier σ g = multiplier σ h) :
    scale σ g = scale σ h := by
  simp only [scale, hgh]

/-- Normalization preserves real conjugacy. -/
theorem isConj_normalized_of_isConj {a b : G} (h : IsConj a b) :
    IsConj (normalized σ a) (normalized σ b) := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  have hc : c = scalarPoint σ (scale σ c) * (normalized σ c).val :=
    (scalarPoint_mul_normalized σ c).symm
  have hz' : Commute (scalarPoint σ (scale σ c))
      ((normalized σ c).val * a * (normalized σ c).val⁻¹) :=
    (Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ c)).property _).symm
  have hb : c * a * c⁻¹ = ((normalized σ c)⁻¹).val⁻¹ * a * ((normalized σ c)⁻¹).val := by
    calc c * a * c⁻¹ = scalarPoint σ (scale σ c) *
          ((normalized σ c).val * a * (normalized σ c).val⁻¹) *
          (scalarPoint σ (scale σ c))⁻¹ := by
          conv_lhs => rw [hc]
          group
      _ = ((normalized σ c).val * a * (normalized σ c).val⁻¹) := by
          rw [hz'.eq, mul_inv_cancel_right]
      _ = ((normalized σ c)⁻¹).val⁻¹ * a * ((normalized σ c)⁻¹).val := by simp
  refine isConj_iff.mpr ⟨normalized σ c, ?_⟩
  rw [hb, normalized_conj D, inv_inv]

omit [IsScalarTower E F A] in
/-- Points of equal scale whose normalizations are conjugate are conjugate. -/
theorem isConj_of_isConj_normalized {a b : G} (hs : scale σ a = scale σ b)
    (h : IsConj (normalized σ a) (normalized σ b)) : IsConj a b := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨g.val, ?_⟩
  have hb := congrArg Subtype.val hg
  push_cast at hb
  have hz : g.val * scalarPoint σ (scale σ a) = scalarPoint σ (scale σ a) * g.val :=
    Subgroup.mem_center_iff.mp (scalarCentral σ (scale σ a)).property _
  conv_lhs => rw [← scalarPoint_mul_normalized σ a]
  conv_rhs => rw [← scalarPoint_mul_normalized σ b]
  rw [← hb, ← hs]
  calc g.val * (scalarPoint σ (scale σ a) * (normalized σ a).val) * g.val⁻¹ =
        (g.val * scalarPoint σ (scale σ a)) * (normalized σ a).val * g.val⁻¹ := by group
    _ = (scalarPoint σ (scale σ a) * g.val) * (normalized σ a).val * g.val⁻¹ := by rw [hz]
    _ = scalarPoint σ (scale σ a) * (g.val * (normalized σ a).val * g.val⁻¹) := by group

/-- Conjugacy of matrix units is unchanged when both matrices are multiplied by the same
nonzero real scalar. -/
theorem isConj_pointMatrixUnitAt_smul {γ δ γ' δ' : G} {t : ℝ}
    (hγ : ∀ τ, pointMatrices D C γ' τ = t • pointMatrices D C γ τ)
    (hδ : ∀ τ, pointMatrices D C δ' τ = t • pointMatrices D C δ τ) (τ : I)
    (h : IsConj (pointMatrixUnitAt D C γ τ) (pointMatrixUnitAt D C δ τ)) :
    IsConj (pointMatrixUnitAt D C γ' τ) (pointMatrixUnitAt D C δ' τ) := by
  obtain ⟨k, hk⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨k, Units.ext ?_⟩
  have hv := congrArg Units.val hk
  simp only [Units.val_mul, pointMatrixUnitAt_val] at hv ⊢
  rw [hγ, hδ, ← hv, mul_smul_comm, smul_mul_assoc]

include C in
/-- Stable conjugacy of points of the norm-one slice is unchanged by a common positive scalar. -/
theorem isStablyConjugate_scalarPoint_mul_iff (r : positiveRealScalars) (a b : G₁) :
    IsStablyConjugate D (scalarPoint σ r.1 * a.val) (scalarPoint σ r.1 * b.val) ↔
      IsStablyConjugate D a.val b.val := by
  have hr : ((r.1 : ℝˣ) : ℝ) ≠ 0 := r.1.ne_zero
  have hpm : ∀ x : G₁, ∀ τ, pointMatrices D C (scalarPoint σ r.1 * x.val) τ =
      ((r.1 : ℝˣ) : ℝ) • pointMatrices D C x.val τ := by
    intro x τ
    have h := pointMatrices_normalized D C (scalarPoint σ r.1 * x.val) τ
    rw [normalized_scalarPoint_mul_normOne, scale_mul, scale_scalarPoint, scale_normOne,
      mul_one] at h
    rw [h, smul_inv_smul₀ hr]
  have hpm' : ∀ x : G₁, ∀ τ, pointMatrices D C x.val τ =
      ((r.1 : ℝˣ) : ℝ)⁻¹ • pointMatrices D C (scalarPoint σ r.1 * x.val) τ := by
    intro x τ
    rw [hpm, inv_smul_smul₀ hr]
  have hmul : ∀ x : G₁, multiplier σ (scalarPoint σ r.1 * x.val) =
      r.1 ^ 2 * multiplier σ x.val := by
    intro x
    rw [map_mul, multiplier_scalarPoint]
  constructor
  · intro h
    refine isStablyConjugate_of_placewise_isConj D C ?_ fun τ =>
      isConj_pointMatrixUnitAt_smul D C (hpm' a) (hpm' b) τ
        (isConj_pointMatrixUnitAt_of_isStablyConjugate D C h τ)
    have h' := multiplier_eq_of_isStablyConjugate D h
    rw [hmul, hmul] at h'
    exact mul_left_cancel h'
  · intro h
    refine isStablyConjugate_of_placewise_isConj D C ?_ fun τ =>
      isConj_pointMatrixUnitAt_smul D C (hpm a) (hpm b) τ
        (isConj_pointMatrixUnitAt_of_isStablyConjugate D C h τ)
    rw [hmul, hmul, multiplier_eq_of_isStablyConjugate D h]

include C in
/-- Normalization preserves stable conjugacy. -/
theorem isStablyConjugate_normalized {a b : G} (h : IsStablyConjugate D a b) :
    IsStablyConjugate D (normalized σ a).val (normalized σ b).val := by
  have hs := scale_eq_of_multiplier_eq D (multiplier_eq_of_isStablyConjugate D h)
  let r : positiveRealScalars := ⟨scale σ a, scale_mem_positiveRealScalars σ a⟩
  apply (isStablyConjugate_scalarPoint_mul_iff D C r _ _).mp
  have ha : scalarPoint σ r.1 * (normalized σ a).val = a := scalarPoint_mul_normalized σ a
  have hb : scalarPoint σ r.1 * (normalized σ b).val = b := by
    rw [show r.1 = scale σ b from hs]
    exact scalarPoint_mul_normalized σ b
  rw [ha, hb]
  exact h

/-- A nonzero real multiple of a semisimple point is semisimple. -/
theorem isSemisimple_of_pointMatrices_smul {γ δ : G} (t : ℝ)
    (h : ∀ τ, pointMatrices D C δ τ = t • pointMatrices D C γ τ) (hγ : IsSemisimple D C γ) :
    IsSemisimple D C δ := by
  intro τ
  rw [h τ, ← Complex.coe_smul, map_smul]
  exact Module.End.IsSemisimple_smul _ (hγ τ)

theorem isSemisimple_normalized {γ : G} (hγ : IsSemisimple D C γ) :
    IsSemisimple D C (normalized σ γ).val :=
  isSemisimple_of_pointMatrices_smul D C _ (pointMatrices_normalized D C γ) hγ

end Normalization

section Pullback

variable [Module.Finite ℚ A]

private local instance : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
local instance : T2Space G₁ := t2Space_normOne σ
private local instance : SecondCountableTopology G₁ := secondCountableTopology_normOne σ

private local instance (g : G₁) : MeasurableSpace (twistedCentralizer (MonoidHom.id G₁) g) := borel _
private local instance (g : G₁) : BorelSpace (twistedCentralizer (MonoidHom.id G₁) g) := ⟨rfl⟩
private local instance (g : G₁) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G₁) g)) := borel _
private local instance (g : G₁) :
    BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G₁) g)) := ⟨rfl⟩
private local instance (u : U) : MeasurableSpace (twistedCentralizer (MonoidHom.id U) u) := borel _
private local instance (u : U) : BorelSpace (twistedCentralizer (MonoidHom.id U) u) := ⟨rfl⟩
private local instance (u : U) :
    MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) u)) := borel _
private local instance (u : U) :
    BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id U) u)) := ⟨rfl⟩

omit [Module.Finite ℚ A] in
/-- Transporting the ambient measure back by the chart recovers the restriction to `U`. -/
theorem map_symm_unitaryAmbientMeasure (μ : Measure G₁) :
    (unitaryAmbientMeasure D C μ).map (unitaryChart).symm = unitaryRestriction D μ := by
  change ((unitaryRestriction D μ).map unitaryChart).map (unitaryChart).symm = _
  rw [Measure.map_map (map_continuous (unitaryChart).symm).measurable
    (map_continuous unitaryChart).measurable]
  have hid : ((unitaryChart).symm ∘ unitaryChart) = _root_.id :=
    funext fun x => (unitaryChart).symm_apply_apply x
  rw [hid, Measure.map_id]

/-- The chart, back from the centralizer of a point of `∏_τ U(p_τ, n - p_τ)` to `U`. -/
def unitaryCentralizerSymmEquiv (y : productUnitaryGroup I n p) :
    pointCentralizer I n p y ≃ₜ*
      twistedCentralizer (MonoidHom.id U) ((unitaryChart).symm y) :=
  Langlands.BaseChange.twistedCentralizerEquiv (unitaryChart).symm (MonoidHom.id _)
    (MonoidHom.id _) (fun _ => rfl) y

/-- The chart, back from the orbit of a point of `∏_τ U(p_τ, n - p_τ)` to `U`. -/
def unitaryOrbitQuotientSymmEquiv (y : productUnitaryGroup I n p) :
    LeftQuotient (pointCentralizer I n p y) ≃ₜ
      LeftQuotient (twistedCentralizer (MonoidHom.id U) ((unitaryChart).symm y)) :=
  Langlands.BaseChange.twistedOrbitQuotientEquiv (unitaryChart).symm (MonoidHom.id _)
    (MonoidHom.id _) (fun _ => rfl) y

variable {D C}

/-- The centralizer measure of orbit measures of `∏_τ U(p_τ, n - p_τ)`, transported to `U`. -/
def pullbackCentralizer {μ : Measure G₁} {y : productUnitaryGroup I n p} {c : ℝ}
    (N : OrbitMeasures I n p (unitaryAmbientMeasure D C μ) y c) :
    Measure (twistedCentralizer (MonoidHom.id U) ((unitaryChart).symm y)) :=
  N.centralizer.map (unitaryCentralizerSymmEquiv D C y)

/-- The quotient measure of orbit measures of `∏_τ U(p_τ, n - p_τ)`, transported to `U`. -/
def pullbackQuotient {μ : Measure G₁} {y : productUnitaryGroup I n p} {c : ℝ}
    (N : OrbitMeasures I n p (unitaryAmbientMeasure D C μ) y c) :
    Measure (LeftQuotient (twistedCentralizer (MonoidHom.id U) ((unitaryChart).symm y))) :=
  N.quotient.map (unitaryOrbitQuotientSymmEquiv D C y)

omit [Module.Finite ℚ A] in
instance isHaarMeasure_pullbackCentralizer {μ : Measure G₁}
    {y : productUnitaryGroup I n p} {c : ℝ}
    (N : OrbitMeasures I n p (unitaryAmbientMeasure D C μ) y c) :
    IsHaarMeasure (pullbackCentralizer N) := by
  have := N.haar
  exact ContinuousMulEquiv.isHaarMeasure_map _ (unitaryCentralizerSymmEquiv D C y)

omit [Module.Finite ℚ A] in
instance isMulRightInvariant_pullbackCentralizer {μ : Measure G₁}
    {y : productUnitaryGroup I n p} {c : ℝ}
    (N : OrbitMeasures I n p (unitaryAmbientMeasure D C μ) y c) :
    IsMulRightInvariant (pullbackCentralizer N) := by
  have := N.rightInvariant
  exact isMulRightInvariant_map (unitaryCentralizerSymmEquiv D C y) _

omit [Module.Finite ℚ A] in
/-- The transported centralizer measure has the trace density of the given one. -/
theorem hasTraceDensity_pullbackCentralizer {μ : Measure G₁}
    {y : productUnitaryGroup I n p} {c : ℝ}
    (N : OrbitMeasures I n p (unitaryAmbientMeasure D C μ) y c) :
    KottwitzReal.HasTraceDensity (pullbackCentralizer N) (fun h => pointMatrices D C h.val.val.val)
      (skewCommutant s (pointMatrices D C ((unitaryChart).symm y).val.val)) c := by
  have hV := eq_centralizerLie D C (δ := (unitaryChart).symm y)
    (V := skewCommutant s (pointMatrices D C ((unitaryChart).symm y).val.val))
    (fun _ => Iff.rfl)
  change _ = centralizerLie I n p
    (unitaryMatrices I n p (unitaryChart ((unitaryChart).symm y))) at hV
  rw [ContinuousMulEquiv.apply_symm_apply] at hV
  have hd := N.density
  rw [← hV, ← hasTraceDensity_iff_unitary] at hd
  exact hd.map_measurableEquiv (unitaryCentralizerSymmEquiv D C y).toHomeomorph.toMeasurableEquiv
    (fun h => pointMatrices_harrisUnitaryChart_symm D C h.1)

/-- The transported quotient measure is compatible with the restriction of `μ` to `U`. -/
theorem isCompatible_pullbackQuotient {μ : Measure G₁}
    {y : productUnitaryGroup I n p} {c : ℝ}
    (N : OrbitMeasures I n p (unitaryAmbientMeasure D C μ) y c) :
    IsCompatible _ (unitaryRestriction D μ) (pullbackCentralizer N) (pullbackQuotient N) := by
  have := N.rightInvariant
  have h := isCompatible_map_equiv (unitaryChart).symm (pointCentralizer I n p y)
    (twistedCentralizer (MonoidHom.id U) ((unitaryChart).symm y))
    (unitaryCentralizerSymmEquiv D C y) (fun _ => rfl) (unitaryOrbitQuotientSymmEquiv D C y)
    (fun _ => rfl) (unitaryAmbientMeasure D C μ) N.centralizer N.quotient N.compatible
  rwa [map_symm_unitaryAmbientMeasure] at h

omit [Module.Finite ℚ A] in
/-- Orbital integrals for the transported quotient measure are the given orbital integrals of
the transported function. -/
theorem orbitalIntegral_pullbackQuotient {μ : Measure G₁}
    {y : productUnitaryGroup I n p} {c : ℝ}
    (N : OrbitMeasures I n p (unitaryAmbientMeasure D C μ) y c) (F : U → ℂ) :
    orbitalIntegral ((unitaryChart).symm y) (pullbackQuotient N) F =
      orbitalIntegral y N.quotient (F ∘ (unitaryChart).symm) :=
  (Langlands.BaseChange.integrable_and_twistedOrbitalIntegral_map_equiv
    (unitaryChart).symm (MonoidHom.id _) (MonoidHom.id _) (fun _ => rfl) y
    N.quotient F).2

variable (D C)

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
theorem isStablyConjugate_trans {a b c : G} (hab : IsStablyConjugate D a b)
    (hbc : IsStablyConjugate D b c) : IsStablyConjugate D a c :=
  IsConj.trans hab hbc

omit [Module.Finite ℚ A] in
/-- Regular semisimplicity is a stable invariant. -/
theorem isRegularSemisimple_of_isStablyConjugate {γ δ : G} (h : IsStablyConjugate D γ δ)
    (hγ : IsRegularSemisimple D C γ) : IsRegularSemisimple D C δ := fun τ => by
  rw [← charpoly_eq_of_isStablyConjugate D C h τ]
  exact hγ τ

/-- **Weighted class sums.** Let `γ` be a semisimple Harris point of positive multiplier, and
let `y` be the image in `∏_τ U(p_τ, n - p_τ)` of its normalization. Weight the orbital integrals
at the `U`-classes of the stable class of `y` by `ε` times the centralizer sign of the Harris class
containing them. The weighted sum of the orbital integrals of the restriction of `f` to the
multiplier level of `γ` is `ε` times the Harris stable orbital integral of `f`, provided the orbit
functions on `G₁` are integrable. -/
theorem weightedOrbitalIntegral_unitary_eq (μ : Measure G₁) [IsHaarMeasure μ] {γ : G}
    (hpos : 0 < ((multiplier σ γ : ℝˣ) : ℝ))
    (S : StableClassMeasures D C μ γ) (y : productUnitaryGroup I n p)
    (hy : ((unitaryChart).symm y : G₁) = normalized σ γ)
    (N : Langlands.RealReductive.StableClassMeasures I n p
      (unitaryAmbientMeasure D C μ) y S.densityScale)
    (f : G → ℂ)
    (hf : ∀ i, Integrable (twistedOrbitFunction (MonoidHom.id G₁)
      (normalized σ (S.representatives i)) (orbitalTest D (S.representatives i) f))
      (S.orbital i).quotient)
    (wt : Fin N.size → ℂ) (ε : ℂ)
    (hwt : ∀ j i, IsConj (normalized σ (S.representatives i))
      ((unitaryChart).symm (N.representatives j) : G₁) →
        wt j = ε * centralizerSign D C (S.representatives i)) :
    ∑ j, wt j * orbitalIntegral (N.representatives j) (N.orbit j).quotient
        (fun y => orbitalTest D γ f ((unitaryChart).symm y : G₁)) =
      ε * stableOrbitalIntegral D C S f := by
  have hmult : ∀ i, multiplier σ (S.representatives i) = multiplier σ γ := fun i =>
    (multiplier_eq_of_isStablyConjugate D (S.inStableClass i)).symm
  have hscale : ∀ i, scale σ (S.representatives i) = scale σ γ := fun i =>
    scale_eq_of_multiplier_eq D (hmult i)
  have hposi : ∀ i, 0 < ((multiplier σ (S.representatives i) : ℝˣ) : ℝ) := fun i => by
    rw [hmult i]
    exact hpos
  let u : Fin S.size → U := fun i =>
    ⟨normalized σ (S.representatives i), normalized_mem_normOneUnitary D (hposi i)⟩
  let γ₁ : U := (unitaryChart).symm y
  have hγ₁ : γ₁.val = normalized σ γ := hy
  have hγ₁y : unitaryChart γ₁ = y := (unitaryChart).apply_symm_apply y
  have horb : ∀ i, orbitalTest D (S.representatives i) f = orbitalTest D γ f := fun i => by
    funext g
    unfold orbitalTest
    rw [hscale i]
  have hf' : ∀ i, Integrable (twistedOrbitFunction (MonoidHom.id G₁)
      (normalized σ (S.representatives i)) (orbitalTest D γ f)) (S.orbital i).quotient :=
    fun i => by
      rw [← horb i]
      exact hf i
  let w : Fin N.size → U := fun j => (unitaryChart).symm (N.representatives j)
  have hchart : ∀ j, unitaryChart (w j) = N.representatives j := fun j =>
    (unitaryChart).apply_symm_apply _
  let ρ : positiveRealScalars := ⟨scale σ γ, scale_mem_positiveRealScalars σ γ⟩
  have hstab : ∀ x : U, Langlands.RealReductive.IsStablyConjugate I n p
      (unitaryChart γ₁) (unitaryChart x) →
      IsStablyConjugate D γ (scalarPoint σ ρ.1 * x.val.val) := by
    intro x hx
    have h := (isStablyConjugate_scalarPoint_mul_iff D C ρ γ₁.val x.val).mpr
      ((isStablyConjugate_harrisUnitaryChart_iff D C γ₁ x).mp hx)
    rwa [show scalarPoint σ ρ.1 * γ₁.val.val = γ by
      rw [hγ₁]; exact scalarPoint_mul_normalized σ γ] at h
  have hκ : ∀ j, ∃ i, IsConj ((u i : U) : G₁) ((w j : U) : G₁) := by
    intro j
    have hj := N.stablyConjugate j
    rw [← hchart j, ← hγ₁y] at hj
    obtain ⟨i, hi⟩ := S.exhaustive _ (hstab (w j) hj)
    refine ⟨i, ?_⟩
    have h := isConj_normalized_of_isConj D hi
    rw [normalized_scalarPoint_mul_normOne] at h
    exact h
  choose κ hκ using hκ
  have hdist : ∀ j k : Fin N.size, IsConj (w j) (w k) → j = k := by
    intro j k hjk
    by_contra hne
    apply N.distinct hne
    rw [← hchart j, ← hchart k]
    exact (isConj_harrisUnitaryChart_iff D C _ _).mpr hjk
  have hclass : ∀ i, ∀ x : U, IsConj ((u i : U) : G₁) (x : G₁) →
      ∃ j ∈ Finset.univ.filter (fun j => κ j = i), IsConj (w j) x := by
    intro i x hx
    have hsx : IsStablyConjugate D γ₁.val.val x.val.val := by
      rw [hγ₁]
      exact isStablyConjugate_trans D (isStablyConjugate_normalized D C (S.inStableClass i))
        (isStablyConjugate_of_isConj D ((normOne σ).subtype.map_isConj hx))
    have hx' : Langlands.RealReductive.IsStablyConjugate I n p
        (unitaryChart γ₁) (unitaryChart x) :=
      (isStablyConjugate_harrisUnitaryChart_iff D C γ₁ x).mpr hsx
    rw [hγ₁y] at hx'
    obtain ⟨j, hj⟩ := N.exhaustive _ hx'
    rw [← hchart j] at hj
    have hjx := (isConj_harrisUnitaryChart_iff D C _ _).mp hj
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hjx⟩
    have hjx₁ : IsConj ((w j : U) : G₁) (x : G₁) := (normOneUnitary σ).subtype.map_isConj hjx
    have hci : IsConj (normalized σ (S.representatives (κ j)))
        (normalized σ (S.representatives i)) := ((hκ j).trans hjx₁).trans hx.symm
    have hrr := isConj_of_isConj_normalized D (by rw [hscale, hscale]) hci
    by_contra hne
    exact S.distinct hne hrr
  have hO : ∀ j, orbitalIntegral (N.representatives j) (N.orbit j).quotient
      (fun y => orbitalTest D γ f ((unitaryChart).symm y : G₁)) =
      orbitalIntegral (w j) (pullbackQuotient (N.orbit j))
        (fun v : U => orbitalTest D γ f (v : G₁)) := fun j =>
    (orbitalIntegral_pullbackQuotient (N.orbit j) (fun v : U => orbitalTest D γ f (v : G₁))).symm
  have hsum : ∀ i, ∑ j ∈ Finset.univ.filter (fun j => κ j = i),
      orbitalIntegral (w j) (pullbackQuotient (N.orbit j))
        (fun v : U => orbitalTest D γ f (v : G₁)) =
      orbitalIntegral (normalized σ (S.representatives i)) (S.orbital i).quotient
        (orbitalTest D γ f) := by
    intro i
    have := (S.orbital i).haar
    have := (S.orbital i).rightInvariant
    have hne : ((scale σ (S.representatives i) : ℝˣ) : ℝ) ≠ 0 := Units.ne_zero _
    have hpm : pointMatrices D C (normalized σ (S.representatives i)).val =
        ((scale σ (S.representatives i) : ℝˣ) : ℝ)⁻¹ • pointMatrices D C (S.representatives i) :=
      funext (pointMatrices_normalized D C (S.representatives i))
    refine sum_orbitalIntegral_unitary_eq D C μ (u i)
      (isSemisimple_normalized D C (S.semisimple i)) S.densityScale_pos
      (S.orbital i).centralizer (fun X => ?_) (S.orbital i).normalizedDensity
      (S.orbital i).compatible _ w (fun j hj => ?_) (fun j _ k _ h => hdist j k h) (hclass i)
      (fun j => pullbackCentralizer (N.orbit j))
      (fun j => hasTraceDensity_pullbackCentralizer (N.orbit j))
      (fun j => pullbackQuotient (N.orbit j))
      (fun j => isCompatible_pullbackQuotient (N.orbit j)) (orbitalTest D γ f) (hf' i)
    · refine Iff.trans (b := s X = -X ∧ Commute X (pointMatrices D C (S.representatives i)))
        Iff.rfl (and_congr_right' ?_)
      change Commute X (pointMatrices D C (S.representatives i)) ↔
        Commute X (pointMatrices D C (normalized σ (S.representatives i)).val)
      rw [hpm]
      exact ⟨fun h => h.smul_right _, fun h => by
        simpa only [smul_inv_smul₀ hne] using
          h.smul_right ((scale σ (S.representatives i) : ℝˣ) : ℝ)⟩
    · obtain ⟨-, hj⟩ := Finset.mem_filter.mp hj
      rw [← hj]
      exact hκ j
  unfold Langlands.Shimura.KottwitzReal.stableOrbitalIntegral
  rw [Finset.sum_congr rfl fun j _ => congrArg (wt j * ·) (hO j),
    ← Finset.sum_fiberwise Finset.univ κ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfib : ∑ j ∈ Finset.univ.filter (fun j => κ j = i), wt j *
        orbitalIntegral (w j) (pullbackQuotient (N.orbit j))
          (fun v : U => orbitalTest D γ f (v : G₁)) =
      ∑ j ∈ Finset.univ.filter (fun j => κ j = i),
        (ε * centralizerSign D C (S.representatives i)) *
          orbitalIntegral (w j) (pullbackQuotient (N.orbit j))
            (fun v : U => orbitalTest D γ f (v : G₁)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨-, hj⟩ := Finset.mem_filter.mp hj
    rw [hwt j i (by rw [← hj]; exact hκ j)]
  rw [hfib, ← Finset.mul_sum, hsum i, horb i, mul_assoc]

/-- **Harris and unitary stable orbital integrals.** Let `γ` be a regular semisimple Harris
point of positive multiplier, and let `y` be the image in `∏_τ U(p_τ, n - p_τ)` of its
normalization. For the Haar measure transported from `μ`, the stable orbital integral at `y` of
the restriction of `f` to the multiplier level of `γ` is the Harris stable orbital integral of
`f`, provided the orbit functions on `G₁` are integrable. -/
theorem stableOrbitalIntegral_unitary_eq (μ : Measure G₁) [IsHaarMeasure μ] {γ : G}
    (hγ : IsRegularSemisimple D C γ) (hpos : 0 < ((multiplier σ γ : ℝˣ) : ℝ))
    (S : StableClassMeasures D C μ γ) (y : productUnitaryGroup I n p)
    (hy : ((unitaryChart).symm y : G₁) = normalized σ γ)
    (N : Langlands.RealReductive.StableClassMeasures I n p
      (unitaryAmbientMeasure D C μ) y S.densityScale)
    (f : G → ℂ)
    (hf : ∀ i, Integrable (twistedOrbitFunction (MonoidHom.id G₁)
      (normalized σ (S.representatives i)) (orbitalTest D (S.representatives i) f))
      (S.orbital i).quotient) :
    N.stableOrbitalIntegral (fun y => orbitalTest D γ f ((unitaryChart).symm y : G₁)) =
      stableOrbitalIntegral D C S f := by
  have h := weightedOrbitalIntegral_unitary_eq D C μ hpos S y hy N f hf (fun _ => 1) 1
    (fun j i _ => by
      rw [centralizerSign_eq_one_of_isRegularSemisimple D C
        (isRegularSemisimple_of_isStablyConjugate D C (S.inStableClass i) hγ), one_mul])
  simp only [one_mul] at h
  exact h

end Pullback

section Vanishing

variable [Module.Finite ℚ A]

omit [IsScalarTower E F A] [Module.Finite ℚ A] in
private theorem orbitalIntegral_const_mul_aux {H : Type*} [Group H] (δ : H)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id H) δ))) (k : ℂ) (g : H → ℂ) :
    orbitalIntegral δ ν (fun x => k * g x) = k * orbitalIntegral δ ν g := by
  have h : twistedOrbitFunction (MonoidHom.id H) δ (fun x => k * g x) =
      fun q => k * twistedOrbitFunction (MonoidHom.id H) δ g q :=
    funext fun q => Quotient.inductionOn q fun _ => rfl
  change ∫ q, twistedOrbitFunction (MonoidHom.id H) δ (fun x => k * g x) q ∂ν =
    k * ∫ q, twistedOrbitFunction (MonoidHom.id H) δ g q ∂ν
  rw [h, integral_const_mul]

/-- Orbital measures of any positive trace-density scale exist at a semisimple point. -/
theorem nonempty_orbitalMeasures (μ : Measure G₁) [IsHaarMeasure μ] (γ : G)
    (hγ : IsSemisimple D C γ) {c : ℝ} (hc : 0 < c) : Nonempty (OrbitalMeasures D C μ γ c) := by
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : T2Space G₁ := t2Space_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : LocallyCompactSpace (sliceCentralizer D γ) :=
    (isClosed_sliceCentralizer D γ).locallyCompactSpace
  let : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  let : μ.Regular := regular_of_haar_secondCountable μ
  obtain ⟨η, hη, hr, hd⟩ := exists_normalized_sliceCentralizerHaar D C γ hγ
  let : IsHaarMeasure η := hη
  let : IsMulRightInvariant η := hr
  let b : NNReal := ⟨c, hc.le⟩
  have hb : b ≠ 0 := NNReal.coe_ne_zero.mp (show (b : ℝ) ≠ 0 from hc.ne')
  let : IsHaarMeasure (b • η) := IsHaarMeasure.nnreal_smul η hb
  let : SecondCountableTopology (sliceCentralizer D γ) :=
    TopologicalSpace.Subtype.secondCountableTopology (sliceCentralizer D γ : Set G₁)
  let : (b • η).Regular := regular_of_haar_secondCountable _
  obtain ⟨ν, hν⟩ :=
    compatibleMeasureExists (sliceCentralizer D γ) (isClosed_sliceCentralizer D γ) μ (b • η)
  have hd' := HasTraceDensity.nnreal_smul hd b
  rw [mul_one] at hd'
  exact ⟨{
    centralizer := b • η
    haar := inferInstance
    rightInvariant := inferInstance
    normalizedDensity := hd'
    quotient := ν
    compatible := hν }⟩

/-- Harris stable class measures of trace-density scale `c` at a semisimple point that is not
elliptic. -/
def nonEllipticStableClassMeasures (μ : Measure G₁) [IsHaarMeasure μ] {γ : G}
    (hγ : IsSemisimple D C γ) (hne : ¬ IsElliptic D C γ) {c : ℝ} (hc : 0 < c) :
    StableClassMeasures D C μ γ :=
  let h := exists_stableClass_representatives D C γ hγ
  { densityScale := c
    densityScale_pos := hc
    size := h.choose
    representatives := h.choose_spec.choose
    semisimple := fun i =>
      isSemisimple_of_isStablyConjugate D C (h.choose_spec.choose_spec.1 i) hγ
    inStableClass := h.choose_spec.choose_spec.1
    distinct := h.choose_spec.choose_spec.2.1
    exhaustive := h.choose_spec.choose_spec.2.2
    orbital := fun i => Classical.choice (nonempty_orbitalMeasures D C μ _
      (isSemisimple_of_isStablyConjugate D C (h.choose_spec.choose_spec.1 i) hγ) hc)
    compactForm := fun e => absurd e hne }

/-- **Vanishing transfer.** Suppose a Harris test function has zero stable orbital integrals
at every regular non-elliptic point. Then the pullback of `orbitalTest D γ₀ f.toFun` along the
inverse unitary chart also has zero stable orbital integrals at every regular non-elliptic
point, for every positive trace-density scale. The inverse chart has multiplier one, so
this pullback samples the Harris function at the positive multiplier level `|ν(γ₀)|`. -/
theorem hasNonEllipticStableVanishing_unitary {χ : Subgroup.center G →* ℂˣ} (μ : Measure G₁)
    [IsHaarMeasure μ] (f : TestFunction σ χ)
    (hvan : HasRegularNonEllipticVanishing D C μ f.toFun) (γ₀ : G) {c : ℝ} (hc : 0 < c) :
    HasNonEllipticStableVanishing I n p (unitaryAmbientMeasure D C μ) c
      (fun y => orbitalTest D γ₀ f.toFun ((unitaryChart).symm y : G₁)) := by
  intro y hreg hell Mu
  let x := (unitaryChart).symm y
  have hxy : unitaryChart x = y := (unitaryChart).apply_symm_apply y
  have hreg' : IsRegularSemisimple D C x.val.val := by
    apply (isRegularPoint_harrisUnitaryChart_iff D C x).mp
    change IsRegularPoint I n p (unitaryChart x)
    rwa [hxy]
  have hell' : ¬ IsElliptic D C x.val.val := by
    intro hx
    apply hell
    have hx' : IsEllipticPoint I n p (unitaryChart x) :=
      (isEllipticPoint_harrisUnitaryChart_iff D C x).mpr hx
    rwa [hxy] at hx'
  have hpos : 0 < ((multiplier σ x.val.val : ℝˣ) : ℝ) := by
    rw [multiplier_normOneUnitary, Units.val_one]
    exact one_pos
  let S := nonEllipticStableClassMeasures D C μ hreg'.isSemisimple hell' hc
  have hO := stableOrbitalIntegral_unitary_eq D C μ hreg' hpos S y
    (normalized_normOne D x.val).symm Mu f.toFun
    (fun i => integrable_orbitalTest_of_isSemisimple D C f _ (S.semisimple i) (S.orbital i))
  have h0 : Mu.stableOrbitalIntegral
      (fun y => f.toFun ((unitaryChart).symm y : G₁).val) = 0 := by
    have h := hO
    rw [orbitalTest_normOne, hvan _ hreg' hell' S] at h
    exact h
  have hK : ∀ j, orbitalIntegral (Mu.representatives j) (Mu.orbit j).quotient
      (fun y => orbitalTest D γ₀ f.toFun ((unitaryChart).symm y : G₁)) =
      (χ (scalarCentral σ (scale σ γ₀)) : ℂ) *
        orbitalIntegral (Mu.representatives j) (Mu.orbit j).quotient
          (fun y => f.toFun ((unitaryChart).symm y : G₁).val) := fun j => by
    rw [orbitalTest_eq_scale_smul]
    exact orbitalIntegral_const_mul_aux _ _ _ _
  unfold Langlands.RealReductive.StableClassMeasures.stableOrbitalIntegral at h0 ⊢
  rw [Finset.sum_congr rfl fun j _ => hK j, ← Finset.mul_sum, h0, mul_zero]

end Vanishing

end Langlands.Shimura.KottwitzReal
