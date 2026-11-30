import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.DeterminantSliceEllipticOrbitalCharacterStatement
import Langlands.BaseChange.EllipticPseudoCoefficientOrbitalStatement
import Langlands.BaseChange.ProperInducedVanishingOrbitalUntwisted

/-!
# The simple local trace formula on determinant slices: a reduction

`DeterminantSliceEllipticOrbitalCharacterReductionStatement` is the implication
`ProperInducedVanishingOrbitalStatement → EllipticPseudoCoefficientOrbitalStatement →
DeterminantSliceEllipticOrbitalCharacterStatement`, proved here as
`determinantSliceEllipticOrbitalCharacter_reduction`. The first premise makes a function
killing the properly induced characters elliptic; the second gives the `χ`-weighted central
average of its orbital integrals at a regular elliptic `γ`; for a function normalized on
determinant slices and `|det γ| = 1` that average is the orbital integral itself, times the
volume of the central elements with `|det z| = 1`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Homogeneity

variable {G : Type*} [Group G]

/-- An orbital integral is homogeneous: `O_δ(c f) = c O_δ(f)`, with no integrability
hypothesis. -/
theorem orbitalIntegral_const_mul (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (c : ℂ) (f : G → ℂ) :
    orbitalIntegral δ ν (fun x => c * f x) = c * orbitalIntegral δ ν f := by
  have h : twistedOrbitFunction (MonoidHom.id G) δ (fun x => c * f x) =
      fun q => c * twistedOrbitFunction (MonoidHom.id G) δ f q :=
    funext fun q => Quotient.inductionOn q fun _ => rfl
  change ∫ q, twistedOrbitFunction (MonoidHom.id G) δ (fun x => c * f x) q ∂ν =
    c * ∫ q, twistedOrbitFunction (MonoidHom.id G) δ f q ∂ν
  rw [h, integral_const_mul]

end Homogeneity

section CentralKernel

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- The central elements `z` of `GL_n(F)` with `|det z| = 1`. -/
def centralDeterminantKernel : Set (Subgroup.center (GeneralLinear n F)) :=
  {z | determinantNorm F n z = 1}

theorem one_mem_centralDeterminantKernel : 1 ∈ centralDeterminantKernel F n := by
  simp [centralDeterminantKernel]

theorem isLocallyConstant_determinantNorm_center :
    IsLocallyConstant fun z : Subgroup.center (GeneralLinear n F) => determinantNorm F n z :=
  (determinantNorm_isLocallyConstant F n).comp_continuous continuous_subtype_val

theorem isOpen_centralDeterminantKernel : IsOpen (centralDeterminantKernel F n) :=
  (isLocallyConstant_determinantNorm_center F n).isOpen_fiber 1

theorem isClosed_centralDeterminantKernel : IsClosed (centralDeterminantKernel F n) :=
  (isLocallyConstant_determinantNorm_center F n).isClosed_fiber 1

/-- A scalar matrix `a · 1` has `|det| = |a|ⁿ`. -/
theorem determinantNorm_scalar (a : Fˣ) :
    determinantNorm F n (GeneralLinear.scalar a) = Plancherel.fieldNormUnits F a ^ n := by
  simp only [determinantNorm, MonoidHom.comp_apply, GeneralLinear.determinant,
    GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar, map_pow, Fintype.card_fin]

/-- For `0 < n`, the central elements with `|det z| = 1` are the scalar matrices of units of
the valuation ring; they form a compact set. -/
theorem isCompact_centralDeterminantKernel (hn : 0 < n) :
    IsCompact (centralDeterminantKernel F n) := by
  let φ : Fˣ → Subgroup.center (GeneralLinear n F) := fun a =>
    ⟨GeneralLinear.scalar a, scalar_mem_center F n a⟩
  have hφ : Continuous φ :=
    Continuous.subtype_mk (GeneralLinear.scalarContinuous (n := n) (R := F)).continuous _
  refine ((isCompact_unitGroup F).image hφ).of_isClosed_subset
    (isClosed_centralDeterminantKernel F n) ?_
  intro z hz
  obtain ⟨a, ha⟩ := exists_scalar_of_mem_center F n z.property
  refine ⟨a, ?_, Subtype.ext ha⟩
  rw [SetLike.mem_coe, ← Plancherel.fieldNormUnits_ker, MonoidHom.mem_ker]
  have h1 : determinantNorm F n (GeneralLinear.scalar a) = 1 := by
    rw [ha]
    exact hz
  rw [determinantNorm_scalar] at h1
  apply Units.ext
  have h2 : ((Plancherel.fieldNormUnits F a : NNReal)) ^ n = 1 := by
    have := congrArg (fun u : NNRealˣ => (u : NNReal)) h1
    simpa using this
  exact (pow_eq_one_iff_of_nonneg (by positivity) hn.ne').1 h2

end CentralKernel

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- For a function normalized on determinant slices and `|det γ| = 1`, the `χ`-weighted
orbital integral at `γ` of the central translate `x ↦ f(z x)` is `O_γ(f)` when `|det z| = 1`
and `0` otherwise. -/
theorem centralCharacter_mul_orbitalIntegral_translate
    {χ : Subgroup.center (GeneralLinear n F) →* ℂˣ} {f : GeneralLinear n F → ℂ}
    (hf : IsDeterminantSliceNormalized χ f) {γ : GeneralLinear n F}
    (hγ : determinantNorm F n γ = 1)
    (νγ : Measure (LeftQuotient (glCentralizer γ))) (z : Subgroup.center (GeneralLinear n F)) :
    (χ z : ℂ) * orbitalIntegral γ νγ (fun x => f (z.val * x)) =
      (centralDeterminantKernel F n).indicator (fun _ => orbitalIntegral γ νγ f) z := by
  by_cases hz : determinantNorm F n z = 1
  · rw [Set.indicator_of_mem (show z ∈ centralDeterminantKernel F n from hz)]
    have hfz : (fun x => f (z.val * x)) = fun x => (χ z : ℂ)⁻¹ * f x :=
      funext (hf.1 z hz)
    rw [hfz, orbitalIntegral_const_mul, ← mul_assoc, mul_inv_cancel₀ (Units.ne_zero (χ z)),
      one_mul]
  · rw [Set.indicator_of_notMem (show z ∉ centralDeterminantKernel F n from hz)]
    have hzero : twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ
        (fun x => f (z.val * x)) = fun _ => 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x =>
        change f (z.val * (x⁻¹ * γ * x)) = 0
        by_contra hne
        apply hz
        have hdet := hf.2 z⁻¹ (z.val * (x⁻¹ * γ * x)) hne (by
          rw [Subgroup.coe_inv, ← mul_assoc, inv_mul_cancel, one_mul, map_mul, map_mul,
            map_inv, hγ, mul_one, inv_mul_cancel])
        rw [map_mul, map_mul, map_mul, map_inv, hγ, mul_one, inv_mul_cancel, mul_one] at hdet
        exact hdet
    change (χ z : ℂ) * ∫ q, twistedOrbitFunction (MonoidHom.id (GeneralLinear n F)) γ
      (fun x => f (z.val * x)) q ∂νγ = 0
    rw [hzero, integral_zero, mul_zero]

end Transport

/-- The simple local trace formula on determinant slices follows from the vanishing of orbital
integrals off the elliptic set for functions killing properly induced characters and from the
simple local trace formula for the central average of an elliptic pseudo-coefficient. -/
def DeterminantSliceEllipticOrbitalCharacterReductionStatement : Prop :=
  ProperInducedVanishingOrbitalStatement.{u, u, uV} →
    EllipticPseudoCoefficientOrbitalStatement.{u, uV} →
      DeterminantSliceEllipticOrbitalCharacterStatement.{u, uV}

/-- Proof of `DeterminantSliceEllipticOrbitalCharacterReductionStatement`: ellipticity from
`ProperInducedVanishingOrbitalStatement` at `σ = 1`, the central average from
`EllipticPseudoCoefficientOrbitalStatement` for a Haar measure on the centre, and its
comparison with `O_γ(f)` through `centralCharacter_mul_orbitalIntegral_translate`. -/
theorem determinantSliceEllipticOrbitalCharacter_reduction :
    DeterminantSliceEllipticOrbitalCharacterReductionStatement.{u, uV} := by
  intro hP hK F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have _ := LocalFieldTopology.generalLinear_t2Space F n
  have _ := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro V _ _ π hπ hirr hsq χ hχ μ _ f ha hb hnorm γ hγ hdet μγ _ _ νγ hνγ θ hθ
  -- `f` is elliptic
  have hell : OrbitalIntegralsVanishOffElliptic μ ⇑f :=
    orbitalIntegralsVanishOffElliptic_of_properInducedVanishing hP F n hn μ f
      fun B hB X _ _ Ξ hΞ hirrΞ _ h => hb B hB X Ξ hΞ hirrΞ h
  -- a Haar measure on the centre
  have hZc : IsClosed (Subgroup.center (GeneralLinear n F) : Set (GeneralLinear n F)) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have _ : LocallyCompactSpace (Subgroup.center (GeneralLinear n F)) :=
    hZc.locallyCompactSpace
  let μZ : Measure (Subgroup.center (GeneralLinear n F)) := Measure.haar
  obtain ⟨c, hc, hEq⟩ := hK F n hn V π hπ hirr hsq χ hχ μ f ha hell μZ γ hγ μγ νγ hνγ θ hθ
  -- the central average is `μZ(Z₀) · O_γ(f)`
  have hint : ∫ z, (χ z : ℂ) * orbitalIntegral γ νγ (fun x => f (z.val * x)) ∂μZ =
      ((μZ.real (centralDeterminantKernel F n) : ℝ) : ℂ) * orbitalIntegral γ νγ ⇑f := by
    rw [show (fun z : Subgroup.center (GeneralLinear n F) =>
        (χ z : ℂ) * orbitalIntegral γ νγ (fun x => f (z.val * x))) =
        (centralDeterminantKernel F n).indicator (fun _ => orbitalIntegral γ νγ ⇑f) from
      funext (centralCharacter_mul_orbitalIntegral_translate hnorm hdet νγ),
      integral_indicator_const _ (isOpen_centralDeterminantKernel F n).measurableSet,
      Complex.real_smul]
  have hpos : 0 < μZ.real (centralDeterminantKernel F n) :=
    ENNReal.toReal_pos
      ((isOpen_centralDeterminantKernel F n).measure_pos μZ
        ⟨1, one_mem_centralDeterminantKernel F n⟩).ne'
      (isCompact_centralDeterminantKernel F n hn).measure_lt_top.ne
  refine ⟨c / μZ.real (centralDeterminantKernel F n), div_pos hc hpos, ?_⟩
  rw [hint] at hEq
  have hne : ((μZ.real (centralDeterminantKernel F n) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 hpos.ne'
  rw [Complex.ofReal_div, div_mul_eq_mul_div, ← hEq, mul_div_cancel_left₀ _ hne]

end Langlands.BaseChange
