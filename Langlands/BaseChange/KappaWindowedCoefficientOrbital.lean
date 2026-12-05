import Langlands.BaseChange.CyclicInductionDeterminantWindow
import Langlands.BaseChange.EllipticTorusWindowVolume
import Langlands.BaseChange.KappaSupercuspidalCoefficientOrbitalProof
import Langlands.BaseChange.NormDeterminantWindowMeasure
import Langlands.Representation.Compact.CocompactCentralSquareIntegrableProof

/-! # Weighted orbital integrals of windowed conjugate coefficients -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory QuotientIntegration TraceFormula JacquetLanglands
open JacquetLanglands.EllipticCoefficient

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u v uV

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Algebra K F] [Module.Finite K F] [IsModuleTopology K F] {n : ℕ}

/-- Cutting a function with compact support on the central quotient by the determinant
window makes its pullback compactly supported on the group. -/
private theorem hasCompactSupport_determinantWindow_mul_centralPullback (hn : 0 < n) (k : ℕ)
    {a : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) → ℂ}
    (ha : HasCompactSupport a) :
    HasCompactSupport (fun x : GeneralLinear n F => determinantWindow K k x *
      a (QuotientGroup.mk x)) := by
  obtain ⟨C, hC, hcover⟩ :=
    Langlands.Renard.CompactRepresentation.exists_isCompact_image_superset
      (Subgroup.center (GeneralLinear n F)) ha
  obtain ⟨B, hB, hBC⟩ := exists_isCompact_scalar_of_abs_determinantOrder_le F n hn k hC
  let e (p : Fˣ × GeneralLinear n F) := GeneralLinear.scalar p.1 * p.2
  have he : Continuous e :=
    ((GeneralLinear.scalarContinuous (R := F) (n := n)).continuous.comp continuous_fst).mul
      continuous_snd
  refine HasCompactSupport.of_support_subset_isCompact ((hB.prod hC).image he) ?_
  intro x hx
  obtain ⟨y, hy, hyx⟩ := hcover (subset_tsupport _ (right_ne_zero_of_mul hx))
  obtain ⟨t, ht⟩ := exists_scalar_of_mem_center F n (QuotientGroup.eq.mp hyx)
  have hxy : x = GeneralLinear.scalar t * y := by
    calc
      x = y * (y⁻¹ * x) := by group
      _ = y * GeneralLinear.scalar t := by rw [ht]
      _ = GeneralLinear.scalar t * y :=
        Subgroup.mem_center_iff.mp (scalar_mem_center F n t) y
  have hD : x ∈ degreeWindow (normDeterminantOrderHom (K := K)) k 0 := by
    by_contra h
    apply left_ne_zero_of_mul hx
    rw [determinantWindow_eq_indicator_degreeWindow, Set.indicator_of_notMem h]
  have hb := abs_determinantOrder_le_of_mem_normWindow (K := K) k x hD
  rw [hxy] at hb
  exact ⟨(t, y), ⟨hBC t y hy hb, hy⟩, hxy.symm⟩

/-- At an elliptic regular element, the windowed orbit of a conjugate coefficient of an
irreducible supercuspidal representation has compact support on the group: the orbit
coefficient has compact support on the central quotient, and the window bounds the central
part. -/
theorem hasCompactSupport_determinantWindow_conjCoefficient_orbit [CharZero F] (hn : 0 < n)
    (k : ℕ) {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : GeneralLinear.IsSupercuspidal π)
    (x : V) (ℓ : SmoothDual π) (γ : GeneralLinear n F) (hγ : IsRegularElliptic γ) :
    HasCompactSupport (fun g : GeneralLinear n F =>
      determinantWindow K k g * star (ℓ.val (π (g⁻¹ * γ * g) x))) := by
  let G := GeneralLinear n F
  let Q := G ⧸ Subgroup.center G
  obtain ⟨U, _, hγU, C, hC, hCU⟩ := exists_open_eq_orbitCoefficient
    π x ℓ hn hπ γ⁻¹ (isRegularElliptic_inv hγ)
  let a' (q : Q) := star (orbitCoefficient π x ℓ γ⁻¹ q)
  have ha' : HasCompactSupport a' := HasCompactSupport.of_support_subset_isCompact hC
    (fun q hq => (hCU γ⁻¹ hγU).1 (fun hz => hq (by simp [a', hz])))
  have hap (y : G) : a' (QuotientGroup.mk y) = star (ℓ.val (π (y⁻¹ * γ * y) x)) := by
    change star (ℓ.val (π (y⁻¹ * γ⁻¹ * y)⁻¹ x)) = star (ℓ.val (π (y⁻¹ * γ * y) x))
    rw [show (y⁻¹ * γ⁻¹ * y)⁻¹ = y⁻¹ * γ * y by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, mul_assoc]]
  simpa only [hap] using hasCompactSupport_determinantWindow_mul_centralPullback (K := K) hn k ha'

/-- Let `γ` be elliptic regular, with `κ ∘ det` trivial on its centralizer, and let `d` be the
formal degree of `π` for the window measure `normDeterminantWindowMeasure k μ` on the central
quotient. There is a twisted character value `Θ` of `(π, A)` at `γ` such that, for
`f g = w_k g * star (ℓ (π g (A v)))` with `w_k = determinantWindow K k`, the centralizer window
volume `∫ w_k dμT` times `kappaOrbitalIntegral κ γ ν f` equals
`w_k γ * star (d⁻¹ * ℓ v * Θ)`. -/
theorem kappaWindowedCoefficientOrbital [CharZero F] (hn : 0 < n) {k : ℕ} (hk : 0 < k)
    (z : Fˣ) (hz : determinantNormOrder K (GeneralLinear.scalar z : GeneralLinear n F) = k)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V)
    (hπ : GeneralLinear.IsSupercuspidal π) (hi : π.IsIrreducible)
    (κ : Fˣ →* Circle) (hκ : IsLocallyConstant κ)
    (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ π A)
    (γ : GeneralLinear n F) (hγ : IsRegularElliptic γ)
    (hT : ∀ t ∈ glCentralizer γ, κ (GeneralLinear.determinant t) = 1) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI := centralQuotientMeasurableSpace F n
    haveI := centralQuotientBorelSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (d : ℝ),
      IsCentralFormalDegree (normDeterminantWindowMeasure (K := K) k μ) π d →
      ∃ Θ : ℂ, HasTwistedCharacterValue π hπ.1 A γ Θ ∧
        ∀ (v : V) (ℓ : SmoothDual π)
          (μT : Measure (glCentralizer γ)) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μ μT ν →
          let f : GeneralLinear n F → ℂ :=
            fun g => determinantWindow K k g * star (ℓ.val (π g (A v)))
          (∫ t : glCentralizer γ, determinantWindow K k t.val ∂μT) *
              kappaOrbitalIntegral κ γ ν f =
            determinantWindow K k γ * star ((d : ℂ)⁻¹ * ℓ.val v * Θ) := by
  intro μ _ d hd
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  let G := GeneralLinear n F
  let Z := Subgroup.center G
  let Q := G ⧸ Z
  let ω := κ.comp (GeneralLinear.determinant (n := n) (R := F))
  have hZ : ∀ z ∈ Z, κ (GeneralLinear.determinant z) = 1 := fun z hz =>
    hT z (by
      rw [glCentralizer_eq_centralizer]
      exact Subgroup.center_le_centralizer _ hz)
  let : (normDeterminantWindowMeasure (K := K) k μ).IsHaarMeasure :=
    normDeterminantWindowMeasure_isHaarMeasure hn hk z hz μ
  obtain ⟨Θ, hΘ, hInt⟩ :=
    kappaSupercuspidalCoefficientOrbital F n hn (normDeterminantWindowMeasure (K := K) k μ)
      κ hκ (fun z => hZ z z.property) π hπ hi d hd A hA γ hγ
  refine ⟨Θ, hΘ, ?_⟩
  intro v ℓ μT _ _ ν hν f
  obtain ⟨a, ha, haInt, haVal⟩ := hInt v ℓ
  let c (g : G) := star (ℓ.val (π g (A v)))
  have hc : Continuous c :=
    (((Hecke.orbitMap_locallyConstant π (hπ.1.1 (A v))).comp ℓ.val).continuous).star
  have hsup : HasCompactSupport (fun x : G => determinantWindow K k x * c (x⁻¹ * γ * x)) :=
    hasCompactSupport_determinantWindow_conjCoefficient_orbit (K := K) hn k π hπ (A v) ℓ γ hγ
  let t : glCentralizer γ := ⟨GeneralLinear.scalar z, scalar_mem_glCentralizer γ z⟩
  have hω : Continuous ω :=
    hκ.continuous.comp (GeneralLinear.determinantContinuous (R := F) (n := n)).continuous
  have hvol := integral_determinantWindow_weightedOrbit_eq (F := K)
    ω hω γ hT μT μ ν hν k t hz c hc hsup
  have hcut : weightedOrbitFunction ω γ hT f =
      fun q => determinantWindow K k γ * weightedOrbitFunction ω γ hT c q := by
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk]
      change (ω x : ℂ) * (determinantWindow K k (x⁻¹ * γ * x) * c (x⁻¹ * γ * x)) = _
      rw [determinantWindow_conj]
      ring
  rw [kappaOrbitalIntegral,
    dite_eq_left (show ∀ c ∈ glCentralizer γ, (κ.comp GeneralLinear.determinant) c = 1 from hT),
    weightedOrbitalIntegral, hcut, integral_const_mul]
  rw [mul_left_comm, ← weightedOrbitalIntegral, ← hvol]
  congr 1
  rw [← haVal, ← starRingEnd_apply, ← integral_conj, normDeterminantWindowMeasure,
    centralDegreeWindowMeasure,
    integral_map QuotientGroup.continuous_mk.measurable.aemeasurable
      (Complex.continuous_conj.comp_aestronglyMeasurable haInt.1),
    ← integral_indicator (isOpen_degreeWindow_normDeterminantOrder (K := K) k).measurableSet]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  beta_reduce
  rw [determinantWindow_eq_indicator_degreeWindow]
  by_cases hx : x ∈ degreeWindow (normDeterminantOrderHom (K := K)) k 0
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, one_mul, ha]
    change (ω x : ℂ) * star (ℓ.val (π (x⁻¹ * γ * x) (A v))) =
      star ((ω x : ℂ)⁻¹ * ℓ.val (π (x⁻¹ * γ * x) (A v)))
    rw [← Circle.coe_inv, Circle.coe_inv_eq_conj, star_mul', starRingEnd_apply, star_star]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, zero_mul]

end Langlands.BaseChange
