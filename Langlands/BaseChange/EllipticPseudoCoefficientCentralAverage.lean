import Langlands.BaseChange.EllipticCentralOrbitalFubini
import Langlands.BaseChange.EllipticCentralOrbitalConversion
import Langlands.BaseChange.NonellipticCharacterIntegralVanishing
import Langlands.BaseChange.EllipticSupportedOrbitalCharacterExpansionStatement
import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.BaseChange.EllipticCharacterOrthogonalityReduction
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyStatement
import Langlands.BaseChange.CentralQuotientFormalDegree
import Langlands.BaseChange.PseudoCoefficientExistenceReduction
import Langlands.Analysis.Local.CentralQuotientOrbitalMeasure
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Hecke.TestFunction

/-!
# Central orbital averages of a pseudo-coefficient on the regular elliptic set

For a discrete series representation `π` of `G = GL_n(F)` with central character `χ` and a
pseudo-coefficient `f` of `π` whose orbital integrals vanish at the regular semisimple
non-elliptic elements, the central orbital average `centralOrbitalAverage χ μZ μ̄ f` equals the
complex conjugate of the character of `π` at every regular elliptic element, assuming the
expansion of elliptic orbital integrals in discrete series characters
(`EllipticSupportedOrbitalCharacterExpansionStatement`), elliptic character orthogonality
(through `EllipticOrbitalCoefficientStatement` and `EllipticCoefficientTraceStatement`) and
the local constancy of orbital integrals modulo the centre. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Filter HarmonicAnalysis JacquetLanglands
open Langlands.QuotientIntegration

universe u uV

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Unfolding

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Multiplication by a central element preserves regular ellipticity in both directions. -/
theorem isRegularElliptic_center_mul_iff [CharZero F]
    (z : Subgroup.center (GeneralLinear n F)) (y : GeneralLinear n F) :
    IsRegularElliptic (z.val * y) ↔ IsRegularElliptic y := by
  refine ⟨fun h => ?_, fun h => isRegularElliptic_center_mul h z⟩
  have h' := isRegularElliptic_center_mul h z⁻¹
  simpa [← mul_assoc] using h'

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The chosen representative of a coset in `G / Z` of a regular elliptic element is regular
elliptic. -/
theorem isRegularElliptic_out_of_mem [CharZero F]
    {x : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)}
    (hx : x ∈ QuotientGroup.mk '' {g : GeneralLinear n F | IsRegularElliptic g}) :
    IsRegularElliptic (Quotient.out x) := by
  obtain ⟨g, hg, rfl⟩ := hx
  obtain ⟨z, hz⟩ := exists_center_out_mk g
  rw [hz, Subgroup.mem_center_iff.mp z.property g]
  exact isRegularElliptic_center_mul hg z

/-- A complex number of norm one has its inverse as complex conjugate. -/
theorem star_inv_of_norm_eq_one {u : ℂ} (hu : ‖u‖ = 1) : star u⁻¹ = u := by
  have h : u * star u = 1 := by
    change u * (starRingEnd ℂ) u = 1
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
    norm_num
  rw [inv_eq_of_mul_eq_one_right h, star_star]

/-- **Unfolding followed by the elliptic Weyl formula.** Let `G = GL_n(F)` and `G / Z` carry
their Borel σ-algebras. Let `μ̄` be the image on `G / Z` of a measure `νZ` on `Z \ G`
compatible with a Haar measure `μ` on `G` and a right-invariant Haar measure `μZ` on `Z`,
assume `μ̄` inversion invariant, and let `ν` satisfy `EllipticWeylIntegrationFor μ̄ ν`. Let `Ψ` be
strongly measurable and `μ`-integrable, vanishing off the regular elliptic set, and let `Φ`
be invariant under right multiplication by `Z` with `∫_Z Ψ(z y) dμZ(z) = Φ(y)`. Then
`x ↦ ∫_{G/Z} Φ(out g · out x · (out g)⁻¹) dμ̄(g)` is `ν`-integrable with integral `∫_G Ψ dμ`. -/
theorem integral_eq_integral_weyl_of_center_average
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    [μZ.IsMulRightInvariant]
    (νZ : Measure (LeftQuotient (Subgroup.center (GeneralLinear n F))))
    (hνZ : IsCompatible (Subgroup.center (GeneralLinear n F)) μ μZ νZ)
    [(Measure.map (Induction.quotientInversion
      (Subgroup.center (GeneralLinear n F))) νZ).IsInvInvariant]
    (ν : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
    (hW : EllipticWeylIntegrationFor (Measure.map (Induction.quotientInversion
      (Subgroup.center (GeneralLinear n F))) νZ) ν)
    (Ψ Φ : GeneralLinear n F → ℂ) (hΨm : StronglyMeasurable Ψ) (hΨ : Integrable Ψ μ)
    (hΨE : ∀ y, ¬ IsRegularElliptic y → Ψ y = 0)
    (hΦ : ∀ y, ∫ z, Ψ (z.val * y) ∂μZ = Φ y)
    (hΦZ : ∀ (z : Subgroup.center (GeneralLinear n F)) (y : GeneralLinear n F),
      Φ (y * z.val) = Φ y) :
    Integrable (fun x => ∫ g, Φ (Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹)
      ∂(Measure.map (Induction.quotientInversion
        (Subgroup.center (GeneralLinear n F))) νZ)) ν ∧
    ∫ g, Ψ g ∂μ = ∫ x, (∫ g, Φ (Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹)
      ∂(Measure.map (Induction.quotientInversion
        (Subgroup.center (GeneralLinear n F))) νZ)) ∂ν := by
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have hZc : IsClosed (Subgroup.center (GeneralLinear n F) : Set (GeneralLinear n F)) :=
    isClosed_center
  have : LocallyCompactSpace (Subgroup.center (GeneralLinear n F)) := hZc.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center (GeneralLinear n F)) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨hint, heq⟩ := integral_eq_integral_centralQuotient_out μ μZ νZ hνZ Ψ hΨm hΨ
  have hfun : (fun q : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) =>
      ∫ z, Ψ (z.val * Quotient.out q) ∂μZ) = fun q => Φ (Quotient.out q) :=
    funext fun q => hΦ _
  rw [hfun] at hint heq
  obtain ⟨-, hI, hEq⟩ := hW (fun q => Φ (Quotient.out q)) hint.integrableOn
  have hconj : ∀ g x : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F),
      Φ (Quotient.out (g * x * g⁻¹)) =
        Φ (Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹) :=
    fun g x => conj_out_eq_of_center_invariant Φ hΦZ g x
  simp only [hconj] at hI hEq
  refine ⟨hI, ?_⟩
  rw [heq, ← hEq]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => ?_).symm
  rw [← hΦ]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun z => hΨE _ fun h => hq ?_)
  refine ⟨z.val * Quotient.out q, h, ?_⟩
  rw [← Subgroup.mem_center_iff.mp z.property (Quotient.out q),
    QuotientGroup.mk_mul_of_mem _ z.property]
  exact QuotientGroup.out_eq' q

/-- **A character-type function against a test function.** In the setting of
`integral_eq_integral_weyl_of_center_average`, assume moreover that `ν` is carried by the image
`E'` of the regular elliptic set. Let `Θ` be measurable and locally integrable, with
`Θ(z y) = χ(z) Θ(y)` and `Θ(a y a⁻¹) = Θ(y)` at every regular elliptic `y`, and let `φ` be
continuous with compact support. Then `x ↦ Θ(out x) Λ_φ(out x)` is `ν`-integrable and
`∫_G φ · 1_E Θ dμ = ∫ Θ(out x) Λ_φ(out x) dν(x)`, where `Λ_φ = centralOrbitalAverage χ μZ μ̄ φ`
and `E` is the regular elliptic set. -/
theorem integral_mul_indicator_eq_integral_weyl [CharZero F]
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    [μZ.IsMulRightInvariant]
    (νZ : Measure (LeftQuotient (Subgroup.center (GeneralLinear n F))))
    (hνZ : IsCompatible (Subgroup.center (GeneralLinear n F)) μ μZ νZ)
    [(Measure.map (Induction.quotientInversion
      (Subgroup.center (GeneralLinear n F))) νZ).IsInvInvariant]
    (ν : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
    (hW : EllipticWeylIntegrationFor (Measure.map (Induction.quotientInversion
      (Subgroup.center (GeneralLinear n F))) νZ) ν)
    (hνE : ν (QuotientGroup.mk '' {g : GeneralLinear n F | IsRegularElliptic g})ᶜ = 0)
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ)
    (Θ : GeneralLinear n F → ℂ) (hΘli : LocallyIntegrable Θ μ) (hΘm : Measurable Θ)
    (hΘZ : ∀ (z : Subgroup.center (GeneralLinear n F)) (y : GeneralLinear n F),
      IsRegularElliptic y → Θ (z.val * y) = (χ z : ℂ) * Θ y)
    (hΘc : ∀ a y : GeneralLinear n F, IsRegularElliptic y → Θ (a * y * a⁻¹) = Θ y)
    (φ : GeneralLinear n F → ℂ) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x => Θ (Quotient.out x) * centralOrbitalAverage χ μZ
      (Measure.map (Induction.quotientInversion
        (Subgroup.center (GeneralLinear n F))) νZ) φ (Quotient.out x)) ν ∧
    ∫ y, φ y * {g : GeneralLinear n F | IsRegularElliptic g}.indicator Θ y ∂μ =
      ∫ x, Θ (Quotient.out x) * centralOrbitalAverage χ μZ
        (Measure.map (Induction.quotientInversion
          (Subgroup.center (GeneralLinear n F))) νZ) φ (Quotient.out x) ∂ν := by
  classical
  let E : Set (GeneralLinear n F) := {g | IsRegularElliptic g}
  have hEm : MeasurableSet E := (isOpen_regularElliptic (F := F) n).measurableSet
  let Ψ : GeneralLinear n F → ℂ := fun y => φ y * E.indicator Θ y
  let Φ : GeneralLinear n F → ℂ := fun y => E.indicator Θ y * centralTwist χ μZ φ y
  have hΨm : StronglyMeasurable Ψ :=
    (hφ.measurable.mul (hΘm.indicator hEm)).stronglyMeasurable
  have hΨ : Integrable Ψ μ :=
    (hΘli.indicator hEm).integrable_smul_left_of_hasCompactSupport hφ hφc
  have hΨE : ∀ y, ¬ IsRegularElliptic y → Ψ y = 0 := fun y hy => by
    simp only [Ψ, Set.indicator_of_notMem (show y ∉ E from hy), mul_zero]
  have hΦ : ∀ y, ∫ z, Ψ (z.val * y) ∂μZ = Φ y := by
    intro y
    by_cases hy : IsRegularElliptic y
    · have hpt : ∀ z : Subgroup.center (GeneralLinear n F),
          Ψ (z.val * y) = Θ y * ((χ z : ℂ) * φ (z.val * y)) := by
        intro z
        have hzy : z.val * y ∈ E := (isRegularElliptic_center_mul_iff z y).2 hy
        simp only [Ψ, Set.indicator_of_mem hzy, hΘZ z y hy]
        ring
      simp only [hpt, integral_const_mul, Φ, Set.indicator_of_mem (show y ∈ E from hy)]
      rfl
    · have hpt : ∀ z : Subgroup.center (GeneralLinear n F), Ψ (z.val * y) = 0 :=
        fun z => hΨE _ fun h => hy ((isRegularElliptic_center_mul_iff z y).1 h)
      simp only [hpt, integral_zero, Φ, Set.indicator_of_notMem (show y ∉ E from hy), zero_mul]
  have hΦZ : ∀ (w : Subgroup.center (GeneralLinear n F)) (y : GeneralLinear n F),
      Φ (y * w.val) = Φ y := by
    intro w y
    rw [Subgroup.mem_center_iff.mp w.property y]
    by_cases hy : IsRegularElliptic y
    · have hwy : w.val * y ∈ E := (isRegularElliptic_center_mul_iff w y).2 hy
      simp only [Φ, Set.indicator_of_mem hwy, Set.indicator_of_mem (show y ∈ E from hy),
        hΘZ w y hy, centralTwist_center_mul]
      rw [mul_mul_mul_comm, mul_inv_cancel₀ (χ w).ne_zero, one_mul]
    · have hwy : w.val * y ∉ E := fun h => hy ((isRegularElliptic_center_mul_iff w y).1 h)
      simp only [Φ, Set.indicator_of_notMem hwy, Set.indicator_of_notMem (show y ∉ E from hy),
        zero_mul]
  obtain ⟨hI, hEq⟩ :=
    integral_eq_integral_weyl_of_center_average μ μZ νZ hνZ ν hW Ψ Φ hΨm hΨ hΨE hΦ hΦZ
  have hae : (fun x => ∫ g, Φ (Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹)
      ∂(Measure.map (Induction.quotientInversion
        (Subgroup.center (GeneralLinear n F))) νZ)) =ᵐ[ν]
      fun x => Θ (Quotient.out x) * centralOrbitalAverage χ μZ
        (Measure.map (Induction.quotientInversion
          (Subgroup.center (GeneralLinear n F))) νZ) φ (Quotient.out x) := by
    have hmem : ∀ᵐ x ∂ν, x ∈ QuotientGroup.mk '' {g : GeneralLinear n F | IsRegularElliptic g} :=
      measure_eq_zero_iff_ae_notMem.mp hνE |>.mono fun x hx => by simpa using hx
    filter_upwards [hmem] with x hx
    have hxE := isRegularElliptic_out_of_mem hx
    have hpt : ∀ g : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F),
        Φ (Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹) =
          Θ (Quotient.out x) *
            centralTwist χ μZ φ (Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹) := by
      intro g
      have hc : Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹ ∈ E :=
        (isRegularElliptic_mul_conj_inv_iff _ _).2 hxE
      simp only [Φ, Set.indicator_of_mem hc, hΘc _ _ hxE]
    simp only [hpt, integral_const_mul]
    rfl
  refine ⟨hI.congr hae, ?_⟩
  change ∫ y, Ψ y ∂μ = _
  rw [hEq]
  exact integral_congr_ae hae

/-- **A central-character-type function against a function supported in the regular elliptic
set.** In the setting of `integral_eq_integral_weyl_of_center_average`, let `χ` be unitary, let
`Λ` satisfy `Λ(z y) = χ(z)⁻¹ Λ(y)` and `Λ(a y a⁻¹) = Λ(y)` for all `z ∈ Z` and `a, y ∈ G`, and let
`h` vanish off the regular elliptic set with `h · conj Λ` strongly measurable and integrable.
Then `x ↦ Λ_h(out x) conj Λ(out x)` is `ν`-integrable and
`∫_G h · conj Λ dμ = ∫ Λ_h(out x) conj Λ(out x) dν(x)`, where
`Λ_h = centralOrbitalAverage χ μZ μ̄ h`. -/
theorem integral_mul_star_eq_integral_weyl
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    [BorelSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
    (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
    [μZ.IsMulRightInvariant]
    (νZ : Measure (LeftQuotient (Subgroup.center (GeneralLinear n F))))
    (hνZ : IsCompatible (Subgroup.center (GeneralLinear n F)) μ μZ νZ)
    [(Measure.map (Induction.quotientInversion
      (Subgroup.center (GeneralLinear n F))) νZ).IsInvInvariant]
    (ν : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)))
    (hW : EllipticWeylIntegrationFor (Measure.map (Induction.quotientInversion
      (Subgroup.center (GeneralLinear n F))) νZ) ν)
    (χ : Subgroup.center (GeneralLinear n F) →* ℂˣ) (hχ : ∀ z, ‖(χ z : ℂ)‖ = 1)
    (Λ : GeneralLinear n F → ℂ)
    (hΛZ : ∀ (z : Subgroup.center (GeneralLinear n F)) (y : GeneralLinear n F),
      Λ (z.val * y) = (χ z : ℂ)⁻¹ * Λ y)
    (hΛc : ∀ a y : GeneralLinear n F, Λ (a * y * a⁻¹) = Λ y)
    (h : GeneralLinear n F → ℂ) (hhE : ∀ y, ¬ IsRegularElliptic y → h y = 0)
    (hΨm : StronglyMeasurable fun y => h y * star (Λ y))
    (hΨ : Integrable (fun y => h y * star (Λ y)) μ) :
    Integrable (fun x => centralOrbitalAverage χ μZ
      (Measure.map (Induction.quotientInversion
        (Subgroup.center (GeneralLinear n F))) νZ) h (Quotient.out x) *
          star (Λ (Quotient.out x))) ν ∧
    ∫ y, h y * star (Λ y) ∂μ =
      ∫ x, centralOrbitalAverage χ μZ
        (Measure.map (Induction.quotientInversion
          (Subgroup.center (GeneralLinear n F))) νZ) h (Quotient.out x) *
            star (Λ (Quotient.out x)) ∂ν := by
  let Φ : GeneralLinear n F → ℂ := fun y => centralTwist χ μZ h y * star (Λ y)
  have hΨE : ∀ y, ¬ IsRegularElliptic y → h y * star (Λ y) = 0 := fun y hy => by
    rw [hhE y hy, zero_mul]
  have hΦ : ∀ y, ∫ z, h (z.val * y) * star (Λ (z.val * y)) ∂μZ = Φ y := by
    intro y
    have hpt : ∀ z : Subgroup.center (GeneralLinear n F),
        h (z.val * y) * star (Λ (z.val * y)) = ((χ z : ℂ) * h (z.val * y)) * star (Λ y) := by
      intro z
      rw [hΛZ, star_mul', star_inv_of_norm_eq_one (hχ z)]
      ring
    simp only [hpt, integral_mul_const, Φ]
    rfl
  have hΦZ : ∀ (w : Subgroup.center (GeneralLinear n F)) (y : GeneralLinear n F),
      Φ (y * w.val) = Φ y := by
    intro w y
    rw [Subgroup.mem_center_iff.mp w.property y]
    simp only [Φ, centralTwist_center_mul, hΛZ, star_mul', star_inv_of_norm_eq_one (hχ w)]
    rw [mul_mul_mul_comm, inv_mul_cancel₀ (χ w).ne_zero, one_mul]
  obtain ⟨hI, hEq⟩ := integral_eq_integral_weyl_of_center_average μ μZ νZ hνZ ν hW
    (fun y => h y * star (Λ y)) Φ hΨm hΨ hΨE hΦ hΦZ
  have hfun : (fun x : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) =>
      ∫ g, Φ (Quotient.out g * Quotient.out x * (Quotient.out g)⁻¹)
      ∂(Measure.map (Induction.quotientInversion
        (Subgroup.center (GeneralLinear n F))) νZ)) =
      fun x : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) =>
        centralOrbitalAverage χ μZ
        (Measure.map (Induction.quotientInversion
          (Subgroup.center (GeneralLinear n F))) νZ) h (Quotient.out x) *
            star (Λ (Quotient.out x)) := by
    funext x
    simp only [Φ, hΛc, integral_mul_const]
    rfl
  have hae := Eventually.of_forall (f := ae ν) fun x => congrFun hfun x
  exact ⟨hI.congr hae, hEq.trans (integral_congr_ae hae)⟩

end Unfolding

section PseudoCoefficient

open scoped Classical in
/-- **Central orbital averages of a pseudo-coefficient.** Assume elliptic character
orthogonality (through `EllipticOrbitalCoefficientStatement` and
`EllipticCoefficientTraceStatement`), the local constancy of orbital integrals modulo the centre
and the expansion of elliptic orbital integrals in discrete series characters. Let `F` be a
nonarchimedean local field of characteristic zero and `0 < n`. Let `μ`, `μZ`
be Haar measures on `G = GL_n(F)` and its centre `Z` (with `μZ` right invariant) and `νZ` a
compatible measure on `Z \ G`, with image `μ̄` on `G / Z`. Let `π` be an irreducible admissible
square-integrable representation of `G` with central character `χ`, and `f` a pseudo-coefficient
of `π` relative to `μ` whose orbital integrals vanish at the regular semisimple non-elliptic
elements. Then at every regular elliptic `γ`, `centralOrbitalAverage χ μZ μ̄ f γ = conj θ` for
every value `θ` of the character of `π` at `γ`. -/
theorem centralOrbitalAverage_eq_star_of_isPseudoCoefficient
    (hE : EllipticOrbitalCoefficientStatement.{u, uV})
    (hS : EllipticCoefficientTraceStatement.{u, uV})
    (hLC : EllipticHeckeOrbitalLocalConstancyStatement.{u})
    (hCOMP : EllipticSupportedOrbitalCharacterExpansionStatement.{u, uV})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) (hn : 0 < n) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
      [μZ.IsMulRightInvariant]
      (νZ : Measure (LeftQuotient (Subgroup.center (GeneralLinear n F)))),
      IsCompatible (Subgroup.center (GeneralLinear n F)) μ μZ νZ →
      ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π),
        π.IsIrreducible → IsSquareIntegrable π →
        ∀ χ : Subgroup.center (GeneralLinear n F) →* ℂˣ, HasCentralCharacterRep π χ →
        ∀ f : SchwartzBruhat (GeneralLinear n F), IsPseudoCoefficient μ χ π hπ f →
          OrbitalIntegralsVanishOffElliptic μ (f : GeneralLinear n F → ℂ) →
          ∀ γ : GeneralLinear n F, IsRegularElliptic γ →
            ∀ θ : ℂ, HasCharacterValue π hπ γ θ →
              centralOrbitalAverage χ μZ (Measure.map (Induction.quotientInversion
                (Subgroup.center (GeneralLinear n F))) νZ) f γ = star θ := by
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  intro μ _ μZ _ _ νZ hνZ V _ _ π hπ hirr hsq χ hχπ f hf hfE γ hγ θ hθ
  set μQ := Measure.map (Induction.quotientInversion (Subgroup.center (GeneralLinear n F))) νZ
    with hμQ
  have : μQ.IsHaarMeasure := hνZ.isHaarMeasure_map_quotientInversion
  have : μQ.IsInvInvariant := centralQuotient_isInvInvariant F n μQ
  have : μQ.IsMulRightInvariant := by
    have h : μQ.inv.IsMulRightInvariant := inferInstance
    rwa [Measure.inv_eq_self] at h
  set Λf := centralOrbitalAverage χ μZ μQ (f : GeneralLinear n F → ℂ) with hΛf
  let E : Set (GeneralLinear n F) := {g | IsRegularElliptic g}
  obtain ⟨hχu, hχker⟩ := centralCharacter_unitary_of_isSquareIntegrable F n π hirr hsq χ hχπ
  have hχc := continuous_centralCharacter_of_isOpen_ker χ hχker
  -- the elliptic Weyl measure
  obtain ⟨ν, hνE, hνW⟩ := ellipticWeylIntegration F n hn
  have hW : EllipticWeylIntegrationFor μQ ν := fun Φ hΦ => hνW μQ Φ hΦ
  have hmem : ∀ᵐ x ∂ν, x ∈ QuotientGroup.mk '' {g : GeneralLinear n F | IsRegularElliptic g} :=
    measure_eq_zero_iff_ae_notMem.mp hνE |>.mono fun x hx => by simpa using hx
  -- the character function of `π`
  obtain ⟨Θπ, hΘπ, hlocπ, hΘπm⟩ := exists_measurable_characterFunction F n π hπ hirr
  have hθπ : θ = Θπ γ := hθ.unique (hΘπ.hasCharacterValue (hlocπ γ hγ.isRegularSemisimple))
  -- a compact open neighbourhood `W` of `γ` on which `Θπ` and `Λf` are constant
  have hΛloc := eventually_centralOrbitalAverage_eq F n hLC hn χ hχc μZ μQ f γ hγ
  have hEnhds : ∀ᶠ x in nhds γ, IsRegularElliptic x := (isOpen_regularElliptic F n).mem_nhds hγ
  obtain ⟨t, ht, hto, hγt⟩ := eventually_nhds_iff.1
    (((hlocπ γ hγ.isRegularSemisimple).and hΛloc).and hEnhds)
  obtain ⟨W, hWc, hWo, hγW, hWt⟩ := exists_isCompact_isClopen_subset hto hγt
  let h := Hecke.TestFunction.characteristic hWo hWc
  have hh : ∀ y, h y = W.indicator (fun _ => (1 : ℂ)) y := fun y => rfl
  have hsupp : Function.support (h : GeneralLinear n F → ℂ) ⊆ {g | IsRegularElliptic g} := by
    rw [Hecke.TestFunction.support_characteristic hWo hWc]
    exact fun y hy => (ht y (hWt hy)).2
  have hhE : ∀ y, ¬ IsRegularElliptic y → h y = 0 := fun y hy =>
    Function.notMem_support.1 fun h' => hy (hsupp h')
  have hint : ∫ y, h y ∂μ = ((μ W).toReal : ℂ) := by
    change ∫ y, W.indicator (fun _ => (1 : ℂ)) y ∂μ = _
    rw [integral_indicator_const _ hWo.isClosed.measurableSet, Measure.real]
    simp
  have hpos : ∫ y, h y ∂μ ≠ 0 := by
    rw [hint]
    have h0 : 0 < μ W := hWo.isOpen.measure_pos μ ⟨γ, hγW⟩
    exact Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos h0.ne' hWc.measure_lt_top.ne).ne'
  -- the expansion of the orbital integrals of `h` in discrete series characters
  obtain ⟨k, Vρ, _, _, ρ, hρ, a, hirrρ, hccρ, hexp⟩ := hCOMP F n hn χ hχu μZ μQ h hsupp
  have hΘex : ∀ i, ∃ Θ : GeneralLinear n F → ℂ,
      IsCharacterFunction (ρ i) (hρ i).isAdmissible Θ ∧
        (∀ g : GeneralLinear n F, IsRegularSemisimple g → ∀ᶠ x in nhds g, Θ x = Θ g) ∧
        Measurable Θ :=
    fun i => exists_measurable_characterFunction F n (ρ i) (hρ i).isAdmissible (hirrρ i)
  choose Θ hΘ hlocΘ hΘm using hΘex
  let Θπ' : {g : GeneralLinear n F // IsRegularElliptic g} → ℂ := fun g => Θπ g.val
  have hΘπ' : ∀ g : {g : GeneralLinear n F // IsRegularElliptic g},
      HasCharacterValue π hsq.isAdmissible g.val (Θπ' g) :=
    fun g => hΘπ.hasCharacterValue (hlocπ g.val g.property.isRegularSemisimple)
  let Θ' : ∀ i, {g : GeneralLinear n F // IsRegularElliptic g} → ℂ := fun i g => Θ i g.val
  have hΘ' : ∀ i, ∀ g : {g : GeneralLinear n F // IsRegularElliptic g},
      HasCharacterValue (ρ i) (hρ i).isAdmissible g.val (Θ' i g) :=
    fun i g => (hΘ i).hasCharacterValue (hlocΘ i g.val g.property.isRegularSemisimple)
  have hexpx : ∀ x : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F),
      x ∈ QuotientGroup.mk '' {g : GeneralLinear n F | IsRegularElliptic g} →
        centralOrbitalAverage χ μZ μQ h (Quotient.out x) =
          ∑ i, a i * star (Θ i (Quotient.out x)) := fun x hx =>
    hexp (Quotient.out x) (isRegularElliptic_out_of_mem hx) (fun i => Θ i (Quotient.out x))
      (fun i => hΘ' i ⟨_, isRegularElliptic_out_of_mem hx⟩)
  -- elliptic character orthogonality
  let cπ : UnitaryCentralCharacter π := ⟨χ, hχker, hχu, hχπ⟩
  let cρ : ∀ i, UnitaryCentralCharacter (ρ i) := fun i => ⟨χ, hχker, hχu, hccρ i⟩
  have horth : ∀ i,
      Integrable (ellipticCharacterProduct cπ (cρ i) rfl Θπ' (Θ' i) hΘπ' (hΘ' i)) ν ∧
        ∫ q, ellipticCharacterProduct cπ (cρ i) rfl Θπ' (Θ' i) hΘπ' (hΘ' i) q ∂ν =
          if Nonempty (π.Equiv (ρ i)) then 1 else 0 := fun i =>
    ellipticCharacterProduct_orthogonality_of_weyl hE hS F n hn μQ ν hW π (ρ i) hsq (hρ i) hirr
      (hirrρ i) cπ (cρ i) rfl Θπ' (Θ' i) hΘπ' (hΘ' i)
  -- (I) `Θπ(γ) ∫ h = ∑ a_i [π ≅ ρ_i]`
  obtain ⟨-, hEq1⟩ := integral_mul_indicator_eq_integral_weyl μ μZ νZ hνZ ν hW hνE χ Θπ
    (hΘπ μ).1 hΘπm (characterFunction_center_mul_of_isRegularElliptic F n π hπ χ hχπ Θπ hΘπ hlocπ)
    (fun a y hy => characterFunction_conj_of_isRegularSemisimple F n π hπ Θπ hΘπ hlocπ a y
      hy.isRegularSemisimple ((isRegularElliptic_mul_conj_inv_iff a y).2 hy).isRegularSemisimple)
    h h.continuous h.hasCompactSupport
  have hA : Θπ γ * ∫ y, h y ∂μ = ∑ i, a i * (if Nonempty (π.Equiv (ρ i)) then 1 else 0) := by
    have hL : ∫ y, h y * E.indicator Θπ y ∂μ = Θπ γ * ∫ y, h y ∂μ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      by_cases hy : y ∈ W
      · have hyt := ht y (hWt hy)
        simp only [hh, Set.indicator_of_mem hy, Set.indicator_of_mem (show y ∈ E from hyt.2),
          hyt.1.1]
        ring
      · simp only [hh, Set.indicator_of_notMem hy, zero_mul, mul_zero]
    have hae : (fun x => Θπ (Quotient.out x) * centralOrbitalAverage χ μZ μQ h (Quotient.out x))
        =ᵐ[ν] fun x =>
          ∑ i, a i * ellipticCharacterProduct cπ (cρ i) rfl Θπ' (Θ' i) hΘπ' (hΘ' i) x := by
      filter_upwards [hmem] with x hx
      have hxE := isRegularElliptic_out_of_mem hx
      have hp : ∀ i, ellipticCharacterProduct cπ (cρ i) rfl Θπ' (Θ' i) hΘπ' (hΘ' i) x =
          Θπ (Quotient.out x) * star (Θ i (Quotient.out x)) := by
        intro i
        conv_lhs => rw [← QuotientGroup.out_eq' x]
        rw [ellipticCharacterProduct_mk, dite_eq_left_of_eq_true (eq_true hxE)]
      simp only [hp]
      rw [hexpx x hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [← hL]
    change ∫ y, h y * E.indicator Θπ y ∂μ = _
    rw [hEq1, integral_congr_ae hae,
      integral_finsetSum _ fun i _ => (horth i).1.const_mul (a i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, (horth i).2]
  -- (III) `∫ Θ_i(out x) Λf(out x) dν = [ρ_i ≅ π]`
  have hIII : ∀ i,
      Integrable (fun x : GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F) =>
        Θ i (Quotient.out x) * Λf (Quotient.out x)) ν ∧
        ∫ x, Θ i (Quotient.out x) * Λf (Quotient.out x) ∂ν =
          if Nonempty ((ρ i).Equiv π) then 1 else 0 := by
    intro i
    obtain ⟨hI3, hEq3⟩ := integral_mul_indicator_eq_integral_weyl μ μZ νZ hνZ ν hW hνE χ (Θ i)
      (hΘ i μ).1 (hΘm i)
      (characterFunction_center_mul_of_isRegularElliptic F n (ρ i) (hρ i).isAdmissible χ (hccρ i)
        (Θ i) (hΘ i) (hlocΘ i))
      (fun a y hy => characterFunction_conj_of_isRegularSemisimple F n (ρ i) (hρ i).isAdmissible
        (Θ i) (hΘ i) (hlocΘ i) a y hy.isRegularSemisimple
        ((isRegularElliptic_mul_conj_inv_iff a y).2 hy).isRegularSemisimple)
      f f.continuous f.hasCompactSupport
    refine ⟨hI3, ?_⟩
    rw [← hEq3, ← distribution_eq_integral_regularElliptic_indicator F n μ (ρ i)
      (hρ i).isAdmissible (Θ i) (hΘ i) (hlocΘ i) f hfE]
    split_ifs with hiso
    · obtain ⟨e⟩ := hiso
      rw [Character.distribution_eq_of_equiv μ (hρ i).isAdmissible hπ e]
      exact hf.2.1
    · exact hf.2.2 (Vρ i) (ρ i) (hρ i).isAdmissible (hirrρ i)
        (isTemperedRep_of_isSquareIntegrable (hρ i)) (hccρ i) (not_nonempty_iff.mp hiso)
  -- (II) `conj Λf(γ) ∫ h = ∑ a_i [ρ_i ≅ π]`
  have hptII : ∀ y, h y * star (Λf y) = star (Λf γ) * h y := by
    intro y
    by_cases hy : y ∈ W
    · have hyΛ : Λf y = Λf γ := (ht y (hWt hy)).1.2
      rw [hyΛ, mul_comm]
    · simp only [hh, Set.indicator_of_notMem hy, zero_mul, mul_zero]
  have hfunII : (fun y => h y * star (Λf y)) = fun y => star (Λf γ) * h y := funext hptII
  have hhint : Integrable (h : GeneralLinear n F → ℂ) μ :=
    h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport
  obtain ⟨-, hEq2⟩ := integral_mul_star_eq_integral_weyl μ μZ νZ hνZ ν hW χ hχu Λf
    (fun z y => centralOrbitalAverage_center_mul χ μZ μQ f z y)
    (fun a y => centralOrbitalAverage_conj χ μZ μQ f a y) h hhE
    (by rw [hfunII]; exact (continuous_const.mul h.continuous).stronglyMeasurable)
    (by rw [hfunII]; exact hhint.const_mul _)
  have hB : star (Λf γ) * ∫ y, h y ∂μ =
      ∑ i, a i * (if Nonempty ((ρ i).Equiv π) then 1 else 0) := by
    have hae : (fun x => centralOrbitalAverage χ μZ μQ h (Quotient.out x) *
        star (Λf (Quotient.out x))) =ᵐ[ν]
        fun x => star (∑ i, star (a i) * (Θ i (Quotient.out x) * Λf (Quotient.out x))) := by
      filter_upwards [hmem] with x hx
      rw [hexpx x hx, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', star_mul', star_star]
      ring
    have hconj : ∫ x, star (∑ i, star (a i) * (Θ i (Quotient.out x) * Λf (Quotient.out x))) ∂ν =
        star (∫ x, ∑ i, star (a i) * (Θ i (Quotient.out x) * Λf (Quotient.out x)) ∂ν) :=
      integral_conj
    calc star (Λf γ) * ∫ y, h y ∂μ = ∫ y, h y * star (Λf y) ∂μ := by
          rw [← integral_const_mul]
          exact integral_congr_ae (Eventually.of_forall fun y => (hptII y).symm)
      _ = _ := hEq2
      _ = _ := by
          rw [integral_congr_ae hae, hconj,
            integral_finsetSum _ fun i _ => (hIII i).1.const_mul (star (a i)), star_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, (hIII i).2, star_mul', star_star]
          split_ifs <;> simp
  -- conclusion
  have hsum : ∑ i, a i * (if Nonempty (π.Equiv (ρ i)) then (1 : ℂ) else 0) =
      ∑ i, a i * (if Nonempty ((ρ i).Equiv π) then (1 : ℂ) else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : Nonempty (π.Equiv (ρ i))
    · obtain ⟨e⟩ := hi
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨e⟩), ite_eq_left_of_eq_true _ _ (eq_true ⟨e.symm⟩)]
    · have hi' : ¬ Nonempty ((ρ i).Equiv π) := fun ⟨e⟩ => hi ⟨e.symm⟩
      rw [ite_eq_right_of_eq_false _ _ (eq_false hi), ite_eq_right_of_eq_false _ _ (eq_false hi')]
  have hkey : Θπ γ = star (Λf γ) := mul_right_cancel₀ hpos (hA.trans (hsum.trans hB.symm))
  rw [hθπ, hkey, star_star]

end PseudoCoefficient

end Langlands.BaseChange
