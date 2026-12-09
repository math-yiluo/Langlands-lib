import Langlands.Shimura.Unitary.PadicTwistedChartCoset
import Langlands.TraceFormula.UnitTwistedOrbitalCoset
import Langlands.Global.AdelicSpaceLevelTopologyProof
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.IntegralFiniteAdeles

/-!
# The unit twisted orbital integral on `∏_{w ∣ p} GL_n(K_w)` at an unramified prime

Let `c` be an unramified chart of a central simple unitary datum at a rational prime `p`
unramified in `K`, `θ = chartTwist c` the twist `x ↦ ρ(x)⁻¹` of `∏_{w ∣ p} GL_n(K_w)` by the
involution `ρ` in the charts, and `δ ∈ linearLevel = ∏_{w ∣ p} GL_n(O_w)` whose twisted norm
`δ θ(δ)` is integral regular at every place above `p`. Then the twisted orbital integral at `δ`
of the indicator of `linearLevel` is `μ_G(linearLevel) / μ_C(C ∩ linearLevel)`, `C` the twisted
centralizer of `δ`, for any compatible choice of Haar measures
(`twistedOrbitalIntegral_linearLevel_of_isIntegralTwistedRegular`).

On the way: a ring map between completions of a number field at finite places that maps
integers to integers is continuous; `∏_{w ∣ p} GL_n(K_w)` is locally compact and second
countable (scoped instances); `linearLevel` is compact and open; and `θ` is continuous and
preserves `linearLevel`. See `LinearLevelUnitTwistedOrbital.md`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology Filter
open MeasureTheory MeasureTheory.Measure
open scoped NumberField ENNReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified

/-- A ring map `K_{w'} → K_w` between completions of a number field at finite places that maps
`O_{w'}` into `O_w` is continuous, given a nonzero natural number `m` in the prime `w`. -/
theorem continuous_of_map_adicCompletionIntegers {F : Type*} [Field F] [NumberField F]
    {w w' : HeightOneSpectrum (𝓞 F)} (f : w'.adicCompletion F →+* w.adicCompletion F)
    (hf : ∀ x ∈ w'.adicCompletionIntegers F, f x ∈ w.adicCompletionIntegers F)
    {m : ℕ} (hm : (m : 𝓞 F) ∈ w.asIdeal) (hm0 : m ≠ 0) : Continuous f := by
  have hv : (Valued.v (m : w.adicCompletion F) : WithZero (Multiplicative ℤ)) < 1 := by
    have h : (m : w.adicCompletion F) =
        algebraMap F (w.adicCompletion F) (algebraMap (𝓞 F) F (m : 𝓞 F)) := by
      simp only [map_natCast]
    rw [h, HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      Algebra.algebraMap_self, RingHom.id_apply, valuedAdicCompletion_eq_valuation',
      valuation_of_algebraMap]
    exact (intValuation_lt_one_iff_mem w _).2 hm
  have hne : (m : w'.adicCompletion F) ≠ 0 := by
    rw [← map_natCast (algebraMap F (w'.adicCompletion F))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hm0)
  refine continuous_of_continuousAt_zero f ?_
  rw [ContinuousAt, map_zero]
  intro U hU
  obtain ⟨γ, hγ⟩ := Valued.mem_nhds_zero.1 hU
  have hg0 : MonoidWithZeroHom.ValueGroup₀.embedding γ.1 ≠ 0 := fun h =>
    γ.ne_zero (MonoidWithZeroHom.ValueGroup₀.embedding_injective (h.trans (map_zero _).symm))
  obtain ⟨k, hk⟩ := exists_pow_lt₀ hv (Units.mk0 _ hg0)
  have hopen : IsOpen ((fun x => ((m : w'.adicCompletion F) ^ k)⁻¹ * x) ⁻¹'
      (w'.adicCompletionIntegers F : Set (w'.adicCompletion F))) :=
    (Valued.isOpen_valuationSubring _).preimage (continuous_const.mul continuous_id)
  refine Filter.mem_map.2 (Filter.mem_of_superset
    (hopen.mem_nhds (x := (0 : w'.adicCompletion F)) (by simp)) fun x hx => hγ ?_)
  have hx' : Valued.v (f (((m : w'.adicCompletion F) ^ k)⁻¹ * x)) ≤ 1 := hf _ hx
  have hfx : f x = (m : w.adicCompletion F) ^ k * f (((m : w'.adicCompletion F) ^ k)⁻¹ * x) := by
    rw [map_mul, map_inv₀, map_pow, map_natCast, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ _),
      one_mul]
    rw [← map_natCast (algebraMap F (w.adicCompletion F))]
    exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hm0)
  rw [Set.mem_ofPred_eq, Valuation.restrict_lt_iff_lt_embedding, hfx, map_mul, map_pow]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' hx') hk

open Langlands.Global.AdelicFunctoriality

/-- The rational prime `p` lies in every prime of `𝓞 K` above `p`. -/
theorem natCast_mem_of_finitePlacesAbove {K : Type*} [Field K] [NumberField K] (p : ℕ)
    [Fact p.Prime] (w : FinitePlacesAbove K (rationalPrimePlace p)) :
    (p : 𝓞 K) ∈ w.1.asIdeal := by
  have := w.2
  rw [← map_natCast (algebraMap (𝓞 ℚ) (𝓞 K))]
  exact (Ideal.mem_of_liesOver w.1.asIdeal (rationalPrimePlace p).asIdeal (p : 𝓞 ℚ)).mp
    (natCast_mem_rationalPrimePlace p)

section Chart

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]

/-- The conjugations `K_{w̄} → K_w` of an unramified chart are continuous. -/
theorem UnramifiedChart.continuous_conj (c : UnramifiedChart σ (rationalPrimePlace p) n)
    (w : FinitePlacesAbove K (rationalPrimePlace p)) : Continuous (c.conj w) :=
  continuous_of_map_adicCompletionIntegers (c.conj w) (c.conj_integer w)
    (natCast_mem_of_finitePlacesAbove p w) (Fact.out : p.Prime).ne_zero

/-- The involution of an unramified chart is continuous on `∏_{w ∣ p} M_n(K_w)`. -/
theorem UnramifiedChart.continuous_transportedInvolution
    (c : UnramifiedChart σ (rationalPrimePlace p) n) :
    Continuous (transportedInvolution σ c.charts) := by
  have h : (transportedInvolution σ c.charts : MatrixProduct K (rationalPrimePlace p) n →
      MatrixProduct K (rationalPrimePlace p) n) = fun x w k l =>
        c.conj w (x (placeConj (E := E) (rationalPrimePlace p) w) (Fin.rev l) (Fin.rev k)) :=
    funext fun x => funext fun w => funext fun k => funext fun l => c.involution_eq x w k l
  rw [h]
  refine continuous_pi fun w => continuous_pi fun k => continuous_pi fun l => ?_
  exact (c.continuous_conj w).comp ((continuous_apply (Fin.rev k)).comp
    ((continuous_apply (Fin.rev l)).comp
      (continuous_apply (placeConj (E := E) (rationalPrimePlace p) w))))

end Chart

end Langlands.Shimura.KottwitzUnramified

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Global.AdelicFunctoriality
open KottwitzUnramified KottwitzUnramified.PadicCharts

section Topology

variable (K : Type) [Field K] [NumberField K] (n p : ℕ) [Fact p.Prime]

/-- `∏_{w ∣ p} M_n(K_w)` is locally compact. -/
theorem matrixProduct_locallyCompactSpace :
    LocallyCompactSpace (MatrixProduct K (rationalPrimePlace p) n) := by
  have (w : FinitePlacesAbove K (rationalPrimePlace p)) :
      LocallyCompactSpace (Matrix (Fin n) (Fin n) (w.1.adicCompletion K)) := by
    have := AdelicSpaceLevelTopologyProof.finiteCompletion_locallyCompactSpace K w.1
    exact inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → w.1.adicCompletion K))
  infer_instance

/-- `∏_{w ∣ p} M_n(K_w)` is second countable. -/
theorem matrixProduct_secondCountableTopology :
    SecondCountableTopology (MatrixProduct K (rationalPrimePlace p) n) := by
  have (w : FinitePlacesAbove K (rationalPrimePlace p)) :
      SecondCountableTopology (Matrix (Fin n) (Fin n) (w.1.adicCompletion K)) := by
    have := finiteCompletion_secondCountableTopology K w.1
    exact inferInstanceAs (SecondCountableTopology (Fin n → Fin n → w.1.adicCompletion K))
  infer_instance

/-- `∏_{w ∣ p} GL_n(K_w)` is locally compact. -/
scoped instance linearLocallyCompactSpace : LocallyCompactSpace (LinearPoints K n p) := by
  have := matrixProduct_locallyCompactSpace K n p
  infer_instance

/-- `∏_{w ∣ p} GL_n(K_w)` is second countable. -/
scoped instance linearSecondCountableTopology :
    SecondCountableTopology (LinearPoints K n p) := by
  have := matrixProduct_secondCountableTopology K n p
  have : SecondCountableTopology (MatrixProduct K (rationalPrimePlace p) n)ᵐᵒᵖ :=
    TopologicalSpace.secondCountableTopology_induced _ _ MulOpposite.unop
  exact TopologicalSpace.secondCountableTopology_induced _ _
    (Units.embedProduct (MatrixProduct K (rationalPrimePlace p) n))

/-- The integral matrices form an open subset of `∏_{w ∣ p} M_n(K_w)`. -/
theorem isOpen_integralMatrices :
    IsOpen (integralMatrices K (rationalPrimePlace p) n :
      Set (MatrixProduct K (rationalPrimePlace p) n)) := by
  have h : (integralMatrices K (rationalPrimePlace p) n :
      Set (MatrixProduct K (rationalPrimePlace p) n)) =
      Set.pi Set.univ fun w : FinitePlacesAbove K (rationalPrimePlace p) => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
        (w.1.adicCompletionIntegers K : Set (w.1.adicCompletion K)) := by
    ext x
    exact ⟨fun h w _ k _ l _ => h w k l, fun h w k l => h w trivial k trivial l trivial⟩
  rw [h]
  exact isOpen_set_pi Set.finite_univ fun w _ => isOpen_set_pi Set.finite_univ fun _ _ =>
    isOpen_set_pi Set.finite_univ fun _ _ => Valued.isOpen_valuationSubring _

/-- The integral matrices form a compact subset of `∏_{w ∣ p} M_n(K_w)`. -/
theorem isCompact_integralMatrices :
    IsCompact (integralMatrices K (rationalPrimePlace p) n :
      Set (MatrixProduct K (rationalPrimePlace p) n)) := by
  have h : (integralMatrices K (rationalPrimePlace p) n :
      Set (MatrixProduct K (rationalPrimePlace p) n)) =
      Set.pi Set.univ fun w : FinitePlacesAbove K (rationalPrimePlace p) => Set.pi Set.univ fun _ => Set.pi Set.univ fun _ =>
        (w.1.adicCompletionIntegers K : Set (w.1.adicCompletion K)) := by
    ext x
    exact ⟨fun h w _ k _ l _ => h w k l, fun h w k l => h w trivial k trivial l trivial⟩
  rw [h]
  exact isCompact_univ_pi fun w => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_adicCompletionIntegers K w.1

/-- `linearLevel = ∏_{w ∣ p} GL_n(O_w)` is open. -/
theorem linearLevel_isOpen : IsOpen (linearLevel K n p : Set (LinearPoints K n p)) :=
  Submonoid.isOpen_units (isOpen_integralMatrices K n p)

/-- `linearLevel = ∏_{w ∣ p} GL_n(O_w)` is compact. -/
theorem linearLevel_isCompact : IsCompact (linearLevel K n p : Set (LinearPoints K n p)) :=
  Submonoid.units_isCompact (isCompact_integralMatrices K n p)

end Topology

section Orbital

open Langlands.QuotientIntegration

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- The twist `θ = chartTwist c` of `∏_{w ∣ p} GL_n(K_w)` is continuous. -/
theorem continuous_chartTwist : Continuous (chartTwist c) := by
  have hρ : Continuous (padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts :
      MatrixProduct K (rationalPrimePlace p) n → MatrixProduct K (rationalPrimePlace p) n) := by
    have h : (padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts :
        MatrixProduct K (rationalPrimePlace p) n → MatrixProduct K (rationalPrimePlace p) n) =
        transportedInvolution D.toSecondKindInvolution c.charts :=
      funext fun X => by rw [padicMatrixInvolution_eq_transportedInvolution]
    rw [h]
    exact c.continuous_transportedInvolution
  have h : (chartTwist c : LinearPoints K n p → LinearPoints K n p) = fun x =>
      (padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts).inverseUnits x :=
    funext (chartTwist_eq_inverseUnits c)
  rw [h]
  exact Units.continuous_iff.2 ⟨hρ.comp Units.continuous_coe_inv, hρ.comp Units.continuous_val⟩

/-- The twist `θ = chartTwist c` preserves `linearLevel = ∏_{w ∣ p} GL_n(O_w)`. -/
theorem chartTwist_mem_linearLevel {x : LinearPoints K n p} (hx : x ∈ linearLevel K n p) :
    chartTwist c x ∈ linearLevel K n p := by
  rw [linearLevel_eq_integralMatrixUnits, integralMatrixUnits, mem_subalgebraUnits] at hx ⊢
  rw [chartTwist_eq_inverseUnits]
  exact ⟨padicMatrixInvolution_mem_integralMatrixOrder _ c hx.2,
    padicMatrixInvolution_mem_integralMatrixOrder _ c hx.1⟩

/-- The mass `μ_G(linearLevel) / μ_C(C ∩ linearLevel)` of the unit twisted orbital integral at
`δ ∈ ∏_{w ∣ p} GL_n(K_w)`, where `C` is the twisted centralizer of `δ` for `θ = chartTwist c`
and `C ∩ linearLevel` is the preimage of `linearLevel` in `C`. -/
def linearLevelUnitMass {δ : LinearPoints K n p}
    [MeasurableSpace (twistedCentralizer (chartTwist c) δ)]
    (μG : Measure (LinearPoints K n p)) (μC : Measure (twistedCentralizer (chartTwist c) δ)) :
    ℝ≥0∞ :=
  μG (linearLevel K n p : Set (LinearPoints K n p)) /
    μC (Subtype.val ⁻¹' (linearLevel K n p : Set (LinearPoints K n p)))

/-- For Haar measures the unit mass is positive and finite: `linearLevel` is compact and open in
`∏_{w ∣ p} GL_n(K_w)`, and its preimage is compact and open in the closed subgroup `C`. -/
theorem linearLevelUnitMass_pos_lt_top {δ : LinearPoints K n p}
    [MeasurableSpace (twistedCentralizer (chartTwist c) δ)]
    [BorelSpace (twistedCentralizer (chartTwist c) δ)]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (chartTwist c) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (chartTwist c) δ))]
    (μG : Measure (LinearPoints K n p)) [IsHaarMeasure μG]
    (μC : Measure (twistedCentralizer (chartTwist c) δ)) [IsHaarMeasure μC] [μC.Regular]
    [IsMulRightInvariant μC] :
    0 < linearLevelUnitMass c μG μC ∧ linearLevelUnitMass c μG μC < ⊤ :=
  unitMass_pos_lt_top (chartTwist c) (continuous_chartTwist c) δ
    ⟨linearLevel K n p, linearLevel_isOpen K n p⟩ (linearLevel_isCompact K n p) μG μC

/-- **The unit twisted orbital integral at an unramified prime.** Let `K` be unramified at `p`,
`c` an unramified chart, `θ = chartTwist c`, and `δ ∈ linearLevel = ∏_{w ∣ p} GL_n(O_w)` whose
twisted norm `δ θ(δ)` is integral regular at every place above `p`. For Haar measures `μ_G` on
`∏_{w ∣ p} GL_n(K_w)` and `μ_C` on the twisted centralizer `C` of `δ`, and a compatible measure
`ν` on `C \ ∏_{w ∣ p} GL_n(K_w)`, the twisted orbital integral at `δ` of the indicator of
`linearLevel` is `linearLevelUnitMass c μG μC = μ_G(linearLevel) / μ_C(C ∩ linearLevel)`. -/
theorem twistedOrbitalIntegral_linearLevel_of_isIntegralTwistedRegular
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {δ : LinearPoints K n p} (hδ : IsIntegralTwistedRegular c δ)
    [MeasurableSpace (twistedCentralizer (chartTwist c) δ)]
    [BorelSpace (twistedCentralizer (chartTwist c) δ)]
    [MeasurableSpace (LeftQuotient (twistedCentralizer (chartTwist c) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (chartTwist c) δ))]
    (μG : Measure (LinearPoints K n p)) [IsHaarMeasure μG]
    (μC : Measure (twistedCentralizer (chartTwist c) δ)) [IsHaarMeasure μC] [μC.Regular]
    [IsMulRightInvariant μC]
    (ν : Measure (LeftQuotient (twistedCentralizer (chartTwist c) δ)))
    (hν : IsCompatible (twistedCentralizer (chartTwist c) δ) μG μC ν) :
    twistedOrbitalIntegral (chartTwist c) δ ν
        ((linearLevel K n p : Set (LinearPoints K n p)).indicator fun _ => (1 : ℂ)) =
      (((linearLevelUnitMass c μG μC).toReal : ℝ) : ℂ) :=
  twistedOrbitalIntegral_unit_of_coset (chartTwist c) (continuous_chartTwist c) δ
    ⟨linearLevel K n p, linearLevel_isOpen K n p⟩ (linearLevel_isCompact K n p)
    (fun _ hk => chartTwist_mem_linearLevel c hk) hδ.1 μG μC ν hν
    (isTwistedCosetCondition_chartTwist_linearLevel c hunr hδ)

end Orbital

end Langlands.Shimura.UnitaryFundamentalLemma
