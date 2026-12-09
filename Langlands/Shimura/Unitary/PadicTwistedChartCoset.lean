import Langlands.TraceFormula.TwistedSubalgebraCoset
import Langlands.Shimura.Unitary.PadicUnitaryChartCoset
import Langlands.Shimura.Unitary.UnitarySphericalFundamentalLemma

/-!
# The `p`-adic twisted coset condition in unramified charts

Let `M = ∏_{w | p} M_n(K_w)` carry the transported involution `ρ` and let `θ(x) = ρ(x)⁻¹` on
`Mˣ`. If `ρ` preserves `∏_w M_n(O_w)` and every conjugation-fixed place above `p` carries an
integral `a` with `a - ā` a unit, then for an integral unit `δ` whose twisted norm
`N(δ) = δ θ(δ)` is integral regular at every place above `p`, every `x ∈ Mˣ` with
`x⁻¹ δ θ(x)` an integral unit is `c k` with `c` in the twisted centralizer of `δ` and `k` an
integral unit (one inclusion, not an equality of sets;
`isTwistedCosetCondition_padicTwisted_integral`). In an unramified chart `c` of a central
simple unitary datum at a rational prime `p` unramified in `K`, the automorphism `chartTwist c`
of `∏_{w | p} GL_n(K_w)` is `θ` for `ρ = padicMatrixInvolution` in the charts of `c`, and
`linearLevel` is the group of integral units, so the same holds for `chartTwist c`,
`twistedNorm c` and `linearLevel` at every `δ` satisfying `IsIntegralTwistedRegular c`
(`isTwistedCosetCondition_chartTwist_linearLevel`). See `PadicTwistedChartCoset.md`.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open scoped NumberField TensorProduct

namespace Langlands.Shimura.KottwitzUnramified.PadicCharts

open Langlands.Global.AdelicFunctoriality Langlands.TraceFormula

variable {p : ℕ} [Fact p.Prime] {E K A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (σ : SecondKindInvolution E K A)
  (φ : PlaceCharts K A (rationalPrimePlace p) n)

local notation "v" => rationalPrimePlace p
local notation "M" => MatrixProduct K v n
local notation "Lw" w => adicCompletion K (Subtype.val w)
local notation "Ow" w => adicCompletionIntegers K (Subtype.val w)
local notation "Mw" w => Matrix (Fin n) (Fin n) (Lw w)
local notation "bar" => placeConj (E := E) v
local notation "ρ" => padicMatrixInvolution σ φ

/-- **The integral twisted coset condition in `p`-adic matrix charts.** Suppose the transported
involution `ρ` preserves the integral order and every conjugation-fixed place carries an
integral `a` with `a - ā` a unit. Then for an integral unit `δ` whose twisted norm
`δ ρ(δ)⁻¹` is integral regular at every place, every `x` with `x⁻¹ δ ρ(x)⁻¹` an integral unit
is `c k` with `c` in the twisted centralizer of `δ` and `k` an integral unit. -/
theorem isTwistedCosetCondition_padicTwisted_integral
    (hstable : ∀ X ∈ integralMatrixOrder p K n, ρ X ∈ integralMatrixOrder p K n)
    (hfixed : ∀ (w : FinitePlacesAbove K v) (hw : bar w = w),
      ∃ a ∈ Ow w, ∃ b ∈ Ow w, (a - completedConjTo w w hw a) * b = 1)
    {δ : Mˣ} (hδ : δ ∈ integralMatrixUnits p K n)
    (hN : IsIntegralRegular ((ρ).twistedNorm δ)) :
    IsTwistedCosetCondition ((ρ).inverseUnits : Mˣ →* Mˣ) δ
      (integralMatrixUnits p K n : Set Mˣ) := by
  have : Finite (IsLocalRing.ResidueField ℤ_[p]) :=
    Finite.of_equiv _ (PadicInt.residueField (p := p)).symm.toEquiv
  have : Module.Finite ℤ_[p] (integralMatrixOrder p K n) :=
    Module.Finite.iff_fg.mpr (integralMatrixOrder_fg p K n)
  obtain ⟨t, ht, s, hsO, hst⟩ := exists_scalar_sub_involution_unit (p := p) (K := K) hfixed
  let τ : M := fun w => algebraMap (Lw w) (Mw w) (t w)
  have hρτ : ρ τ = fun w => algebraMap (Lw w) (Mw w) (completedConj (E := E) w (t (bar w))) :=
    funext (padicMatrixInvolution_scalars σ φ t)
  have hατ : (ρ).twistLinear δ τ = ρ τ := by
    refine twistLinear_eq_apply_of_commute ?_
    change ((δ : Mˣ) : M) * ρ τ = ρ τ * ((δ : Mˣ) : M)
    rw [hρτ]
    funext w
    exact (Algebra.commutes _ _).symm
  have hscalar : ∀ u : ∀ w : FinitePlacesAbove K v, Lw w, (∀ w, u w ∈ Ow w) →
      (fun w => algebraMap (Lw w) (Mw w) (u w) : M) ∈ integralMatrixOrder p K n := by
    intro u hu
    rw [mem_integralMatrixOrder]
    intro w i j
    rw [Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact hu w
    · exact zero_mem _
  have hτ : τ ∈ subalgebraCentralizer (integralMatrixOrder p K n)
      ((((ρ).twistedNorm δ : Mˣ) : M)) := by
    rw [mem_subalgebraCentralizer]
    refine ⟨hscalar t ht, ?_⟩
    funext w
    exact (Algebra.commutes (t w) ((((ρ).twistedNorm δ : Mˣ) : M) w)).symm
  refine isTwistedCosetCondition_inverseUnits_subalgebraUnits (O := ℤ_[p]) hδ
    (isTwistedCosetCondition_integralMatrixUnits hN)
    (fun x _ y _ hx hy => commute_of_isIntegralRegular hN hx hy) hstable (RingEquiv.refl ℤ_[p])
    (fun a => ?_) hτ (hscalar s hsO) ?_ ?_
  · rw [RingEquiv.refl_apply, IsScalarTower.algebraMap_apply ℤ_[p] ℚ_[p] M,
      AlgebraInvolution.apply_algebraMap]
  · rw [hατ, hρτ]
    funext w
    simp only [τ, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul, hst w,
      map_one]
  · rw [hατ, hρτ]
    funext w
    simp only [τ, Pi.mul_apply, Pi.sub_apply, Pi.one_apply, ← map_sub, ← map_mul]
    rw [mul_comm, hst w, map_one]

/-- **The integral twisted coset condition in an unramified chart.** If `K` is unramified at `p`
and `c` is an unramified chart, then for an integral unit `δ` whose twisted norm is integral
regular at every place above `p`, every `x` with `x⁻¹ δ ρ(x)⁻¹` an integral unit is `c' k` with
`c'` in the twisted centralizer of `δ` and `k` an integral unit. -/
theorem isTwistedCosetCondition_padicTwisted_integral_of_unramifiedChart
    (c : UnramifiedChart σ v n) (hunr : IsUnramifiedAt v K)
    {δ : Mˣ} (hδ : δ ∈ integralMatrixUnits p K n)
    (hN : IsIntegralRegular ((padicMatrixInvolution σ c.charts).twistedNorm δ)) :
    IsTwistedCosetCondition ((padicMatrixInvolution σ c.charts).inverseUnits : Mˣ →* Mˣ) δ
      (integralMatrixUnits p K n : Set Mˣ) :=
  isTwistedCosetCondition_padicTwisted_integral σ c.charts
    (fun _ hX => padicMatrixInvolution_mem_integralMatrixOrder σ c hX)
    (hasFixedPlaceUnitDifference_of_isUnramifiedAt hunr) hδ hN

end Langlands.Shimura.KottwitzUnramified.PadicCharts

namespace Langlands.Shimura.UnitaryFundamentalLemma

open Langlands.Global Langlands.GroupScheme Langlands.TraceFormula
open Langlands.Global.AdelicFunctoriality
open KottwitzUnramified KottwitzUnramified.PadicCharts

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

/-- `chartTwist c` is `x ↦ ρ(x)⁻¹` for the involution `ρ = padicMatrixInvolution` in the
charts of `c`. -/
theorem chartTwist_eq_inverseUnits (x : LinearPoints K n p) :
    chartTwist c x =
      (padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts).inverseUnits x := by
  apply Units.ext
  change chartEquiv c.charts
      (D.rationalInvolution.baseChange ((rationalPrimePlace p).adicCompletion ℚ)
        ((chartEquiv c.charts).symm ((x⁻¹ : LinearPoints K n p) : MatrixProduct K _ n))) =
    padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts
      ((x⁻¹ : LinearPoints K n p) : MatrixProduct K _ n)
  rw [padicMatrixInvolution_eq_transportedInvolution]
  rfl

/-- The twisted norm `δ θ(δ)` of `UnitarySphericalFundamentalLemma` is the twisted norm of the
involution `padicMatrixInvolution` in the charts of `c`. -/
theorem twistedNorm_eq (δ : LinearPoints K n p) :
    twistedNorm c δ =
      (padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts).twistedNorm δ := by
  rw [twistedNorm, chartTwist_eq_inverseUnits]
  rfl

omit [IsTotallyComplex K] in
variable (K n p) in
/-- `linearLevel` is the group of integral units of the matrix product. -/
theorem linearLevel_eq_integralMatrixUnits : linearLevel K n p = integralMatrixUnits p K n := by
  ext x
  rw [mem_integralMatrixUnits]
  exact Iff.rfl

/-- `δ ∈ ∏_{w | p} GL_n(O_w)` whose twisted norm `δ θ(δ)`, for `θ = chartTwist c`, is integral
regular: the component of `δ θ(δ)` at every place above `p` lies in `GL_n(O_w)` and has
characteristic polynomial separable over `O_w`. -/
def IsIntegralTwistedRegular (δ : LinearPoints K n p) : Prop :=
  δ ∈ linearLevel K n p ∧ IsIntegralRegular (twistedNorm c δ)

/-- **The twisted coset condition for `∏_{w | p} GL_n(O_w)` at an unramified prime.** Let `c` be
an unramified chart at a rational prime `p` unramified in `K`, and `δ ∈ linearLevel` whose
twisted norm `δ θ(δ)` is integral regular at every place above `p`. Then every `x` with
`x⁻¹ δ θ(x) ∈ linearLevel`, where `θ = chartTwist c`, is `c' k` with `c'` in the twisted
centralizer of `δ` and `k ∈ linearLevel`. -/
theorem isTwistedCosetCondition_chartTwist_linearLevel
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {δ : LinearPoints K n p} (hδ : IsIntegralTwistedRegular c δ) :
    IsTwistedCosetCondition (chartTwist c) δ (linearLevel K n p : Set (LinearPoints K n p)) := by
  obtain ⟨hδ, hN⟩ := hδ
  have hθ : chartTwist c =
      ((padicMatrixInvolution (p := p) D.toSecondKindInvolution c.charts).inverseUnits :
        LinearPoints K n p →* LinearPoints K n p) :=
    MonoidHom.ext (chartTwist_eq_inverseUnits c)
  rw [hθ, linearLevel_eq_integralMatrixUnits]
  rw [linearLevel_eq_integralMatrixUnits] at hδ
  rw [twistedNorm_eq] at hN
  exact isTwistedCosetCondition_padicTwisted_integral_of_unramifiedChart _ c hunr hδ hN

end Langlands.Shimura.UnitaryFundamentalLemma
