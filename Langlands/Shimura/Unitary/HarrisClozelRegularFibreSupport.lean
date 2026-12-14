import Langlands.Shimura.Unitary.HarrisClozelRationalSignExpansion
import Langlands.Shimura.Unitary.HarrisClozelRegularCompletion
import Langlands.JacquetLanglands.TransportedEllipticCharacter

/-! # Regular twisted norm fibres for tests with regular local twisted norm

Let `f` be a test on the adelic points of the Harris division group that vanishes at every
point whose twisted norm `y θ(y)` has, at a finite place `p`, a component with inseparable
reduced characteristic polynomial. Translation by the positive centre does not change the
component at `p` of the twisted norm, and twisted conjugation conjugates the twisted norm. The
twisted norm of a rational point is the rational point of the twisted norm of its unit, whose
reduced characteristic polynomial at `p` is the localization of the rational one. Hence every
rational point with a twisted conjugate at which the canonical norm-one average of `f` does not
vanish lies in the twisted norm fibre of a unit of the division algebra with regular twisted
norm. In particular, every contributing rational twisted class of the canonical norm-one test
lies in such a fibre. -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

open MeasureTheory NumberField
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported TensorProduct

namespace Langlands.Shimura.HarrisClozel

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.Global.RestrictionSplitCentre Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.Shimura.AlgebraInvolution
open scoped CategoryTheory.MonObj

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [DivisionRing A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A]
  [Algebra E (Adeles F)] [IsScalarTower E F (Adeles F)]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "Gd" => divisionGroup (E := F) (A := A)
local notation "AG" => AdelicGroupPoints F Gd
local notation "Nd" => normOneSubgroup F Gd
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)
local notation "pp" => positivePointMap F (divisionGroup (E := F) (A := A))
  (canonicalTorus F (divisionGroup (E := F) (A := A)))
  (canonicalComponent F (divisionGroup (E := F) (A := A)))

section TwistedNorm

omit [Algebra.IsCentral F A] in
/-- The twisted norm `z θ(z)` of a twisted conjugate `z = g⁻¹ x θ(g)` is the conjugate of the
twisted norm of `x` by `g`. -/
theorem twistedConj_mul_divisionAdelicInvolution (g x : Nd) :
    (twistedConj θN g x).val * divisionAdelicInvolution D (twistedConj θN g x).val =
      g.val⁻¹ * (x.val * divisionAdelicInvolution D x.val) * g.val := by
  have hg : (θN g).val = divisionAdelicInvolution D g.val := rfl
  rw [twistedConj_apply, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, hg,
    _root_.map_mul, _root_.map_mul, _root_.map_inv, divisionAdelicInvolution_involutive]
  group

omit [Algebra.IsCentral F A] in
/-- The twisted norm `y θ(y)` of a rational point is the rational point of the twisted norm of
its unit in the division algebra. -/
theorem rational_mul_divisionAdelicInvolution (q : RationalGroupPoints F Gd) :
    rational F Gd q * divisionAdelicInvolution D (rational F Gd q) =
      rational F Gd ((divisionRationalUnitsEquiv A).symm
        (D.involution.twistedNorm (divisionRationalUnitsEquiv A q))) := by
  apply (divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)).injective
  rw [_root_.map_mul, divisionAdelicTensorUnitsEquiv_involution,
    divisionAdelicTensorUnitsEquiv_rational, divisionAdelicTensorUnitsEquiv_rational,
    MulEquiv.apply_symm_apply, ← twistedNorm_baseChange]
  rfl

omit [Algebra.IsCentral F A] in
/-- Translation by the positive centre does not change the component at a finite place of the
twisted norm `y θ(y)`. -/
theorem atPlace_positivePointMap_mul_divisionAdelicInvolution
    (p : Langlands.Global.FinitePlace F)
    (a : intrinsicSubgroup F (canonicalTorus F (divisionGroup (E := F) (A := A)))) (y : AG) :
    atPlace F Gd (.inr p) (pp a * y * divisionAdelicInvolution D (pp a * y)) =
      atPlace F Gd (.inr p) (y * divisionAdelicInvolution D y) := by
  have hT := (isSplitComponent_canonicalComponent F Gd).1.1.1
  have hmem : pp a ∈ canonicalSubgroup F Gd := by
    rw [canonicalSubgroup_eq_imageSubgroup]
    exact Subgroup.mem_map.mpr ⟨a.val, a.prop, rfl⟩
  have hθ : divisionAdelicInvolution D (pp a) = (pp a)⁻¹ :=
    divisionAdelicInvolution_of_mem_canonicalSubgroup D (fun b hb => hb.isUnit) hmem
  have h1 : atPlace F Gd (.inr p) (pp a) = 1 := by
    have h := atPlace_positivePointMap_mul F Gd (canonicalTorus F Gd) (canonicalComponent F Gd)
      hT p a 1
    rwa [mul_one, _root_.map_one] at h
  rw [_root_.map_mul (divisionAdelicInvolution D), hθ, _root_.map_mul, _root_.map_mul,
    _root_.map_mul, _root_.map_mul, _root_.map_inv, h1, inv_one, one_mul, one_mul]

end TwistedNorm

section Support

variable (p : Langlands.Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
  [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
  [Algebra.IsCentral (FiniteCompletion F p) Δ]
  (t : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)

local notation "Kp" => FiniteCompletion F p
local notation "chart" => (finiteAlgebraPlaceUnitEquiv F A p).trans
  (Units.mapEquiv t.toRingEquiv.toMulEquiv)

/-- **Regular local twisted norm support.** A function `f` on the adelic points of the Harris
division group vanishes at every point `y` whose twisted norm `y θ(y)` has a component at the
finite place `p` that is not regular. Regularity is read in the central simple algebra `Δ`
over the completion at `p` through the chart `t : F_p ⊗ A ≃ Δ`. -/
def HasRegularTwistedNormSupport (f : AG → ℂ) : Prop :=
  ∀ y : AG, f y ≠ 0 →
    IsRegularCompletionUnit Kp Δ
      (chart (atPlace F Gd (.inr p) (y * divisionAdelicInvolution D y)))

omit [IsTotallyComplex F] in
/-- A rational point is regular in the division algebra when its component at `p` is regular
in `Δ`. -/
theorem isRegular_of_isRegular_atPlace_rational (q : RationalGroupPoints F Gd)
    (h : IsRegularCompletionUnit Kp Δ (chart (atPlace F Gd (.inr p) (rational F Gd q)))) :
    JacquetLanglands.IsRegular F A (divisionRationalUnitsEquiv A q) := by
  unfold IsRegularCompletionUnit at h
  unfold JacquetLanglands.IsRegular
  have hchar : CentralSimple.reducedCharpoly Kp Δ
      (chart (atPlace F Gd (.inr p) (rational F Gd q)) : Δ) =
      (CentralSimple.reducedCharpoly F A (divisionRationalUnitsEquiv A q : A)).map
        (algebraMap F Kp) := by
    change CentralSimple.reducedCharpoly Kp Δ (t (finiteAlgebraPlaceUnitEquiv F A p
      (atPlace F Gd (.inr p) (rational F Gd q)) : Kp ⊗[F] A)) = _
    rw [finiteAlgebraPlaceUnitEquiv_rational, reducedCharpoly_completionChart]
    rfl
  rw [hchar] at h
  exact (Polynomial.separable_map (algebraMap F Kp)).mp h

/-- **Regular fibre of a rational point.** Let `f` have regular local twisted norm support at
`p`. If the canonical norm-one average of `f` does not vanish at a twisted conjugate of a
rational norm-one point `x`, then `x` lies in the twisted norm fibre of a unit `δ` of the
division algebra whose twisted norm is regular. -/
theorem exists_regular_fibre_of_hasRegularTwistedNormSupport (hG : IsConnectedReductive Gd)
    (f : AG → ℂ) (hf : HasRegularTwistedNormSupport D p t f) (x : Nd) (hx : x ∈ Γ) (g : Nd)
    (hgx : canonicalNormOneAverage F Gd hG f (twistedConj θN g x) ≠ 0) :
    ∃ δ : Aˣ, JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ) ∧
      (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ) := by
  obtain ⟨q, rfl⟩ := hx
  refine ⟨divisionRationalUnitsEquiv A q, ?_, by
    rw [rationalNormOne_val, divisionAdelicTensorUnitsEquiv_rational]⟩
  obtain ⟨a, ha⟩ : ∃ a, f (pp a * (twistedConj θN g (rationalNormOne F Gd q)).val) ≠ 0 := by
    by_contra h
    push Not at h
    apply hgx
    unfold canonicalNormOneAverage
    change (∫ a, f (pp a * (twistedConj θN g (rationalNormOne F Gd q)).val) ∂_) = 0
    rw [show (fun a => f (pp a * (twistedConj θN g (rationalNormOne F Gd q)).val)) =
      fun _ => 0 from funext h, integral_zero]
  have hreg := hf _ ha
  rw [atPlace_positivePointMap_mul_divisionAdelicInvolution D p a,
    twistedConj_mul_divisionAdelicInvolution D g, rationalNormOne_val,
    rational_mul_divisionAdelicInvolution D q] at hreg
  simp only [_root_.map_mul, _root_.map_inv] at hreg
  set c := chart (atPlace F Gd (.inr p) g.val)
  set w := chart (atPlace F Gd (.inr p) (rational F Gd ((divisionRationalUnitsEquiv A).symm
    (D.involution.twistedNorm (divisionRationalUnitsEquiv A q)))))
  have hw : IsRegularCompletionUnit Kp Δ w := by
    have h := hreg.conjugate c⁻¹
    rwa [show c⁻¹⁻¹ * (c⁻¹ * w * c) * c⁻¹ = w by group] at h
  have h := isRegular_of_isRegular_atPlace_rational p t _ hw
  rwa [MulEquiv.apply_symm_apply] at h

/-- **Regular fibres of contributing classes.** Let `f` have regular local twisted norm
support at `p`. Every contributing rational twisted class `r k` of the canonical norm-one
average of `f` lies in the twisted norm fibre of a unit `δ k` of the division algebra whose
twisted norm is regular. -/
theorem exists_regular_fibres_of_hasRegularTwistedNormSupport (hG : IsConnectedReductive Gd)
    (f : C_c(AG, ℂ)) (hf : HasRegularTwistedNormSupport D p t f)
    (r : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f)) :
    ∃ δ : Fin r.count → Aˣ,
      (∀ k, JacquetLanglands.IsRegular F A (D.involution.twistedNorm (δ k))) ∧
      ∀ k, (s).twistedNorm (coord (r.representative k : Nd).val) =
        (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)) := by
  have h (k : Fin r.count) : ∃ δ : Aˣ, JacquetLanglands.IsRegular F A (D.involution.twistedNorm δ) ∧
      (s).twistedNorm (coord (r.representative k : Nd).val) =
        (s).twistedNorm (baseChangeUnit (Adeles E) δ) := by
    obtain ⟨g, hg⟩ := r.contributes k
    exact exists_regular_fibre_of_hasRegularTwistedNormSupport D p t hG f hf _
      (r.representative k).prop g hg
  choose δ hδ using h
  exact ⟨δ, fun k => (hδ k).1, fun k => (hδ k).2⟩

end Support

end Langlands.Shimura.HarrisClozel
