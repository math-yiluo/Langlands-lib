import Langlands.Shimura.Unitary.HarrisClozelFibreSignDataExistence
import Langlands.Shimura.Unitary.HarrisClozelSignTranslateClosedOrbit
import Langlands.Shimura.Unitary.HarrisClozelRegularTwistedOrbitClosed

/-! # Sign data at rational points of a regular twisted norm fibre

Let `v` be a complex place of `F` and `e` a chart of the group of points at `v` onto `GL_n(ℂ)`
carrying the local involution to `y ↦ τ(y)⁻¹`. The local twisted orbit at `v` of a point is the
preimage under `e` of a twisted orbit in `GL_n(ℂ)`, closed when the twisted norm is regular. The
sign translate of a point of a regular twisted norm fibre has the same twisted norm, so for a
rational norm-one point `x` with regular local twisted norm at `v` the adelic twisted orbits of
`x` and of its sign translate are closed, and the sign data at `x` reduce to the measures and
trace density at `v`. -/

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

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.JacquetLanglands
open Langlands.GroupScheme Langlands.ClassFieldTheory.Global
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.ClozelRealPlace
open scoped CategoryTheory.MonObj

attribute [local instance] complexGroup_borelSpace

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
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
local notation "θc" => divisionAdelicInvolutionContinuous D
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

section Chart

variable (v : NumberField.InfinitePlace F)
  (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
  (τ : AlgebraInvolution ℝ (MatrixAlgebra n))

omit [Algebra.IsCentral F A] in
/-- The chart `e` of the group of points at the complex place `v` onto `GL_n(ℂ)` carries the
local involution at `v` to the automorphism `y ↦ τ(y)⁻¹`. -/
def IsDivisionPlaceChart : Prop :=
  ∀ a : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v),
    e (divisionRealPlaceInvolution D v a) = τ.inverseUnits (e a)

variable {v e τ} (he : IsDivisionPlaceChart D v e τ)

local notation "loc" => (fun z : AG => e (atPlace F Gd (.inl v) z))

include he

omit [Algebra.IsCentral F A] in
/-- Through the chart `e`, the local twisted orbit at `v` of `y` is the preimage of the twisted
orbit in `GL_n(ℂ)` of the chart image of the component of `y` at `v`. -/
theorem divisionPlaceTwistedOrbit_eq_preimage (y : AG) :
    divisionPlaceTwistedOrbit D v y = e ⁻¹' complexTwistedOrbit τ (loc y) := by
  have hc (a b : PlaceGroupPoints F Gd (.inl v)) :
      e (twistedConj (divisionRealPlaceInvolution D v) a b) =
        twistedConj τ.inverseUnits (e a) (e b) := by
    rw [twistedConj_apply, twistedConj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv,
      he a]
  ext a
  simp only [divisionPlaceTwistedOrbit, complexTwistedOrbit, Set.mem_preimage, Set.mem_range]
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨e b, (hc b _).symm⟩
  · rintro ⟨c, hcy⟩
    refine ⟨e.symm c, e.injective ?_⟩
    rw [hc, ContinuousMulEquiv.apply_symm_apply, hcy]

omit [Algebra.IsCentral F A] in
/-- The local twisted orbit at `v` of `y` is closed when the twisted norm under `τ` of the
chart image of the component of `y` at `v` is regular. -/
theorem isClosed_divisionPlaceTwistedOrbit_of_isRegular (y : AG)
    (hr : ClozelRealPlace.IsRegular (τ.twistedNorm (loc y))) :
    IsClosed (divisionPlaceTwistedOrbit D v y) := by
  rw [divisionPlaceTwistedOrbit_eq_preimage D he y]
  exact (isClosed_twistedOrbit_of_isRegular τ _ hr).preimage e.continuous

omit [Algebra.IsCentral F A] in
/-- The chart carries the component at `v` of the adelic twisted norm `y θ(y)` to the twisted
norm under `τ` of the chart image of the component of `y` at `v`. -/
theorem twistedNorm_divisionPlaceChart (y : AG) :
    τ.twistedNorm (loc y) = loc (y * θ y) := by
  change e (atPlace F Gd (.inl v) y) * τ.inverseUnits (e (atPlace F Gd (.inl v) y)) =
    e (atPlace F Gd (.inl v) (y * divisionAdelicInvolution D y))
  rw [_root_.map_mul, _root_.map_mul, atPlace_divisionAdelicInvolution_real D v y, he _]

end Chart

section Sign

variable (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))]

private local instance : FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance : NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

variable (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
  {v : NumberField.InfinitePlace F}
  {e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n}
  {τ : AlgebraInvolution ℝ (MatrixAlgebra n)} (he : IsDivisionPlaceChart D v e τ)

local notation "loc" => (fun z : AG => e (atPlace F Gd (.inl v) z))

include he in
/-- The sign translate of a point of the twisted norm fibre of `δ` has, through the chart at `v`,
the same local twisted norm as the point. -/
theorem twistedNorm_divisionPlaceChart_signTranslate (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    τ.twistedNorm (loc (divisionRegularNormSignUnit D δ w * x : Nd).val) =
      τ.twistedNorm (loc x.val) := by
  rw [twistedNorm_divisionPlaceChart D he, twistedNorm_divisionPlaceChart D he,
    divisionRegularNormSignUnit_mul_fullTwistedNorm D δ w x hx]

include he in
/-- **Closed twisted orbits at sign translates of rational points.** Let `x` be a rational
norm-one point of the twisted norm fibre of `δ` whose local twisted norm at `v`, read through
the chart, is regular. Then the adelic twisted orbit of the sign translate of `x` is closed. -/
theorem isClosed_divisionTwistedOrbit_signTranslate_of_isRegular (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd)
    (hv : v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w) {x : Nd}
    (hxr : x ∈ rationalNormOneSubgroup F Gd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hr : ClozelRealPlace.IsRegular (τ.twistedNorm (loc x.val))) :
    IsClosed (TwistedOrbit θc (divisionRegularNormSignUnit D δ w * x : Nd).val) :=
  isClosed_divisionTwistedOrbit_signTranslate_of_rational D δ w v hv hdiv hG hxr
    (isClosed_divisionPlaceTwistedOrbit_of_isRegular D he _
      (by rw [twistedNorm_divisionPlaceChart_signTranslate D δ w he x hx]; exact hr))

include he in
/-- **Sign data at rational points.** Let `x` be a rational norm-one point of the twisted norm
fibre of `δ`. If the local twisted norm of `x` at `v`, read through the chart, is regular, and
its twisted centralizer in `GL_n(ℂ)` carries a right-invariant Haar measure with a quotient
measure compatible with `μreal` and a trace density, then `x` has the sign data. -/
theorem divisionFibreSignData_of_rational (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (hv : v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w)
    (μreal : Measure (ComplexGroup n)) (f : C_c(AG, ℂ))
    (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure] [μC.Regular]
    [μC.IsMulRightInvariant] (x : Nd) (hxr : x ∈ rationalNormOneSubgroup F Gd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hr : ClozelRealPlace.IsRegular (τ.twistedNorm (loc x.val)))
    (hreal : ∃ (μC₁ : Measure (twistedCentralizer (matrixTwistHom τ) (loc x.val)))
      (_ : μC₁.IsHaarMeasure) (_ : μC₁.IsMulRightInvariant)
      (ν₁ : Measure (LeftQuotient (twistedCentralizer (matrixTwistHom τ) (loc x.val)))) (c : ℝ),
      IsCompatible (twistedCentralizer (matrixTwistHom τ) (loc x.val)) μreal μC₁ ν₁ ∧
      HasTraceDensity μC₁ (fun a => (a.val : MatrixAlgebra n))
        (twistedCentralizerLie τ (loc x.val)) c) :
    DivisionFibreSignData D δ w v e τ hdiv hG μreal f μC x hx :=
  divisionFibreSignData_of_isClosed D δ w v e τ hdiv hG μreal f μC x hx hr hreal
    (isClosed_divisionTwistedOrbit_of_rational D hdiv hG hxr)
    (isClosed_divisionTwistedOrbit_signTranslate_of_isRegular D δ w he hdiv hG hv hxr hx hr)

end Sign

end Langlands.Shimura.HarrisClozel
