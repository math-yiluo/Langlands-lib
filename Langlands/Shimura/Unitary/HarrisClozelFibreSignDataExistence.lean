import Langlands.Shimura.Unitary.HarrisClozelCanonicalFibreSign
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Global.AdelicGroupPolish
import Langlands.TraceFormula.TwistedOrbitHomeomorph

/-! # Adelic measures and integrability in the sign data of a regular twisted norm fibre

Let `x` be a point of a regular twisted norm fibre of the norm-one Harris division group. The
embedding of the norm-one twisted centralizer of `x` into its full adelic twisted centralizer is
an isomorphism of topological groups. A regular right-invariant Haar measure on the fibre
centralizer is carried by it to a regular right-invariant Haar measure on the full adelic twisted
centralizer, and this measure has a quotient measure compatible with Haar measure on the adelic
group. Compatible quotient measures are regular, so a closed twisted orbit makes the orbit
functions of compactly supported continuous tests integrable. The sign data at `x` therefore
reduce to the data at the complex place `v` of `F` (regularity, measures and trace density for
the component of `x` at `v`, read in `GL_n(ℂ)` through a chart) and the closedness of the adelic
twisted orbits of `x` and of its sign translate. -/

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

section General

/-- Pushing a right-invariant measure forward along a measurable group isomorphism gives a
right-invariant measure. -/
theorem isMulRightInvariant_map_mulEquiv {G H : Type*} [Group G] [Group H] [MeasurableSpace G]
    [MeasurableSpace H] [MeasurableMul G] [MeasurableMul H] (μ : Measure G)
    [μ.IsMulRightInvariant] (e : G ≃* H) (he : Measurable e) :
    (μ.map e).IsMulRightInvariant := by
  constructor
  intro g
  rw [Measure.map_map (measurable_mul_const g) he]
  have hcomp : (fun x => x * g) ∘ e = e ∘ (fun x => x * e.symm g) := by
    funext x
    rw [Function.comp_apply, Function.comp_apply, _root_.map_mul, MulEquiv.apply_symm_apply]
  rw [hcomp, ← Measure.map_map he (measurable_mul_const _),
    MeasureTheory.map_mul_right_eq_self μ (e.symm g)]

/-- Carrying a quotient measure along equality of subgroups keeps it finite on compact sets. -/
theorem transportOrbitQuotientMeasure_isFiniteMeasureOnCompacts {G : Type*} [Group G]
    [TopologicalSpace G] {H H' : Subgroup G} (h : H' = H) (ν : Measure (LeftQuotient H))
    [IsFiniteMeasureOnCompacts ν] :
    IsFiniteMeasureOnCompacts (transportOrbitQuotientMeasure h ν) := by
  subst H'
  exact ‹IsFiniteMeasureOnCompacts ν›

end General

section Division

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
local notation "θN" =>
  MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv (divisionNormOneInvolution D))
local notation "s" => D.involution.baseChange (Adeles E)
local notation "coord" => divisionAdelicTensorUnitsEquiv (E := E) (F := F) (A := A)

private local instance (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ
private local instance (δ : Aˣ) [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

omit [Algebra.IsCentral F A] in
/-- The embedding of the norm-one twisted centralizer into the full adelic twisted centralizer
is continuous. -/
theorem continuous_divisionNormOneCentralizerEquiv (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (m : Nd) :
    Continuous (divisionNormOneCentralizerEquiv D hdiv hG m) := by
  apply continuous_induced_rng.2
  have h : ∀ c : twistedCentralizer θN m,
      ((divisionNormOneCentralizerEquiv D hdiv hG m c : twistedCentralizer θ m.val) : AG) =
        ((c.val : Nd) : AG) :=
    divisionNormOneCentralizerEquiv_val D hdiv hG m
  exact (continuous_subtype_val.comp continuous_subtype_val).congr fun c => (h c).symm

omit [Algebra.IsCentral F A] in
/-- The inverse of the embedding of the norm-one twisted centralizer into the full adelic
twisted centralizer is continuous. -/
theorem continuous_divisionNormOneCentralizerEquiv_symm (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (m : Nd) :
    Continuous (divisionNormOneCentralizerEquiv D hdiv hG m).symm := by
  apply continuous_induced_rng.2
  apply continuous_induced_rng.2
  have h : ∀ c : twistedCentralizer θ m.val,
      ((((divisionNormOneCentralizerEquiv D hdiv hG m).symm c : twistedCentralizer θN m) : Nd) :
        AG) = (c : AG) := by
    intro c
    have hc := divisionNormOneCentralizerEquiv_val D hdiv hG m
      ((divisionNormOneCentralizerEquiv D hdiv hG m).symm c)
    rw [MulEquiv.apply_symm_apply] at hc
    exact hc.symm
  exact continuous_subtype_val.congr fun c => (h c).symm

/-- **The norm-one twisted centralizer as a topological subgroup of the full adelic twisted
centralizer.** For a norm-one point `m`, the embedding of its twisted centralizer in `Nd` into
its twisted centralizer in `G(𝔸_F)` under Clozel's involution, as an isomorphism of
topological groups. -/
def divisionNormOneCentralizerHomeomorph (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (m : Nd) : twistedCentralizer θN m ≃ₜ* twistedCentralizer θ m.val where
  toMulEquiv := divisionNormOneCentralizerEquiv D hdiv hG m
  continuous_toFun := continuous_divisionNormOneCentralizerEquiv D hdiv hG m
  continuous_invFun := continuous_divisionNormOneCentralizerEquiv_symm D hdiv hG m

omit [Algebra.IsCentral F A] in
@[simp] theorem divisionNormOneCentralizerHomeomorph_apply (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (m : Nd) (c : twistedCentralizer θN m) :
    divisionNormOneCentralizerHomeomorph D hdiv hG m c =
      divisionNormOneCentralizerEquiv D hdiv hG m c := rfl

omit [Algebra.IsCentral F A] in
/-- The twisted centralizer of a point of `G(𝔸_F)` under Clozel's involution is closed. -/
theorem isClosed_divisionTwistedCentralizer (g : AG) :
    IsClosed (twistedCentralizer θ g : Set AG) :=
  isClosed_eq ((continuous_inv.mul continuous_const).mul
    (continuous_divisionAdelicInvolution D)) continuous_const

section Point

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]

/-- **Adelic centralizer measures matched with a fibre centralizer measure.** Let `μC` be a
regular right-invariant Haar measure on the fibre centralizer of `δ`, and `x` a point of the
twisted norm fibre of `δ`. Then the full adelic twisted centralizer of `x` carries a regular
right-invariant Haar measure `μF` such that the norm-one centralizer equivalence carries the
measure transported from `μC` to `μF`, and a quotient measure `νF` compatible with Haar measure
on `G(𝔸_F)` and `μF`. -/
theorem exists_divisionFibreAdelicMeasures (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure] [μC.Regular]
    [μC.IsMulRightInvariant] (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    ∃ (μF : Measure (twistedCentralizer θ x.val)) (_ : μF.IsHaarMeasure) (_ : μF.Regular)
      (_ : μF.IsMulRightInvariant) (νF : Measure (LeftQuotient (twistedCentralizer θ x.val))),
      IsCompatible (twistedCentralizer θ x.val) (Measure.haar : Measure AG) μF νF ∧
      MeasurePreserving (divisionNormOneCentralizerEquiv D hdiv hG x)
        (transportOrbitSubgroupMeasure
          (divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx) μC) μF := by
  have hCx := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  let μ' := transportOrbitSubgroupMeasure hCx μC
  have : μ'.IsHaarMeasure := transportOrbitSubgroupMeasure_isHaarMeasure hCx μC
  have : μ'.Regular := transportOrbitSubgroupMeasure_regular hCx μC
  have : μ'.IsMulRightInvariant := transportOrbitSubgroupMeasure_isMulRightInvariant hCx μC
  let e := divisionNormOneCentralizerHomeomorph D hdiv hG x
  have hm : Measurable e := e.continuous.measurable
  let μF : Measure (twistedCentralizer θ x.val) := μ'.map e
  have hHaar : μF.IsHaarMeasure := e.isHaarMeasure_map μ'
  have hReg : μF.Regular := Measure.Regular.map e.toHomeomorph
  have hRight : μF.IsMulRightInvariant := isMulRightInvariant_map_mulEquiv μ' e.toMulEquiv hm
  let : (Measure.haar : Measure AG).IsMulRightInvariant := adelicHaarUnimodularity.2 F Gd hG
  obtain ⟨νF, hνF⟩ := compatibleMeasureExists (twistedCentralizer θ x.val)
    (isClosed_divisionTwistedCentralizer D x.val) (Measure.haar : Measure AG) μF
  exact ⟨μF, hHaar, hReg, hRight, νF, hνF, hm, rfl⟩

omit hreg [Algebra.IsCentral F A] in
/-- **Integrability on a closed twisted orbit.** If the twisted orbit of a point `g` of
`G(𝔸_F)` under Clozel's involution is closed, the orbit function of every compactly supported
continuous test is integrable for every quotient measure on the twisted centralizer of `g`
that is finite on compact sets. -/
theorem integrable_divisionTwistedOrbitFunction_of_isClosed (g : AG)
    (hg : IsClosed (TwistedOrbit θc g)) (νQ : Measure (LeftQuotient (twistedCentralizer θ g)))
    [hνQ : IsFiniteMeasureOnCompacts νQ] (f : C_c(AG, ℂ)) :
    Integrable (twistedOrbitFunction θ g f) νQ :=
  @twistedOrbitFunction_integrable_of_isClosed _ _ _ θc g _ _ _ _ hg
    (leftQuotientMeasurableSpace (twistedCentralizer θ g))
    (leftQuotient_borelSpace (twistedCentralizer θ g)) νQ hνQ f f.continuous f.hasCompactSupport

variable (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
  (v : NumberField.InfinitePlace F)
  (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
  (τ : AlgebraInvolution ℝ (MatrixAlgebra n))

local notation "loc" => (fun z : AG => e (atPlace F Gd (.inl v) z))
local notation "θ₁" => (matrixTwistHom τ)

/-- **The sign data from the place `v` and closed adelic twisted orbits.** Let `μC` be a
regular right-invariant Haar measure on the fibre centralizer of `δ`, and `x` a point of the
twisted norm fibre of `δ`. Write `loc x` for the component of `x` at the complex place `v`
followed by the chart `e`. Suppose that the twisted norm of `loc x` under `τ` is regular, that
the twisted centralizer of `loc x` carries a right-invariant Haar measure with a quotient
measure compatible with `μreal` and a trace density, and that the twisted orbits of
`x` and of its sign translate in `G(𝔸_F)` under Clozel's involution are closed. Then `x` has
the sign data `DivisionFibreSignData`. -/
theorem divisionFibreSignData_of_isClosed (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (μreal : Measure (ComplexGroup n)) (f : C_c(AG, ℂ))
    (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure] [μC.Regular]
    [μC.IsMulRightInvariant] (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hr : ClozelRealPlace.IsRegular (τ.twistedNorm (loc x.val)))
    (hreal : ∃ (μC₁ : Measure (twistedCentralizer θ₁ (loc x.val))) (_ : μC₁.IsHaarMeasure)
      (_ : μC₁.IsMulRightInvariant)
      (ν₁ : Measure (LeftQuotient (twistedCentralizer θ₁ (loc x.val)))) (c : ℝ),
      IsCompatible (twistedCentralizer θ₁ (loc x.val)) μreal μC₁ ν₁ ∧
      HasTraceDensity μC₁ (fun a => (a.val : MatrixAlgebra n))
        (twistedCentralizerLie τ (loc x.val)) c)
    (hox : IsClosed (TwistedOrbit θc x.val))
    (hoy : IsClosed (TwistedOrbit θc (divisionRegularNormSignUnit D δ w * x).val)) :
    DivisionFibreSignData D δ w v e τ hdiv hG μreal f μC x hx := by
  obtain ⟨μF, _, _, _, νF, hνF, hE⟩ := exists_divisionFibreAdelicMeasures D δ hdiv hG μC x hx
  have h₁ : IsFiniteMeasureOnCompacts νF := hνF.regular.toIsFiniteMeasureOnCompacts
  have h₂ := transportOrbitQuotientMeasure_isFiniteMeasureOnCompacts
    (divisionRegularNormSignUnit_mul_fullTwistedCentralizer D δ w x hx) νF
  exact ⟨hr, hreal, μF, inferInstance, inferInstance, νF, hνF, hE,
    integrable_divisionTwistedOrbitFunction_of_isClosed D x.val hox νF (hνQ := h₁) f,
    integrable_divisionTwistedOrbitFunction_of_isClosed D _ hoy _ (hνQ := h₂) f⟩

end Point

end Division

end Langlands.Shimura.HarrisClozel
