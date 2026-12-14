import Langlands.Shimura.Unitary.HarrisClozelPlaceChartRegularity

/-! # The fibre expansion of a canonical norm-one test with regular local twisted norm

The twisted geometric expansion of the canonical norm-one average of a factored test on the
Harris division group, by regular twisted norm fibres, needs at each contributing fibre a complex
place `v` with a chart onto `GL_n(ℂ)` at which the rational points of the fibre have regular
twisted data. For an algebra chart, regularity of the twisted norm at `v` holds automatically at
these points, so the data reduce to an archimedean statement about all points of `GL_n(ℂ)` with
regular twisted norm. When the test has regular local twisted norm at a finite place, the units
with regular twisted norm indexing the fibres exist. -/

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

private local instance regularFibreNormCentralizerFinite (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    FiniteDimensional E (D.involution.normCentralizer δ) :=
  regularNormCentralizer_finite D.toSecondKindInvolution δ

private local instance regularFibreFixedFieldNumberField (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] :
    NumberField (regularNormFixedField D.toSecondKindInvolution δ) :=
  NumberField.of_module_finite E _

/-- **Archimedean algebra-chart data for a regular fibre.** For a unit `δ` of `A` with regular
twisted norm, a factorization set `S` with local tests `fLocal`, and a Haar measure `μreal` on
`GL_n(ℂ)`, this says: there are a real place `w` of the fixed field of `δ`, a complex place `v` of
`F` above the place of `E` below `w` with `v ∈ S`, a chart `e` of the component at `v` onto
`GL_n(ℂ)`, and an `ℝ`-linear involution `τ` of `M_n(ℂ)`, such that `e` is a division place chart for `τ`
and an algebra chart, the transported test `fLocal v ∘ e⁻¹` has elliptic twisted orbital
integrals for `τ` and `μreal`, and every point `g` of `GL_n(ℂ)` with regular twisted norm has the
regular twisted data for `τ` and `μreal`. -/
def HasAlgebraChartTwistedData (S : Finset (Place F))
    (fLocal : (j : Place F) → PlaceGroupPoints F (divisionGroup (E := F) (A := A)) j → ℂ)
    (μreal : Measure (ComplexGroup n)) (δ : Aˣ)
    [Fact (IsRegular F A (D.involution.twistedNorm δ))] : Prop :=
  ∃ (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
    (v : NumberField.InfinitePlace F)
    (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
    (τ : AlgebraInvolution ℝ (MatrixAlgebra n)),
    w.IsReal ∧ IsDivisionPlaceChart D v e τ ∧ IsAlgebraPlaceChart v e ∧
    v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w ∧ (.inl v : Place F) ∈ S ∧
    HasEllipticTwistedOrbitalIntegrals τ μreal (fLocal (.inl v) ∘ e.symm) ∧
    ∀ g : ComplexGroup n, ClozelRealPlace.IsRegular (τ.twistedNorm g) →
      ComplexPlaceTwistedData τ μreal g

/-- **The twisted geometric expansion with algebra charts.** This is
`canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_rational` with the condition at the
rational points of each fibre replaced by two conditions on the chart `e` at `v`: `e` is an algebra
chart, and every point `g` of `GL_n(ℂ)` whose twisted norm `g τ(g)⁻¹` is regular has the regular
twisted data for `τ` and `μreal`. Then `t` is the sum over the least fibre indices `k` of the
volume of `(Γ ∩ C_k) \ C_k` times half the total class weight of the fibre of `δ k`. -/
theorem canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_algebraChart
    (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd) (S : Finset (Place F))
    (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (f : C_c(AG, ℂ)) (hf : IsAdelicFactorization F S fLocal U f)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
    [(Measure.haar : Measure Nd).IsMulLeftInvariant] (t : ℂ)
    (r : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f))
    (hexp : SimpleTraceGeometricExpansion Γ θN (Measure.haar : Measure Nd)
      (canonicalNormOneTest F Gd hG f) t r.representative)
    (δ : Fin r.count → Aˣ) [∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δ k)))]
    (hδ : ∀ k, (s).twistedNorm (coord (r.representative k : Nd).val) =
      (s).twistedNorm (baseChangeUnit (Adeles E) (δ k)))
    [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
    [∀ j, BorelSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
    [∀ j, MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))))]
    [∀ j, BorelSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))))]
    (μCj : ∀ j, Measure (twistedCentralizer θN (r.representative j : Nd)))
    [∀ j, (μCj j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μCj j)]
    [∀ j, (μCj j).IsOpenPosMeasure]
    (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer θN (r.representative j : Nd))))
    (νD : ∀ j, Measure (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd)))))
    (hνC : ∀ j, IsCompatible (twistedCentralizer θN (r.representative j : Nd))
      (Measure.haar : Measure Nd) (μCj j) (νC j))
    (hνD : ∀ j, IsCompatible ((rationalNormOneSubgroup F Gd).subgroupOf
      (twistedCentralizer θN (r.representative j : Nd))) (μCj j) Measure.count (νD j))
    (μC : ∀ k, Measure (divisionNormOneFibreCentralizer D (δ k)))
    [∀ k, (μC k).IsHaarMeasure] [∀ k, (μC k).Regular] [∀ k, (μC k).IsMulRightInvariant]
    (ν : ∀ k, Measure (LeftQuotient (divisionNormOneFibreCentralizer D (δ k))))
    (hν : ∀ k, IsCompatible (divisionNormOneFibreCentralizer D (δ k))
      (Measure.haar : Measure Nd) (μC k) (ν k))
    (νΓ : ∀ k, Measure (LeftQuotient
      ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))))
    (hνΓ : ∀ k, IsCompatible
      ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))
      (μC k) Measure.count (νΓ k))
    (hsign : ∀ k, HasAlgebraChartTwistedData D S fLocal μreal (δ k)) :
    (∀ k, (Function.support (divisionNormOneFibreClassWeight D (δ k) (ν k)
        (canonicalNormOneTest F Gd hG f))).Finite) ∧
      t = ∑ k ∈ divisionFibreRepresentatives D δ r.representative,
        ((νΓ k Set.univ).toReal : ℂ) *
          ((∑ᶠ q, divisionNormOneFibreClassWeight D (δ k) (ν k)
            (canonicalNormOneTest F Gd hG f) q) / 2) := by
  refine canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_rational D hdiv hG S fLocal U
    f hf μreal t r hexp δ hδ μCj νC νD hνC hνD μC ν hν νΓ hνΓ fun k => ?_
  obtain ⟨w, v, e, τ, hw, he, hchart, hv, hi, hφ, hdata⟩ := hsign k
  exact ⟨w, v, e, τ, hw, he, hv, hi, hφ, fun x hxr hx =>
    hdata _ (isRegular_twistedNorm_chart_of_mem_fibre D he hchart (δ k) (Fact.out) x hxr hx)⟩

/-- **The twisted geometric expansion of a test with regular local twisted norm.** Let `f` have
regular local twisted norm support at a finite place `p` (`HasRegularTwistedNormSupport`). Then
there are units `δ k` with regular twisted norm such that each contributing class `r k` lies in
the twisted norm fibre of `δ k`, and for all measures and archimedean data as in
`canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_algebraChart`, `t` is the sum over
the least fibre indices `k` of the volume of `(Γ ∩ C_k) \ C_k` times half the total class weight
of the fibre of `δ k`. -/
theorem exists_canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_regularSupport
    (p : Langlands.Global.FinitePlace F) {Δ : Type} [Ring Δ] [IsSimpleRing Δ]
    [Algebra (FiniteCompletion F p) Δ] [FiniteDimensional (FiniteCompletion F p) Δ]
    [Algebra.IsCentral (FiniteCompletion F p) Δ]
    (tp : FiniteCompletion F p ⊗[F] A ≃ₐ[FiniteCompletion F p] Δ)
    (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd) (S : Finset (Place F))
    (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (f : C_c(AG, ℂ)) (hf : IsAdelicFactorization F S fLocal U f)
    (hsupp : HasRegularTwistedNormSupport D p tp f)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
    [(Measure.haar : Measure Nd).IsMulLeftInvariant] (t : ℂ)
    (r : ContributingTwistedClasses Γ θN (canonicalNormOneTest F Gd hG f))
    (hexp : SimpleTraceGeometricExpansion Γ θN (Measure.haar : Measure Nd)
      (canonicalNormOneTest F Gd hG f) t r.representative)
 :
    ∃ δ : Fin r.count → Aˣ, (∀ k, IsRegular F A (D.involution.twistedNorm (δ k))) ∧
      (∀ k, (s).twistedNorm (coord (r.representative k : Nd).val) =
        (s).twistedNorm (baseChangeUnit (Adeles E) (δ k))) ∧
      ∀ [∀ k, Fact (IsRegular F A (D.involution.twistedNorm (δ k)))]
      [∀ j, MeasurableSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
      [∀ j, BorelSpace (LeftQuotient (twistedCentralizer θN (r.representative j : Nd)))]
      [∀ j, MeasurableSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
        (twistedCentralizer θN (r.representative j : Nd))))]
      [∀ j, BorelSpace (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
        (twistedCentralizer θN (r.representative j : Nd))))]
      (μCj : ∀ j, Measure (twistedCentralizer θN (r.representative j : Nd)))
      [∀ j, (μCj j).IsMulRightInvariant] [∀ j, IsFiniteMeasureOnCompacts (μCj j)]
      [∀ j, (μCj j).IsOpenPosMeasure]
      (νC : ∀ j, Measure (LeftQuotient (twistedCentralizer θN (r.representative j : Nd))))
      (νD : ∀ j, Measure (LeftQuotient ((rationalNormOneSubgroup F Gd).subgroupOf
        (twistedCentralizer θN (r.representative j : Nd)))))
      (_hνC : ∀ j, IsCompatible (twistedCentralizer θN (r.representative j : Nd))
        (Measure.haar : Measure Nd) (μCj j) (νC j))
      (_hνD : ∀ j, IsCompatible ((rationalNormOneSubgroup F Gd).subgroupOf
        (twistedCentralizer θN (r.representative j : Nd))) (μCj j) Measure.count (νD j))
      (μC : ∀ k, Measure (divisionNormOneFibreCentralizer D (δ k)))
      [∀ k, (μC k).IsHaarMeasure] [∀ k, (μC k).Regular] [∀ k, (μC k).IsMulRightInvariant]
      (ν : ∀ k, Measure (LeftQuotient (divisionNormOneFibreCentralizer D (δ k))))
      (_hν : ∀ k, IsCompatible (divisionNormOneFibreCentralizer D (δ k))
        (Measure.haar : Measure Nd) (μC k) (ν k))
      (νΓ : ∀ k, Measure (LeftQuotient
        ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))))
      (_hνΓ : ∀ k, IsCompatible
        ((rationalNormOneSubgroup F Gd).subgroupOf (divisionNormOneFibreCentralizer D (δ k)))
        (μC k) Measure.count (νΓ k))
      (_hsign : ∀ k, HasAlgebraChartTwistedData D S fLocal μreal (δ k)),
      (∀ k, (Function.support (divisionNormOneFibreClassWeight D (δ k) (ν k)
          (canonicalNormOneTest F Gd hG f))).Finite) ∧
        t = ∑ k ∈ divisionFibreRepresentatives D δ r.representative,
          ((νΓ k Set.univ).toReal : ℂ) *
            ((∑ᶠ q, divisionNormOneFibreClassWeight D (δ k) (ν k)
              (canonicalNormOneTest F Gd hG f) q) / 2)
 := by
  obtain ⟨δ, hreg, hδ⟩ := exists_regular_fibres_of_hasRegularTwistedNormSupport D p tp hG f hsupp r
  refine ⟨δ, hreg, hδ, ?_⟩
  intro _ _ _ _ _ μCj _ _ _ νC νD hνC hνD μC _ _ _ ν hν νΓ hνΓ hsign
  exact canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half_of_algebraChart D hdiv hG S fLocal
    U f hf μreal t r hexp δ hδ μCj νC νD hνC hνD μC ν hν νΓ hνΓ hsign

end Langlands.Shimura.HarrisClozel
