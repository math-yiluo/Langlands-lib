import Langlands.Shimura.Unitary.HarrisClozelFibreTraceExpansion
import Langlands.Shimura.Unitary.HarrisClozelSignOrbitalAverage

/-! # Sign invariance of the fibre orbital integrals of canonical norm-one tests

For the canonical norm-one average of a factored test on the Harris division group, the real
sign translation preserves the orbital integrals of a regular twisted norm fibre, computed with
quotient measures carried from the fibre centralizer, once the real-place and adelic data at
each point of the fibre are available. With these data on every fibre, the twisted geometric
expansion of the canonical norm-one test is a sum over the fibres. Each fibre contributes the
volume of the quotient of its centralizer by the rational points of the centralizer, times half
the total class weight of the fibre. -/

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
local notation "Γ" => rationalNormOneSubgroup F Gd
local notation "θ" => (divisionAdelicInvolution D).toMonoidHom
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

section Point

variable (δ : Aˣ) [hreg : Fact (IsRegular F A (D.involution.twistedNorm δ))]
  (w : NumberField.InfinitePlace (regularNormFixedField D.toSecondKindInvolution δ))
  (v : NumberField.InfinitePlace F)
  (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
  (τ : AlgebraInvolution ℝ (MatrixAlgebra n))

local notation "loc" => (fun z : AG => e (atPlace F Gd (.inl v) z))
local notation "θ₁" => (matrixTwistHom τ)

/-- **The sign data at a point of a regular twisted norm fibre.** For a norm-one point `x` of
the twisted norm fibre of `δ`, the data under which the real sign translation at `w` preserves
the orbital integral at `x` of the canonical norm-one average of `f`: the twisted norm of the
real component of `x` is regular; its real twisted centralizer carries a right-invariant Haar
measure `μC₁` with a quotient measure compatible with `μreal`, and `μC₁` has a trace density
`c` on the twisted centralizer Lie algebra; and the full adelic twisted centralizer of `x`
carries a right-invariant Haar measure `μF`, matched with `μC` through the norm-one centralizer
equivalence, with a quotient measure `νF` compatible with Haar measure on which the orbit
functions of `f` at `x` and at its sign translate are integrable. -/
def DivisionFibreSignData (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (μreal : Measure (ComplexGroup n)) (f : C_c(AG, ℂ))
    (μC : Measure (divisionNormOneFibreCentralizer D δ)) (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ)) :
    Prop :=
  ClozelRealPlace.IsRegular (τ.twistedNorm (loc x.val)) ∧
  (∃ (μC₁ : Measure (twistedCentralizer θ₁ (loc x.val))) (_ : μC₁.IsHaarMeasure)
      (_ : μC₁.IsMulRightInvariant)
      (ν₁ : Measure (LeftQuotient (twistedCentralizer θ₁ (loc x.val)))) (c : ℝ),
      IsCompatible (twistedCentralizer θ₁ (loc x.val)) μreal μC₁ ν₁ ∧
      HasTraceDensity μC₁ (fun a => (a.val : MatrixAlgebra n))
        (twistedCentralizerLie τ (loc x.val)) c) ∧
  ∃ (μF : Measure (twistedCentralizer θ x.val)) (_ : μF.IsHaarMeasure)
      (_ : μF.IsMulRightInvariant) (νF : Measure (LeftQuotient (twistedCentralizer θ x.val))),
    IsCompatible (twistedCentralizer θ x.val) (Measure.haar : Measure AG) μF νF ∧
    MeasurePreserving (divisionNormOneCentralizerEquiv D hdiv hG x)
      (transportOrbitSubgroupMeasure
        (divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx) μC) μF ∧
    Integrable (twistedOrbitFunction θ x.val f) νF ∧
    Integrable (twistedOrbitFunction θ (divisionRegularNormSignUnit D δ w * x).val f)
      (transportOrbitQuotientMeasure
        (divisionRegularNormSignUnit_mul_fullTwistedCentralizer D δ w x hx) νF)

/-- **Sign invariance of a fibre orbital integral of a canonical norm-one test.** Let `f` be
a factored test whose real component at the complex place `v` above the real place of `E`
below `w` has elliptic twisted orbital integrals, and let `μC` and `ν` be compatible measures
on the fibre centralizer and on its quotient of `Nd`. At a point `x` of the regular twisted norm
fibre of `δ` with the sign data, the real sign translation at `w` preserves the fibre orbital
integral of the canonical norm-one average of `f`. -/
theorem divisionNormOneFibreOrbitalIntegral_signUnit_mul_canonical
    (hdiv : D.IsDivision) (hG : IsConnectedReductive Gd)
    (he : ∀ a : PlaceGroupPoints F Gd (.inl v),
      e (divisionRealPlaceInvolution D v a) = τ.inverseUnits (e a))
    (hv : v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w)
    (S : Finset (Place F)) (hi : (.inl v : Place F) ∈ S)
    (fLocal : (j : Place F) → PlaceGroupPoints F Gd j → ℂ)
    (U : (j : Place F) → Subgroup (PlaceGroupPoints F Gd j))
    (f : C_c(AG, ℂ)) (hf : IsAdelicFactorization F S fLocal U f)
    (μreal : Measure (ComplexGroup n)) [μreal.IsHaarMeasure]
    (hφ : HasEllipticTwistedOrbitalIntegrals τ μreal (fLocal (.inl v) ∘ e.symm))
    (μC : Measure (divisionNormOneFibreCentralizer D δ)) [μC.IsHaarMeasure]
    [μC.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (divisionNormOneFibreCentralizer D δ)))
    (hν : IsCompatible (divisionNormOneFibreCentralizer D δ) (Measure.haar : Measure Nd) μC ν)
    (x : Nd)
    (hx : (s).twistedNorm (coord x.val) = (s).twistedNorm (baseChangeUnit (Adeles E) δ))
    (hdata : DivisionFibreSignData D δ w v e τ hdiv hG μreal f μC x hx) :
    divisionNormOneFibreOrbitalIntegral D δ ν (canonicalNormOneTest F Gd hG f)
        (divisionRegularNormSignUnit D δ w * x)
        (divisionRegularNormSignUnit_mul_twistedNorm D δ w x hx) =
      divisionNormOneFibreOrbitalIntegral D δ ν (canonicalNormOneTest F Gd hG f) x hx := by
  obtain ⟨hr, ⟨μC₁, _, _, ν₁, c, hν₁, hdensity⟩, μF, _, _, νF, hνF, hE, hfx, hfy⟩ := hdata
  have hCx := divisionNormOne_twistedCentralizer_eq_fibreCentralizer D δ x hx
  let : (transportOrbitSubgroupMeasure hCx μC).IsHaarMeasure :=
    transportOrbitSubgroupMeasure_isHaarMeasure hCx μC
  let : (transportOrbitSubgroupMeasure hCx μC).IsMulRightInvariant :=
    transportOrbitSubgroupMeasure_isMulRightInvariant hCx μC
  have hνN := isCompatible_transportOrbitMeasures hCx (Measure.haar : Measure Nd) μC ν hν
  have h := divisionRegularNormSignUnit_mul_canonicalNormOneOrbitalIntegral D δ w x v e τ
    hdiv hG he hx hv S hi fLocal U f hf μreal hφ hr μC₁ ν₁ hν₁ c hdensity μF νF hνF
    (transportOrbitSubgroupMeasure hCx μC) hE (transportOrbitQuotientMeasure hCx ν) hνN hfx hfy
  unfold divisionNormOneFibreOrbitalIntegral
  rw [h, transportOrbitQuotientMeasure_trans]

end Point

/-- **The twisted geometric expansion of a canonical norm-one test by regular norm fibres.**
Let `f` be a factored test on the Harris division group, `r` the contributing rational twisted
classes of its canonical norm-one average, with geometric expansion of value `t` for Haar
measure on `Nd`. Let `δ k` be units with regular twisted norm such that `r k` lies in the
twisted norm fibre of `δ k`. Assume that for each `k` there are a real place `w` of the fixed
field of `δ k`, a complex place `v` of `F` above the real place of `E` below `w` lying in the
factorization set, a chart `e` of the real component and a real involution `τ` intertwining the
division involution, such that the real component of `f` has elliptic twisted orbital integrals
and every point of the fibre of `δ k` has the sign data. Then the class weights of each fibre
have finite support, and `t` is the sum over the least fibre indices `k` of the volume of
`(Γ ∩ C_k) \ C_k` times half the total class weight of the fibre of `δ k`. Here `C_k` is the
fibre centralizer and `Γ` the rational norm-one subgroup. -/
theorem canonicalSimpleTraceGeometricExpansion_eq_sum_fibre_half (hdiv : D.IsDivision)
    (hG : IsConnectedReductive Gd) (S : Finset (Place F))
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
    (hsign : ∀ k, ∃ (w : NumberField.InfinitePlace
        (regularNormFixedField D.toSecondKindInvolution (δ k)))
      (v : NumberField.InfinitePlace F)
      (e : PlaceGroupPoints F (divisionGroup (E := F) (A := A)) (.inl v) ≃ₜ* ComplexGroup n)
      (τ : AlgebraInvolution ℝ (MatrixAlgebra n)),
      w.IsReal ∧ (∀ a : PlaceGroupPoints F Gd (.inl v),
        e (divisionRealPlaceInvolution D v a) = τ.inverseUnits (e a)) ∧
      v.comap (algebraMap E F) = infinitePlaceBelow (K := E) w ∧ (.inl v : Place F) ∈ S ∧
      HasEllipticTwistedOrbitalIntegrals τ μreal (fLocal (.inl v) ∘ e.symm) ∧
      ∀ (x : Nd) (hx : (s).twistedNorm (coord x.val) =
          (s).twistedNorm (baseChangeUnit (Adeles E) (δ k))),
        DivisionFibreSignData D (δ k) w v e τ hdiv hG μreal f (μC k) x hx) :
    (∀ k, (Function.support (divisionNormOneFibreClassWeight D (δ k) (ν k)
        (canonicalNormOneTest F Gd hG f))).Finite) ∧
      t = ∑ k ∈ divisionFibreRepresentatives D δ r.representative,
        ((νΓ k Set.univ).toReal : ℂ) *
          ((∑ᶠ q, divisionNormOneFibreClassWeight D (δ k) (ν k)
            (canonicalNormOneTest F Gd hG f) q) / 2) := by
  refine simpleTraceGeometricExpansion_eq_sum_fibre_half D (Measure.haar : Measure Nd)
    (canonicalNormOneTest F Gd hG f) hdiv hG t r hexp δ hδ μCj νC νD hνC hνD μC ν hν νΓ hνΓ
    fun k => ?_
  obtain ⟨w, v, e, τ, hw, he, hv, hi, hφ, hdata⟩ := hsign k
  exact ⟨w, hw, fun x hx => divisionNormOneFibreOrbitalIntegral_signUnit_mul_canonical D (δ k)
    w v e τ hdiv hG he hv S hi fLocal U f hf μreal hφ (μC k) (ν k) (hν k) x hx (hdata x hx)⟩

end Division

end Langlands.Shimura.HarrisClozel
