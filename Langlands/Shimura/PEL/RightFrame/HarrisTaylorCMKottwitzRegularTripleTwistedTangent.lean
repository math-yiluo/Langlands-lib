import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRationalRegularity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCentralizerTransport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularTripleFibres
import Langlands.Shimura.Unitary.KottwitzRegularTwistedGeometricHaar

/-! # Tangent normalization of the twisted factor of a regular count triple -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.CentralSimple Langlands.Global
open Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance] localPointsMeasurableSpace localPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower E K A] [IsScalarTower ℚ E A]
  [IsScalarTower ℚ K A] [Module.Finite ℚ A] {n p : ℕ} [Fact p.Prime]
  {D : CentralSimpleUnitaryData E K A n}

local notation "σ" => D.rationalInvolution
set_option hygiene false in
local notation "Fp" => BaseField p
private local instance (priority := high) : Algebra ℚ Fp :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ (rationalPrimePlace p)

local notation "G" => LocalPoints D.toSecondKindInvolution (rationalPrimePlace p)
local notation "L" => PadicAlgCl p
local notation "Geo" => GeometricPoints D.toSecondKindInvolution p
local notation "x" a:max => ((σ).diagonalPoints Fp a : G)
local notation "Zp" a:max => twistedCentralizer (MonoidHom.id G) (x a)
local notation "τ" a:max => (σ).similitudeCentralizerInvolution a
local notation "i" a:max => (σ).similitudeCentralizerPointsContinuousEquiv a Fp

private local instance (a : (σ).similitudes) : BorelSpace (Zp a) := Subtype.borelSpace _
private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

section Conjugation

variable {γ η : D.rationalInvolution.similitudes} (e : RegularCentralizerTransport D γ η)

private theorem transportCentralizerPoint {g : Geo} (hD : D.IsDivision)
    (hγ : IsRegularRational D γ)
    (hg : g * baseGeometricPoints (x γ) * g⁻¹ = baseGeometricPoints (x η))
    (z : (τ γ).Points Fp) :
    baseGeometricPoints ((i η) (e.pointsContinuousEquiv Fp z)).val =
      g * baseGeometricPoints ((i γ) z).val * g⁻¹ := by
  let : TopologicalSpace L := ⊥
  let u : Geo →* (L ⊗[ℚ] A)ˣ := ((σ).baseChange L).underlyingUnit
  let k := Units.map (changeCoefficients (A := A) (baseEmbedding p)).toMonoidHom
  let a := (σ).underlyingUnit γ
  let b := (σ).underlyingUnit η
  let d := extendUnit (F := ℚ) Fp e.conjugator
  have hd : extendUnit Fp b = d * extendUnit Fp a * d⁻¹ := by
    simpa only [a, b, d, extendUnit, _root_.map_mul, map_inv] using
      congrArg (extendUnit (F := ℚ) Fp) e.conjugates
  have hdL : extendUnit L b = k d * extendUnit L a * (k d)⁻¹ := by
    have hl (v : Aˣ) : k (extendUnit Fp v) = extendUnit L v := by
      apply Units.ext
      change changeCoefficients (baseEmbedding p) ((1 : Fp) ⊗ₜ[ℚ] (v : A)) = _
      rw [changeCoefficients_tmul, _root_.map_one]
      rfl
    simpa only [_root_.map_mul, map_inv, hl] using congrArg k hd
  have hgL : extendUnit L b = u g * extendUnit L a * (u g)⁻¹ := by
    have h : g * (σ).diagonalPoints L γ * g⁻¹ = (σ).diagonalPoints L η := by
      simpa only [baseGeometricPoints, pointsMap_diagonalPoints] using hg
    change u ((σ).diagonalPoints L η) = u g * u ((σ).diagonalPoints L γ) * (u g)⁻¹
    rw [← h, u.map_mul, u.map_mul, map_inv u]
  have hmap (y : G) : u (baseGeometricPoints y) = k y.val.1 := rfl
  let : IsSimpleRing A := D.simple
  apply ((σ).baseChange L).underlyingUnit_injective
    (Algebra.TensorProduct.includeLeft_injective (S := L) (algebraMap ℚ A).injective)
  have h := e.pointsContinuousEquiv_unit_eq_conj Fp hD hγ d hd z
  have h' := congrArg k h
  change k (((i η) (e.pointsContinuousEquiv Fp z)).val.1.1) =
    k (d * ((i γ) z).val.1.1 * d⁻¹) at h'
  rw [_root_.map_mul, _root_.map_mul, map_inv] at h'
  change u (baseGeometricPoints ((i η) (e.pointsContinuousEquiv Fp z)).val) =
    u (g * baseGeometricPoints ((i γ) z).val * g⁻¹)
  rw [u.map_mul, u.map_mul, map_inv u, hmap, hmap, h']
  let zL := (τ γ).pointsMap (baseEmbedding p) z
  have hz : u ((σ).similitudeCentralizerPointsContinuousEquiv γ L zL).val =
      k ((i γ) z).val.1.1 := by
    apply Units.ext
    change (σ).similitudeCentralizerInclusion γ L
        (changeCoefficients (baseEmbedding p) (z.val.1 : Fp ⊗[ℚ] _)) =
      changeCoefficients (baseEmbedding p)
        ((σ).similitudeCentralizerInclusion γ Fp (z.val.1 : Fp ⊗[ℚ] _))
    generalize (z.val.1 : Fp ⊗[ℚ] (σ).similitudeCentralizerAlgebra γ) = v
    induction v using TensorProduct.inductionOn with
    | tmul s w => rfl
    | add v w hv hw => simp only [map_add, hv, hw]
  rw [← hz]
  exact (e.pointsContinuousEquiv_unit_eq_conj L hD hγ (k d) hdL zL).symm.trans
    (e.pointsContinuousEquiv_unit_eq_conj L hD hγ (u g) hgL zL)

end Conjugation

variable {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  {T : TestDatum.{0, 0, 0, 0} c θ nfun j} {a : RegularRationalStableClass D}
  {t : KottwitzTriple D p T.extension.field.Carrier}
  {μaway : Measure (D.rationalInvolution.PrimeToPoints p)}
  {μext : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}

/-- The twisted centralizer Haar of a regular count triple is associated to the
reference tangent volume when its finite measure is transported from that reference. -/
abbrev RegularTripleTwistedTangentStatement (M : RegularStableCentralizerMeasures D a p)
    (I : RegularTripleOrbitalData T t μaway μext) (R : ReferenceCentralizerHaar (x M.reference)) :
    Prop :=
  D.IsDivision → IsRegularRational D M.reference →
    (σ).IsGeometricallyConjugate M.reference t.rational →
    ∀ e : RegularCentralizerTransport D M.reference t.rational,
      R.measure = M.finite.atP.map (i M.reference) →
      M.finite.atP.map (e.pointsContinuousEquiv Fp) = I.finite.atP →
      letI := T.extension.localData.topology
      letI := T.extension.localData.valuativeRel
      letI := T.extension.localData.localField
      R.volume.AssociatedTwistedHaar T t.delta (I.atP.centralizer ⟨t.delta, Set.mem_singleton _⟩)

set_option maxHeartbeats 1300000 in
theorem regularTripleTwistedTangent (M : RegularStableCentralizerMeasures D a p)
    (I : RegularTripleOrbitalData T t μaway μext) (R : ReferenceCentralizerHaar (x M.reference)) :
    RegularTripleTwistedTangentStatement M I R := by
  intro hD hγ hη e hR hfinite
  let := T.extension.localData.topology
  let := T.extension.localData.valuativeRel
  let := T.extension.localData.localField
  let : BorelSpace (twistedCentralizer T.twist t.delta) := Subtype.borelSpace _
  let f := (i M.reference).symm.trans ((e.pointsContinuousEquiv Fp).trans I.atPEquiv)
  obtain ⟨g, hg, hp⟩ := I.atPEquiv_spec
  have hconj : IsConj ((σ).diagonalPoints L M.reference) ((σ).diagonalPoints L t.rational) :=
    hη.overField
  obtain ⟨k, hk⟩ := isConj_iff.mp hconj
  have hk' : k * baseGeometricPoints (x M.reference) * k⁻¹ = baseGeometricPoints (x t.rational) := by
    simpa only [baseGeometricPoints, pointsMap_diagonalPoints] using hk
  have hgk : (g * k) * baseGeometricPoints (x M.reference) * (g * k)⁻¹ =
      T.extensionGeometricPoints (T.norm t.delta) := by
    rw [← hg, ← hk']
    group
  have hf (s : Zp M.reference) : T.extensionGeometricPoints (f s).val =
      (g * k) * baseGeometricPoints s.val * (g * k)⁻¹ := by
    let z := (i M.reference).symm s
    change T.extensionGeometricPoints (I.atPEquiv (e.pointsContinuousEquiv Fp z)).val = _
    rw [hp]
    change g * baseGeometricPoints ((i t.rational) (e.pointsContinuousEquiv Fp z)).val * g⁻¹ = _
    rw [transportCentralizerPoint e hD hγ hk' z,
      show (i M.reference) z = s from (i M.reference).apply_symm_apply s]
    group
  have hsep := separable_chart_of_isRegularSemisimple T.geometric
    ((rationalRegularityInCharts D M.reference hγ).2 p T.geometric)
  have h := regularTwistedGeometricHaarTransport T R f (g * k) hsep hgk hf
  have hmeasure : R.measure.map f = I.atP.centralizer ⟨t.delta, Set.mem_singleton _⟩ := by
    have h₁ : Measurable ((i M.reference).symm : _ → _) := (i M.reference).symm.continuous.measurable
    have h₂ : Measurable (e.pointsContinuousEquiv Fp : _ → _) :=
      (e.pointsContinuousEquiv Fp).continuous.measurable
    have h₃ : Measurable (I.atPEquiv : _ → _) := I.atPEquiv.continuous.measurable
    change R.measure.map ((I.atPEquiv ∘ e.pointsContinuousEquiv Fp) ∘ (i M.reference).symm) = _
    have hcancel : (M.finite.atP.map (i M.reference)).map (i M.reference).symm = M.finite.atP :=
      MeasurableEquiv.map_symm_map (i M.reference).toHomeomorph.toMeasurableEquiv
    rw [← Measure.map_map (h₃.comp h₂) h₁, hR, hcancel, ← Measure.map_map h₃ h₂,
      hfinite, I.finite_atP]
    exact MeasurableEquiv.map_map_symm I.atPEquiv.toHomeomorph.toMeasurableEquiv
  exact hmeasure ▸ h

end Langlands.Shimura.KottwitzGlobal
