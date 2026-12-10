import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCovolumeFactorization
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricTermDecomposition

/-! # Cancellation of the compact real mass in an elliptic geometric term -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzReal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

private theorem orbitalIntegral_mul_centralizerMass
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (x : G) (m : Measure G) [m.IsHaarMeasure]
    (μ : Measure (twistedCentralizer (MonoidHom.id G) x)) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (hfin : μ Set.univ ≠ ⊤)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) x)))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id G) x) m μ ν)
    (f : G → ℂ) (hf : Continuous f) :
    ((μ Set.univ).toReal : ℂ) * orbitalIntegral x ν f =
      ∫ g : G, f (g⁻¹ * x * g) ∂m := by
  let Z := twistedCentralizer (MonoidHom.id G) x
  let c := μ Set.univ
  have hc : c ≠ 0 := isOpen_univ.measure_ne_zero μ Set.univ_nonempty
  have hnorm : IsNormalizingFunction Z μ (fun _ => c⁻¹) :=
    ⟨measurable_const, fun _ => (lintegral_const c⁻¹).trans (ENNReal.inv_mul_cancel hc hfin)⟩
  let B := twistedOrbitFunction (MonoidHom.id G) x f
  have hB : Continuous B := by
    apply continuous_quot_lift
    exact hf.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have h := hν.integral_eq_integral_smul_comp (isClosed_twistedCentralizer_id x)
    hnorm hB.stronglyMeasurable.aestronglyMeasurable
  change (∫ q, B q ∂ν) = ∫ g : G, (c⁻¹).toReal • f (g⁻¹ * x * g) ∂m at h
  change (c.toReal : ℂ) * (∫ q, B q ∂ν) = _
  rw [h, ENNReal.toReal_inv, integral_smul, ← Complex.real_smul, smul_smul,
    mul_inv_cancel₀ (ENNReal.toReal_ne_zero.mpr ⟨hc, hfin⟩), one_smul]

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n} {p : ℕ} [Fact p.Prime]
  {a : RegularRationalStableClass D}

local notation "σ" => D.rationalInvolution
local notation "Fp" => BaseField p
local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gp" => (σ).Points Fp
local notation "Gaway" => (σ).PrimeToPoints p
local notation "γr" x:max => (σ).diagonalPoints ℝ x
local notation "γ₁" x:max => normalized σ (γr x)
local notation "γf" x:max => (σ).finiteAdelicDiagonal x
local notation "γp" x:max => (localSplit p σ (γf x)).1
local notation "γaway" x:max => (localSplit p σ (γf x)).2
local notation "Cp" x:max => twistedCentralizer (MonoidHom.id Gp) (γp x)
local notation "Caway" x:max => twistedCentralizer (MonoidHom.id Gaway) (γaway x)
local notation "τ" x:max => (σ).similitudeCentralizerInvolution x

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace in
set_option maxHeartbeats 1600000 in
/-- With compact real reference slice, the elliptic summand is the finite
covolume times the real ambient conjugacy average and finite orbital integrals. -/
abbrev RegularGeometricEllipticTermStatement
    (M : RegularStableCentralizerMeasures D a p) (γ : (σ).similitudes) : Prop :=
  ∀ [SecondCountableTopology Gf] [CompactSpace (τ M.reference).realSlice]
    (Q : FiniteCentralizerQuotient (τ M.reference) M.finite.product)
    (m₁ : Measure G₁) (mp : Measure Gp) (maway : Measure Gaway)
    [m₁.IsHaarMeasure] [mp.IsHaarMeasure] [maway.IsHaarMeasure],
    let m := realFiniteAmbientMeasure m₁ (splitFiniteAmbientMeasure p mp maway)
    m.IsMulRightInvariant →
    ∀ d : RegularGeometricOrbitalData D M m γ,
    d.measures.rational Set.univ = M.rational Set.univ →
    let μp := M.finite.atP.map
      ((d.transport.pointsContinuousEquiv Fp).trans (centralizerAtPContinuousEquiv p γ))
    let μaway := M.finite.away.map
      ((d.transport.pointsContinuousEquiv (PrimeToFiniteAdeles p)).trans
        (centralizerAwayContinuousEquiv p γ))
    μp.IsHaarMeasure ∧ μaway.IsHaarMeasure ∧
      ∃ (hp : μp.IsMulRightInvariant) (haway : μaway.IsMulRightInvariant),
        letI := hp
        letI := haway
        ∃ (νp : Measure (LeftQuotient (Cp γ))) (νaway : Measure (LeftQuotient (Caway γ))),
          IsCompatible (Cp γ) mp μp νp ∧ IsCompatible (Caway γ) maway μaway νaway ∧
            ∀ (fInf : (σ).Points ℝ → ℂ), Continuous fInf →
              ∀ (fp : Gp → ℂ) (faway : Gaway → ℂ),
                d.measures.term
                  (orbitTest σ fInf (fun x =>
                    fp (localSplit p σ x).1 * faway (localSplit p σ x).2) γ) =
                  (Q.covolume : ℂ) *
                    ((∫ g : G₁, orbitalTest D (γr γ) fInf (g⁻¹ * (γ₁ γ) * g) ∂m₁) *
                      orbitalIntegral (γp γ) νp fp * orbitalIntegral (γaway γ) νaway faway)

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace in
set_option maxHeartbeats 1600000 in
omit [IsScalarTower E K A] in
theorem regularGeometricEllipticTerm (M : RegularStableCentralizerMeasures D a p)
    {γ : (σ).similitudes} :
    RegularGeometricEllipticTermStatement M γ := by
  intro _ _ Q m₁ mp maway _ _ _ m hamb d hrational μp μaway
  obtain ⟨hμ₁, hμp, hμaway, h₁, hp, haway, ν₁, νp, νaway, hν₁, hνp, hνaway, hterm⟩ :=
    regularGeometricTermDecomposition M m₁ mp maway hamb d
  refine ⟨hμp, hμaway, hp, haway, νp, νaway, hνp, hνaway, ?_⟩
  intro fInf hfInf fp faway
  let : IsSimpleRing A := D.simple
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let := M.realHaar
  let : M.finite.product.IsHaarMeasure := M.finite.haar
  let e := d.transport.realSliceEquiv.trans (centralizerSliceEquiv σ γ)
  let μ₁ := M.real.map e
  let : μ₁.IsHaarMeasure := hμ₁
  let : μ₁.IsMulRightInvariant := h₁
  have hmass : μ₁ Set.univ = M.real Set.univ := by
    have he : Measurable (e : _ → _) := e.continuous.measurable
    change (M.real.map (e : _ → _)) Set.univ = _
    rw [Measure.map_apply he MeasurableSet.univ, Set.preimage_univ]
  have hrealFin : M.real Set.univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  have hcovol := sliceCovolumeFactorization (τ M.reference)
    M.real M.finite.product M.rational Q M.rationalCompatible
  have htest : Continuous (orbitalTest D (γr γ) fInf) :=
    hfInf.comp (continuous_const.mul continuous_subtype_val)
  have havg := orbitalIntegral_mul_centralizerMass (γ₁ γ) m₁ μ₁
    (by simpa only [hmass] using hrealFin) ν₁ hν₁ (orbitalTest D (γr γ) fInf) htest
  rw [hmass] at havg
  rw [hterm fInf fp faway, hrational, hcovol, ENNReal.toReal_mul, Complex.ofReal_mul,
    FiniteCentralizerQuotient.covolume, ← havg]
  ring

end Langlands.Shimura.KottwitzGlobal
