import Langlands.Shimura.PEL.HarrisKottwitzFiniteCentralizerHaarFactors
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricNormalization
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricOrbitalFactorization
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularGeometricQuotientExistence
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularRealOrbitalVanishing

/-! # The factors of a regular geometric summand -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzReal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (p : ℕ) [Fact p.Prime]

local notation "σ" => D.rationalInvolution
local notation "Fp" => BaseField p
local notation "G₁" => normOne σ
local notation "Gf" => (σ).FiniteAdelicPoints
local notation "Gp" => (σ).Points Fp
local notation "Gaway" => (σ).PrimeToPoints p

variable {D p} {a : RegularRationalStableClass D}

local notation "γr" x:max => (σ).diagonalPoints ℝ x
local notation "γ₁" x:max => normalized σ (γr x)
local notation "γf" x:max => (σ).finiteAdelicDiagonal x
local notation "γp" x:max => (localSplit p σ (γf x)).1
local notation "γaway" x:max => (localSplit p σ (γf x)).2
local notation "C₁" x:max => twistedCentralizer (MonoidHom.id G₁) (γ₁ x)
local notation "Cp" x:max => twistedCentralizer (MonoidHom.id Gp) (γp x)
local notation "Caway" x:max => twistedCentralizer (MonoidHom.id Gaway) (γaway x)

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace in
/-- The transported centralizer measures admit compatible quotient measures,
and with these quotients the geometric term factors at the three places. -/
abbrev RegularGeometricTermDecompositionStatement
    (M : RegularStableCentralizerMeasures D a p) (γ : (σ).similitudes) : Prop :=
  ∀ [SecondCountableTopology Gf]
    (m₁ : Measure G₁) (mp : Measure Gp) (maway : Measure Gaway)
    [m₁.IsHaarMeasure] [mp.IsHaarMeasure] [maway.IsHaarMeasure],
    let m := realFiniteAmbientMeasure m₁ (splitFiniteAmbientMeasure p mp maway)
    m.IsMulRightInvariant →
    ∀ d : RegularGeometricOrbitalData D M m γ,
    let μ₁ := M.real.map (d.transport.realSliceEquiv.trans (centralizerSliceEquiv σ γ))
    let μp := M.finite.atP.map
      ((d.transport.pointsContinuousEquiv Fp).trans (centralizerAtPContinuousEquiv p γ))
    let μaway := M.finite.away.map
      ((d.transport.pointsContinuousEquiv (PrimeToFiniteAdeles p)).trans
        (centralizerAwayContinuousEquiv p γ))
    μ₁.IsHaarMeasure ∧ μp.IsHaarMeasure ∧ μaway.IsHaarMeasure ∧
      ∃ (h₁ : μ₁.IsMulRightInvariant) (hp : μp.IsMulRightInvariant)
        (haway : μaway.IsMulRightInvariant),
        letI := h₁
        letI := hp
        letI := haway
        ∃ (ν₁ : Measure (LeftQuotient (C₁ γ))) (νp : Measure (LeftQuotient (Cp γ)))
          (νaway : Measure (LeftQuotient (Caway γ))),
          IsCompatible (C₁ γ) m₁ μ₁ ν₁ ∧ IsCompatible (Cp γ) mp μp νp ∧
            IsCompatible (Caway γ) maway μaway νaway ∧
              ∀ (fInf : (σ).Points ℝ → ℂ) (fp : Gp → ℂ) (faway : Gaway → ℂ),
                d.measures.term
                  (orbitTest σ fInf (fun x =>
                    fp (localSplit p σ x).1 * faway (localSplit p σ x).2) γ) =
                  ((d.measures.rational Set.univ).toReal : ℂ) *
                    (orbitalIntegral (γ₁ γ) ν₁ (orbitalTest D (γr γ) fInf) *
                      orbitalIntegral (γp γ) νp fp * orbitalIntegral (γaway γ) νaway faway)

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace in
omit [IsScalarTower E K A] in
theorem regularGeometricTermDecomposition (M : RegularStableCentralizerMeasures D a p)
    {γ : (σ).similitudes} :
    RegularGeometricTermDecompositionStatement M γ := by
  intro _ m₁ mp maway _ _ _ m hamb d μ₁ μp μaway
  obtain ⟨hpHaar, haHaar, hpSigma, haSigma⟩ := M.finite.haarFactors
  let := M.realHaar
  let := hpHaar
  let := haHaar
  let := hpSigma
  let := haSigma
  let hμ₁ : μ₁.IsHaarMeasure :=
    (d.transport.realSliceEquiv.trans (centralizerSliceEquiv σ γ)).isHaarMeasure_map M.real
  let hμp : μp.IsHaarMeasure :=
    ((d.transport.pointsContinuousEquiv Fp).trans
      (centralizerAtPContinuousEquiv p γ)).isHaarMeasure_map M.finite.atP
  let hμaway : μaway.IsHaarMeasure :=
    ((d.transport.pointsContinuousEquiv (PrimeToFiniteAdeles p)).trans
      (centralizerAwayContinuousEquiv p γ)).isHaarMeasure_map M.finite.away
  have hnorm : d.measures.centralizer = realFiniteCentralizerMeasure γ μ₁
      (splitFiniteCentralizerMeasure p (γf γ) μp μaway) :=
    d.centralizer_eq.trans (regularGeometricCentralizerNormalization d.transport p
      M.real M.finite.atP M.finite.away)
  have hcent : (realFiniteCentralizerMeasure γ μ₁
      (splitFiniteCentralizerMeasure p (γf γ) μp μaway)).IsMulRightInvariant :=
    hnorm ▸ d.measures.rightInvariant
  obtain ⟨h₁, hp, haway, ⟨ν₁, hν₁⟩, ⟨νp, hνp⟩, ⟨νaway, hνaway⟩⟩ :=
    regularGeometricQuotientExistence p γ m₁ mp maway μ₁ μp μaway hamb hcent
  let := h₁
  let := hp
  let := haway
  refine ⟨hμ₁, hμp, hμaway, h₁, hp, haway, ν₁, νp, νaway, hν₁, hνp, hνaway, ?_⟩
  exact regularGeometricOrbitalFactorization p γ m₁ mp maway μ₁ μp μaway
    ν₁ νp νaway hν₁ hνp hνaway d.measures hnorm

section NonElliptic

variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace
  orbitalQuotientMeasurableSpace orbitalQuotientBorelSpace in
omit [IsScalarTower ℚ K A] in
private theorem regularRealOrbitalVanishingBorel
    (m : Measure G₁) [m.IsHaarMeasure] (f : (σ).Points ℝ → ℂ)
    (hvan : HasRegularNonEllipticVanishing D C m f) (y : (σ).Points ℝ)
    (hreg : KottwitzReal.IsRegularSemisimple D C y) (hne : ¬ KottwitzReal.IsElliptic D C y)
    [MeasurableSpace (sliceCentralizer D y)] [BorelSpace (sliceCentralizer D y)]
    [MeasurableSpace (orbitalQuotient D y)] [BorelSpace (orbitalQuotient D y)]
    (μ : Measure (sliceCentralizer D y)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ν : Measure (orbitalQuotient D y))
    (hν : IsCompatible (sliceCentralizer D y) m μ ν) :
    orbitalIntegral (normalized σ y) ν (orbitalTest D y f) = 0 := by
  borelize (↥(sliceCentralizer D y)) (orbitalQuotient D y)
  exact regularRealOrbitalVanishing D C m f hvan y hreg hne μ ν hν

/-- In the regular nonelliptic case the real test forces the geometric
summand to vanish for any choice of the finite tests. -/
abbrev RegularGeometricTermVanishingStatement
    (M : RegularStableCentralizerMeasures D a p) (γ : (σ).similitudes) : Prop :=
  ∀ [SecondCountableTopology Gf]
    (m₁ : Measure G₁) (mp : Measure Gp) (maway : Measure Gaway)
    [m₁.IsHaarMeasure] [mp.IsHaarMeasure] [maway.IsHaarMeasure],
    let m := realFiniteAmbientMeasure m₁ (splitFiniteAmbientMeasure p mp maway)
    m.IsMulRightInvariant →
    ∀ (d : RegularGeometricOrbitalData D M m γ)
      (fInf : (σ).Points ℝ → ℂ),
      HasRegularNonEllipticVanishing D C m₁ fInf →
      KottwitzReal.IsRegularSemisimple D C (γr γ) → ¬ KottwitzReal.IsElliptic D C (γr γ) →
      ∀ (fp : Gp → ℂ) (faway : Gaway → ℂ),
        d.measures.term
          (orbitTest σ fInf (fun x => fp (localSplit p σ x).1 * faway (localSplit p σ x).2) γ) = 0

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace
  orbitalQuotientMeasurableSpace orbitalQuotientBorelSpace in
theorem regularGeometricTermVanishing (M : RegularStableCentralizerMeasures D a p)
    {γ : (σ).similitudes} :
    RegularGeometricTermVanishingStatement C M γ := by
  intro _ m₁ mp maway _ _ _ m hamb d fInf hvan hreg hne fp faway
  obtain ⟨hHaar, _, _, h₁, _, _, ν₁, νp, νaway, hν₁, _, _, hterm⟩ :=
    regularGeometricTermDecomposition (γ := γ) M m₁ mp maway hamb d
  let := hHaar
  let := h₁
  rw [hterm fInf fp faway,
    regularRealOrbitalVanishingBorel C m₁ fInf hvan (γr γ) hreg hne _ ν₁ hν₁,
    zero_mul, zero_mul, mul_zero]

end NonElliptic

end Langlands.Shimura.KottwitzGlobal
