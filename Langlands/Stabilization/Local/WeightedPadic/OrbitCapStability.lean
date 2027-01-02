import Langlands.Stabilization.Local.WeightedPadic.OrbitCartanWindow

/-! # Stability of entry expansions under moving-height cuts -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open Plancherel
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F}

/-- Support in finitely many moving heights for each individual integrated entry. -/
def OrbitMatrix.FiniteHeights (D : OrbitMatrix X) : Prop :=
  ∀ h f i j, ∃ E : Finset (rationalDiscreteValuationImage X.G),
    ∀ q, orbitMovingHeight X q ∉ E → D.entry h f i j q = 0

/-- Finite polynomial-exponential sums with no frequency in the auxiliary coordinate. -/
structure OrbitEntrySeries (C : OrbitCartan X) (D : OrbitMatrix X) where
  p : SchwartzBruhat (rationalPoints X.G) → SchwartzBruhat (rationalPoints X.G) →
    D.I → D.J → ℕ → AddChar C.window.Λ ℂ →₀ MvPolynomial (Fin C.window.d) ℂ
  unitary : ∀ h f i j k, ∀ χ ∈ (p h f i j k).support, ∀ y, ‖χ y‖ = 1
  trivialCap : ∀ h f i j k, ∀ χ ∈ (p h f i j k).support, ∀ b : ℤ, χ (0, b) = 1

/-- The ray estimate for the Cartan region before imposing the height cut. -/
def OrbitEntrySeries.OnFull {C : OrbitCartan X} {D : OrbitMatrix X}
    (S : OrbitEntrySeries C D) (m : OrbitMeasure X.D.dg (fixedCenter X)) : Prop :=
  letI : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
  let e := Induction.quotientInversion (fixedCenter X)
  ∀ h f i j k (x : C.window.Λ), Tendsto (fun n : ℕ =>
    let y := x + n • C.window.v
    (∫ q in C.frame.full k y.1, D.entry h f i j q ∂m.ν.map e) -
      ∑ χ ∈ (S.p h f i j k).support, χ y * MvPolynomial.eval (C.window.Y y) (S.p h f i j k χ))
    atTop (𝓝 0)

/-- Coefficients, stability and the ray remainder on the compact regions. -/
structure OrbitEntryExpansion (C : OrbitCartan X) (m : OrbitMeasure X.D.dg (fixedCenter X))
    (D : OrbitMatrix X) extends OrbitEntrySeries C D where
  finiteHeights : D.FiniteHeights
  stable :
    letI : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
    let e := Induction.quotientInversion (fixedCenter X)
    ∀ h f i j k x (E : Finset (rationalDiscreteValuationImage X.G)),
      (∀ q, orbitMovingHeight X q ∉ E → D.entry h f i j q = 0) →
      IntegrableOn (D.entry h f i j) (C.frame.full k x) (m.ν.map e) ∧
      (∫ q in C.frame.cut k x E, D.entry h f i j q ∂m.ν.map e) =
        ∫ q in C.frame.full k x, D.entry h f i j q ∂m.ν.map e
  remainder :
    letI : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
    let e := Induction.quotientInversion (fixedCenter X)
    ∀ h f i j k x, Tendsto (fun n : ℕ =>
      let y := x + n • C.window.v
      (∫ q in C.window.region k y, D.entry h f i j q ∂m.ν.map e) -
        ∑ χ ∈ (p h f i j k).support, χ y * MvPolynomial.eval (C.window.Y y) (p h f i j k χ))
      atTop (𝓝 0)

/-- The constant coefficient of the polynomial at the trivial character at level `k`. -/
def OrbitEntryExpansion.constant {C : OrbitCartan X} {m : OrbitMeasure X.D.dg (fixedCenter X)}
    {D : OrbitMatrix X} (P : OrbitEntryExpansion C m D)
    (h f : SchwartzBruhat (rationalPoints X.G)) (i : D.I) (j : D.J) (k : ℕ) : ℂ :=
  MvPolynomial.eval 0 (P.p h f i j k 1)

/-- The compact regions retain the same coefficients as the full Cartan regions. -/
def OrbitCapStability : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∀ (m : OrbitMeasure X.D.dg (fixedCenter X))
      (C : OrbitCartan X) (D : OrbitMatrix X), D.FiniteHeights →
      ∀ S : OrbitEntrySeries C D, S.OnFull m →
        ∃ P : OrbitEntryExpansion C m D, P.toOrbitEntrySeries = S

#check OrbitMatrix.FiniteHeights
#check OrbitEntrySeries.OnFull
#check OrbitEntryExpansion.constant
#check OrbitCapStability

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
