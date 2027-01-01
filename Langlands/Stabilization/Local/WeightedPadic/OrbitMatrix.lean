import Langlands.Stabilization.Local.WeightedPadic.OrbitChambers

/-! # Matrix coefficients of an ordinary orbit before summation -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open GMFamily Endoscopy.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (X : SourceSpace F)

/-- Truncation regions on the quotient by the fixed center. -/
structure OrbitWindow where
  Λ : Type
  [group : AddCommGroup Λ]
  v : Λ
  d : ℕ
  Y : Λ →+ (Fin d → ℂ)
  region : ℕ → Λ → Set (rationalPoints X.G ⧸ fixedCenter X)
  compact : ∀ k x, IsCompact (region k x)
  exhaustive : ∀ k x (C : Set (rationalPoints X.G ⧸ fixedCenter X)), IsCompact C →
    ∀ᶠ n : ℕ in atTop, C ⊆ region k (x + n • v)

attribute [instance] OrbitWindow.group

/-- Integration of an entry of the two matrices against a coefficient product.
The kernel includes the density and the character on the outer variable. -/
structure OrbitMatrix where
  Ω : Type
  [meas : MeasurableSpace Ω]
  dm : Measure Ω
  I : Type
  J : Type
  A : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] I →₀ (Ω → ℂ)
  B : SchwartzBruhat (rationalPoints X.G) →ₗ[ℂ] J →₀ (Ω → ℂ)
  kernel : I → J → (rationalPoints X.G ⧸ fixedCenter X) → Ω → ℂ
  integrable : ∀ h f i j q, Integrable
    (fun w => A h i w * star (B f j w) * kernel i j q w) dm
  continuous : ∀ h f i j, Continuous (fun q =>
    ∫ w, A h i w * star (B f j w) * kernel i j q w ∂dm)

attribute [instance] OrbitMatrix.meas

variable {X}

def OrbitMatrix.entry (D : OrbitMatrix X) (h f : SchwartzBruhat (rationalPoints X.G))
    (i : D.I) (j : D.J) (q : rationalPoints X.G ⧸ fixedCenter X) : ℂ :=
  ∫ w, D.A h i w * star (D.B f j w) * D.kernel i j q w ∂D.dm

/-- A pair of scalar chamber families for each pair of matrix entries.
The face and trace comparisons use one slot each. -/
structure OrbitMatrixFamily (D : OrbitMatrix X) (M : SourceSpace F) (L : SourceLevi X M)
    (τ : TemperedOmega.{u} M) (w : D.Ω) where
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [finite : FiniteDimensional ℝ E]
  R : Finset E
  a : Submodule ℝ E
  roots : IsRootSet R
  levi : IsLeviSpace R a
  c : D.I → Finset E → StrongDual ℝ a → ℂ
  d : D.J → Finset E → StrongDual ℝ a → ℂ
  family : ∀ i, IsFamily R a (c i)
  dual : ∀ j, IsFamily R a (fun P z => star (d j P z))
  trace : ∀ P ∈ parabolics R a, ∀ f,
    ∑ j ∈ (D.B f).support, D.B f j w * d j P 0 =
      τ.trace (L.L.chart.constantTest X.D.ω X.D.continuous f)
  face : ∀ Q ∈ faces R a, Q ≠ ∅ → ∃ (N : SourceSpace F) (U : SourceLevi X N),
    U.L.IsProper ∧ ∃ b : Distribution (rationalPoints N.G), ∀ h,
      Tendsto (fun z => ∑ i ∈ (D.A h).support, D.A h i w * cQM R a (c i) Q z)
        (𝓝[weightRegular (leviRoots R Q) a] 0)
        (𝓝 (b (U.L.chart.constantTest X.D.ω X.D.continuous h)))

attribute [instance] OrbitMatrixFamily.norm OrbitMatrixFamily.inner OrbitMatrixFamily.finite

variable {D : OrbitMatrix X} {M : SourceSpace F} {L : SourceLevi X M}
  {τ : TemperedOmega.{u} M} {w : D.Ω}

/-- The contribution of two entries to a single zero frequency. -/
def OrbitMatrixFamily.pair (C : OrbitMatrixFamily D M L τ w)
    (h f : SchwartzBruhat (rationalPoints X.G)) (i : D.I) (j : D.J) : ℂ :=
  D.A h i w * star (D.B f j w) *
    familyZeroValue C.R C.a (familyMul C.a (C.c i) (fun P z => star (C.d j P z)))

/-- One compact parameter family in the zero-frequency calculation. -/
structure OrbitMatrixTerm (D : OrbitMatrix X) where
  T : Type
  [top : TopologicalSpace T]
  [t2 : T2Space T]
  [compact : CompactSpace T]
  [meas : MeasurableSpace T]
  [borel : BorelSpace T]
  dm : Measure T
  [finite : IsFiniteMeasure dm]
  point : T → D.Ω
  M : SourceSpace F
  L : SourceLevi X M
  admissible : AdmissibleCharacter M
  τ : T → TemperedOmega.{u} M
  C : ∀ t, OrbitMatrixFamily D M L (τ t) (point t)
  continuous : ∀ h f i j, Continuous (fun t => (C t).pair h f i j)

attribute [instance] OrbitMatrixTerm.top OrbitMatrixTerm.t2 OrbitMatrixTerm.compact
  OrbitMatrixTerm.meas OrbitMatrixTerm.borel OrbitMatrixTerm.finite

/-- A finite polynomial-exponential expansion with a prescribed limiting constant. -/
def OrbitWindow.Expansion (W : OrbitWindow X) (J : ℕ → W.Λ → ℂ) (b : ℂ) : Prop :=
  ∃ p : ℕ → AddChar W.Λ ℂ →₀ MvPolynomial (Fin W.d) ℂ,
    Tendsto (fun k => MvPolynomial.eval 0 (p k 1)) atTop (𝓝 b) ∧
    ∀ k x, Tendsto (fun n : ℕ =>
      let y := x + n • W.v
      J k y - ∑ χ ∈ (p k).support, χ y * MvPolynomial.eval (W.Y y) (p k χ)) atTop (𝓝 0)

open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- The analytic matrix coefficient problem, with a common truncation region. -/
def OrbitMatrixAsymptotics : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∀ m : OrbitMeasure X.D.dg (fixedCenter X),
      ∃ W : OrbitWindow X,
        letI : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
        let e := Induction.quotientInversion (fixedCenter X)
        ∀ (s : RationalSourceFourierData.{0,0} X.G)
          (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar),
          ∃ (D : OrbitMatrix X) (n : ℕ) (U : Fin n → OrbitMatrixTerm.{u} D),
          ∀ h f : SchwartzBruhat (rationalPoints X.G),
            (s.fourierFamily (rationalSchwartzOfTestFunction s.compact.isOpen
              s.compact_isCompact s.iwasawa s.embedding h) t = 0 → D.A h = 0) ∧
            (∀ q : rationalPoints X.G ⧸ fixedCenter X, (∫ y, star (f y) *
              ((X.D.ω q.out : ℂ) * orbitCharacter X s t h ((rationalTwist X.α).conj q.out y)) ∂X.D.dg) =
              ∑ i ∈ (D.A h).support, ∑ j ∈ (D.B f).support, D.entry h f i j q) ∧
            ∀ i j, W.Expansion
              (fun k x => ∫ q in W.region k x, D.entry h f i j q ∂m.ν.map e)
              (∑ l, ∫ r, ((U l).C r).pair h f i j ∂(U l).dm)

/-- Contract the matrices in the two test slots and sum their expansions. -/
def OrbitMatrixReduction : Prop := OrbitMatrixAsymptotics.{u} → OrbitChambers.{u}

#check OrbitMatrixAsymptotics
#check OrbitMatrixReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
