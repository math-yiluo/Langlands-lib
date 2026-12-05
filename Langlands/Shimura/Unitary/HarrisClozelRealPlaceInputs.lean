import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Shimura.Unitary.UnitaryTwistedNorm
import Langlands.Analysis.OperatorTrace
import Langlands.Analysis.Local.QuotientMeasure
import Langlands.Representation.Archimedean.SmoothVectors
import Langlands.Representation.FiniteVectors
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Instances.Matrix

/-!
# The real-place inputs of Clozel's stable descent

At a real place `v` of the totally real field, the descent of Clozel (1991), §4, compares the
twisted trace formula of `GL_n` over the CM field with the stable trace formula of the unitary
group. Its archimedean input is a pair of test functions: a function `φ` on `GL_n(ℂ)`, twisted by
`θ(x) = σ(x)⁻¹` for the involution `σ` of `M_n(ℂ)` whose unitary group is the real unitary group
`U`, and a function `f` on `U`. This file states the properties of such a pair that the descent
uses, at a real place where `U = U(n - 1, 1)` and at a real place where `U = U(n)` is compact.

The model is the one-factor matrix algebra `Unit → M_n(ℂ)` of the Harris charts
(`harrisArchimedeanInvolution n Unit ()` gives `U(n - 1, 1)`), with `GL_n(ℂ)` its group of units.
See `HarrisClozelRealPlaceInputs.md`.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Filter
open scoped InnerProductSpace ENNReal Topology ContDiff

set_option autoImplicit false

namespace Langlands.Shimura.ClozelRealPlace

open AlgebraInvolution Langlands.Archimedean Langlands.Analysis.OperatorIdeals
  Langlands.QuotientIntegration Langlands.TraceFormula

attribute [local instance 100] LieRing.ofAssociativeRing

variable (n : ℕ)

/-! ## The groups -/

/-- `M_n(ℂ)` as the one-factor matrix algebra `Unit → M_n(ℂ)` of the Harris models. -/
abbrev MatrixAlgebra : Type := Unit → Matrix (Fin n) (Fin n) ℂ

/-- `GL_n(ℂ)`, the group of units of `M_n(ℂ)`, with the topology of the units. -/
abbrev ComplexGroup : Type := (MatrixAlgebra n)ˣ

/-- The involution `X ↦ J X^* J` with `J = diag(1, …, 1, -1)`, whose unitary group is
`U(n - 1, 1)`. -/
abbrev noncompactInvolution : AlgebraInvolution ℝ (MatrixAlgebra n) :=
  harrisArchimedeanInvolution n Unit ()

/-- The involution `X ↦ X^*`, whose unitary group is the compact group `U(n)`. -/
abbrev compactInvolution : AlgebraInvolution ℝ (MatrixAlgebra n) :=
  AlgebraInvolution.pi fun _ : Unit => signatureAdjoint n n

variable {n}

/-- The matrix of a point of `GL_n(ℂ)`. -/
def matrixOf (g : ComplexGroup n) : Matrix (Fin n) (Fin n) ℂ := (g : MatrixAlgebra n) ()

/-- A point of `GL_n(ℂ)` is regular semisimple: its characteristic polynomial is separable. -/
def IsRegular (g : ComplexGroup n) : Prop := (matrixOf g).charpoly.Separable

/-- A point of `GL_n(ℂ)` is elliptic: its eigenvalues have absolute value `1`. For a regular
semisimple point of a real unitary group, this says that its centralizer is compact. -/
def IsElliptic (g : ComplexGroup n) : Prop :=
  ∀ z ∈ (matrixOf g).charpoly.roots, ‖z‖ = 1

/-! ## The measurable structures -/

private theorem isEmbedding_val :
    Topology.IsEmbedding (Units.val : ComplexGroup n → MatrixAlgebra n) := by
  refine Units.isEmbedding_val_mk' (f := fun x _ => (x ())⁻¹) (fun x hx => ?_) fun u => ?_
  · have hx' : IsUnit (x ()) := (Pi.isUnit_iff.mp hx) ()
    have hdet : (x ()).det ≠ 0 :=
      ((Matrix.isUnit_iff_isUnit_det (x ())).mp hx').ne_zero
    refine ContinuousAt.continuousWithinAt (continuousAt_pi.2 fun _ => ?_)
    show ContinuousAt (fun y : MatrixAlgebra n => (y ())⁻¹) x
    refine ContinuousAt.comp (f := fun p : MatrixAlgebra n => p ()) (x := x)
      (continuousAt_matrix_inv (x ()) ?_) (continuous_apply ()).continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  · funext i
    have h : (u : MatrixAlgebra n) i * (↑u⁻¹ : MatrixAlgebra n) i = 1 := by
      rw [← Pi.mul_apply, Units.mul_inv, Pi.one_apply]
    exact Matrix.inv_eq_right_inv h

/-- `GL_n(ℂ)` with its measurable structure induced from `M_n(ℂ)` is a Borel space. -/
theorem complexGroup_borelSpace : BorelSpace (ComplexGroup n) := by
  refine ⟨?_⟩
  change MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace (MatrixAlgebra n)) = _
  rw [BorelSpace.measurable_eq (α := MatrixAlgebra n), ← borel_comap,
    ← isEmbedding_val.isInducing.eq_induced]

attribute [local instance] complexGroup_borelSpace

/-- The Borel structure on a space of left cosets `H \ X`. -/
abbrev quotientMeasurableSpace {X : Type*} [Group X] [TopologicalSpace X] (H : Subgroup X) :
    MeasurableSpace (LeftQuotient H) :=
  borel _

attribute [local instance] quotientMeasurableSpace

theorem quotient_borelSpace {X : Type*} [Group X] [TopologicalSpace X] (H : Subgroup X) :
    BorelSpace (LeftQuotient H) :=
  ⟨rfl⟩

attribute [local instance] quotient_borelSpace

/-! ## Test functions -/

/-- A smooth compactly supported function on a group `X` of matrices: `f` has compact support
and is the restriction, along the matrix coordinates `coord`, of a smooth function of the
entries. -/
def IsTestFunction {X : Type*} [TopologicalSpace X] (coord : X → MatrixAlgebra n)
    (f : X → ℂ) : Prop :=
  HasCompactSupport f ∧ ∃ F : (Fin n → Fin n → ℂ) → ℂ, ContDiff ℝ ∞ F ∧
    ∀ x, f x = F fun i j => coord x () i j

/-- A function `f` on a group `X` is finite on both sides under a subgroup `K`: its translates
`x ↦ f(k x k')` with `k, k' ∈ K` span a finite-dimensional space. -/
def IsBiFinite {X : Type*} [Group X] (K : Subgroup X) (f : X → ℂ) : Prop :=
  FiniteDimensional ℂ
    (Submodule.span ℂ (Set.range fun k : K × K => fun x => f ((k.1 : X) * x * (k.2 : X))))

/-! ## Centralizer measures -/

/-- Haar density at the identity from the trace form `B(X, Y) = Re tr(XY)` of `M_n(ℂ)`. The
measure of the exponential of the box of side `2ε` in a real basis of the Lie algebra `V`,
divided by the coordinate volume of the box, tends to `c` times the `B`-density of the basis. -/
def HasTraceDensity {H : Type*} [MeasurableSpace H] (μH : Measure H)
    (matrices : H → MatrixAlgebra n) (V : Submodule ℝ (MatrixAlgebra n)) (c : ℝ) : Prop :=
  ∀ b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V,
    Tendsto (fun ε : ℝ =>
      (μH (matrices ⁻¹' ((fun X : V => NormedSpace.exp (X : MatrixAlgebra n)) ''
        {X | ∀ i, |b.repr X i| < ε}))).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(Matrix.of fun i j =>
        (Matrix.trace ((b i : MatrixAlgebra n) () * (b j : MatrixAlgebra n) ())).re).det|))

/-- The measures of an orbit: a Haar measure on the centralizer `H`, with density `c` for the
trace form on its Lie algebra `V`, and the quotient measure on `H \ X` compatible with `μ`. -/
structure OrbitMeasures {X : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) (H : Subgroup X)
    (matrices : X → MatrixAlgebra n) (V : Submodule ℝ (MatrixAlgebra n)) (c : ℝ) where
  /-- The Haar measure on the centralizer. -/
  centralizer : Measure H
  /-- The centralizer measure is a Haar measure. -/
  [haar : IsHaarMeasure centralizer]
  /-- The centralizer measure is right invariant. -/
  [rightInvariant : IsMulRightInvariant centralizer]
  density : HasTraceDensity centralizer (fun h => matrices h) V c
  /-- The measure on the space of left cosets `H \ X`. -/
  quotient : Measure (LeftQuotient H)
  compatible : IsCompatible H μ centralizer quotient

variable (σ : AlgebraInvolution ℝ (MatrixAlgebra n))

/-- The Lie algebra `{X | σ(X) = -X, Xγ = γX}` of the centralizer of `γ` in the unitary
group of `σ`. -/
def unitaryCentralizerLie (γ : MatrixAlgebra n) : Submodule ℝ (MatrixAlgebra n) :=
  LinearMap.ker (LinearMap.id + σ.linear) ⊓ (Subalgebra.centralizer ℝ {γ}).toSubmodule

/-- The Lie algebra `{X | X + δ σ(X) δ⁻¹ = 0}` of the centralizer
`{x | x⁻¹ δ θ(x) = δ}` of `δ` for the twisted conjugation by `θ(x) = σ(x)⁻¹`. -/
def twistedCentralizerLie (δ : ComplexGroup n) : Submodule ℝ (MatrixAlgebra n) :=
  LinearMap.ker (LinearMap.id + σ.twistLinear δ)

/-- A complete set of representatives of the conjugacy classes of the real unitary group in
the stable class of `γ`, the points conjugate to `γ` in `GL_n(ℂ)`, with orbit measures of
density `c`. -/
structure UnitaryStableClass (μU : Measure σ.unitary) (γ : σ.unitary) (c : ℝ) where
  /-- The number of conjugacy classes in the stable class. -/
  size : ℕ
  /-- The representatives. -/
  representatives : Fin size → σ.unitary
  stablyConjugate (i : Fin size) :
    IsConj (γ : ComplexGroup n) (representatives i : ComplexGroup n)
  distinct : Pairwise fun i j => ¬ IsConj (representatives i) (representatives j)
  exhaustive (γ' : σ.unitary) : IsConj (γ : ComplexGroup n) (γ' : ComplexGroup n) →
    ∃ i, IsConj (representatives i) γ'
  /-- The orbit measures at each representative. -/
  orbit (i : Fin size) : OrbitMeasures μU
    (twistedCentralizer (MonoidHom.id σ.unitary) (representatives i))
    (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
    (unitaryCentralizerLie σ ((representatives i : ComplexGroup n) : MatrixAlgebra n)) c

variable {σ} in
/-- The stable orbital integral `SO_γ(f) = ∑_i O_{γ_i}(f)`. -/
def UnitaryStableClass.stableOrbitalIntegral {μU : Measure σ.unitary} {γ : σ.unitary}
    {c : ℝ} (M : UnitaryStableClass σ μU γ c) (f : σ.unitary → ℂ) : ℂ :=
  ∑ i, orbitalIntegral (M.representatives i) (M.orbit i).quotient f

/-- A complete set of representatives of the `θ`-conjugacy classes of `GL_n(ℂ)` in the stable
`θ`-conjugacy class of `δ`, the points whose norm `δ' θ(δ')` is conjugate to `δ θ(δ)`, with
orbit measures of density `c`. -/
structure TwistedStableClass (μG : Measure (ComplexGroup n)) (δ : ComplexGroup n) (c : ℝ) where
  /-- The number of `θ`-conjugacy classes in the stable class. -/
  size : ℕ
  /-- The representatives. -/
  representatives : Fin size → ComplexGroup n
  stablyConjugate (i : Fin size) : IsConj (σ.twistedNorm δ) (σ.twistedNorm (representatives i))
  distinct : Pairwise fun i j =>
    ¬ IsTwistedConjugate ⊤ σ.inverseUnits (representatives i) (representatives j)
  exhaustive (δ' : ComplexGroup n) : IsConj (σ.twistedNorm δ) (σ.twistedNorm δ') →
    ∃ i, IsTwistedConjugate ⊤ σ.inverseUnits (representatives i) δ'
  /-- The orbit measures at each representative. -/
  orbit (i : Fin size) : OrbitMeasures μG (twistedCentralizer σ.inverseUnits (representatives i))
    (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ (representatives i)) c

variable {σ} in
/-- The stable twisted orbital integral `SO_{δθ}(φ) = ∑_i O_{δ_i θ}(φ)`. -/
def TwistedStableClass.stableOrbitalIntegral {μG : Measure (ComplexGroup n)}
    {δ : ComplexGroup n} {c : ℝ} (M : TwistedStableClass σ μG δ c)
    (φ : ComplexGroup n → ℂ) : ℂ :=
  ∑ i, twistedOrbitalIntegral σ.inverseUnits (M.representatives i) (M.orbit i).quotient φ

/-- **Association** (Clozel 1991, (4.15)), for Haar measures `μG` on `GL_n(ℂ)` and `μU` on the
unitary group `U` of `σ`, with the orbit measures of all regular orbits normalized by the trace
form with a common density `c`:
the orbital integrals of `f` and the twisted orbital integrals of `φ` at regular points
converge absolutely; `SO_γ(f) = 0` if the regular point `γ` of `U` is not a norm
`N δ = δ θ(δ)` up to conjugacy, and `SO_γ(f) = SO_{δθ}(φ)` if it is; and the twisted orbital
integrals of `φ` vanish at the `θ`-regular `δ` whose norm is not conjugate to a point of `U`. -/
def IsAssociated (μG : Measure (ComplexGroup n)) (μU : Measure σ.unitary)
    (φ : ComplexGroup n → ℂ) (f : σ.unitary → ℂ) : Prop :=
  (∀ γ : σ.unitary, IsRegular (γ : ComplexGroup n) → ∀ (c : ℝ)
    (O : OrbitMeasures μU (twistedCentralizer (MonoidHom.id σ.unitary) γ)
      (fun u => ((u : ComplexGroup n) : MatrixAlgebra n))
      (unitaryCentralizerLie σ ((γ : ComplexGroup n) : MatrixAlgebra n)) c),
    Integrable (twistedOrbitFunction (MonoidHom.id σ.unitary) γ f) O.quotient) ∧
  (∀ δ : ComplexGroup n, IsRegular (σ.twistedNorm δ) → ∀ (c : ℝ)
    (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ) (fun g => (g : MatrixAlgebra n))
      (twistedCentralizerLie σ δ) c),
    Integrable (twistedOrbitFunction σ.inverseUnits δ φ) O.quotient) ∧
  (∀ γ : σ.unitary, IsRegular (γ : ComplexGroup n) → ∀ (c : ℝ)
    (M : UnitaryStableClass σ μU γ c),
    ((∀ δ : ComplexGroup n, ¬ IsConj (σ.twistedNorm δ) (γ : ComplexGroup n)) →
      M.stableOrbitalIntegral f = 0) ∧
    ∀ δ : ComplexGroup n, IsConj (σ.twistedNorm δ) (γ : ComplexGroup n) →
      ∀ M' : TwistedStableClass σ μG δ c, M.stableOrbitalIntegral f = M'.stableOrbitalIntegral φ) ∧
  ∀ δ : ComplexGroup n, IsRegular (σ.twistedNorm δ) →
    (∀ γ : σ.unitary, ¬ IsConj (σ.twistedNorm δ) (γ : ComplexGroup n)) → ∀ (c : ℝ)
    (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ) (fun g => (g : MatrixAlgebra n))
      (twistedCentralizerLie σ δ) c),
    twistedOrbitalIntegral σ.inverseUnits δ O.quotient φ = 0

/-- **The twisted orbital integrals used in Lemme 4.5** (Clozel 1991, pp. 124–125): at a
`θ`-regular `δ` whose norm is not elliptic, the twisted orbital integral of `φ` vanishes; at a
`θ`-regular `δ` whose norm is elliptic, it takes the same value at every stably
`θ`-conjugate `δ'`, for orbit measures with a common trace-form density `c`. -/
def HasEllipticTwistedOrbitalIntegrals (μG : Measure (ComplexGroup n))
    (φ : ComplexGroup n → ℂ) : Prop :=
  ∀ δ : ComplexGroup n, IsRegular (σ.twistedNorm δ) →
    (¬ IsElliptic (σ.twistedNorm δ) → ∀ (c : ℝ)
      (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c),
      twistedOrbitalIntegral σ.inverseUnits δ O.quotient φ = 0) ∧
    (IsElliptic (σ.twistedNorm δ) → ∀ δ' : ComplexGroup n,
      IsConj (σ.twistedNorm δ) (σ.twistedNorm δ') → ∀ (c : ℝ)
      (O : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ)
        (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ) c)
      (O' : OrbitMeasures μG (twistedCentralizer σ.inverseUnits δ')
        (fun g => (g : MatrixAlgebra n)) (twistedCentralizerLie σ δ') c),
      twistedOrbitalIntegral σ.inverseUnits δ O.quotient φ =
        twistedOrbitalIntegral σ.inverseUnits δ' O'.quotient φ)

/-! ## Representations and traces -/

/-- The operator `T = ∫ f(g) π(g) B dμ(g)`, computed vectorwise with integrable integrands, is
trace class with trace `t`. With `B = 1` this is `tr π(f) = t`; with `B` an intertwiner
`I_θ` it is the twisted trace `tr(π(f) I_θ) = t`. -/
def HasTrace {X : Type*} [MeasurableSpace X] {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (action : X → V →L[ℂ] V) (μ : Measure X)
    (f : X → ℂ) (B : V →L[ℂ] V) (t : ℂ) : Prop :=
  ∃ T : V →L[ℂ] V, IsTraceClass T ∧ operatorTrace T = t ∧
    ∀ x : V, Integrable (fun g => f g • action g (B x)) μ ∧
      T x = ∫ g, f g • action g (B x) ∂μ

variable (n) in
/-- The vectors of a representation of `GL_n(ℂ)` that are finite under `U(n)`. -/
abbrev complexFinite {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (action : ComplexGroup n →* (V →L[ℂ] V)) :=
  FiniteVectors.subrepresentation
    ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp action).comp
      (compactInvolution n).unitary.subtype)

/-- The complexification `X ↦ (X, X̄)` of the real Lie algebra `𝔤𝔩_n(ℂ)` of `GL_n(ℂ)` in
`𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`, indexed by `Bool`: `false` is the holomorphic and `true` the
antiholomorphic factor. -/
def complexification (X : MatrixAlgebra n) : HarrisUnitaryLieAlgebra n Bool :=
  HarrisUnitaryLieAlgebra.mk fun b => if b then (X ()).map (starRingEnd ℂ) else X ()

/-- `c` is a curve in `GL_n(ℂ)` through `1` whose matrix entries have the entries of `X` as
derivatives at `0`. -/
def IsComplexTangent (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n) : Prop :=
  c 0 = 1 ∧ ∀ a b : Fin n, HasDerivAt (fun t => matrixOf (c t) a b) (X () a b) 0

variable (n) in
/-- A unitary irreducible representation of `GL_n(ℂ)` on a Hilbert space, with the action of
`𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` on its `U(n)`-finite vectors obtained by differentiating along curves. -/
structure ComplexGroupRepresentation where
  /-- The Hilbert space. -/
  Space : Type
  /-- The normed additive group of the Hilbert space. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The complex inner product giving the norm. -/
  [innerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness. -/
  [completeSpace : CompleteSpace Space]
  /-- The action of `GL_n(ℂ)` by bounded operators. -/
  action : ComplexGroup n →* (Space →L[ℂ] Space)
  continuous_action : IsContinuousRepresentation action
  unitary (g : ComplexGroup n) (x y : Space) : ⟪action g x, action g y⟫_ℂ = ⟪x, y⟫_ℂ
  irreducible : IsTopologicallyIrreducible action
  /-- The action of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)` on the `U(n)`-finite vectors. -/
  lie : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆
    Module.End ℂ (complexFinite n action).toSubmodule
  differentiates (c : ℝ → ComplexGroup n) (X : MatrixAlgebra n) : IsComplexTangent c X →
    ∀ x : (complexFinite n action).toSubmodule,
      HasDerivAt (fun t => action (c t) (x : Space)) (lie (complexification X) x : Space) 0

attribute [instance] ComplexGroupRepresentation.normedAddCommGroup
  ComplexGroupRepresentation.innerProductSpace ComplexGroupRepresentation.completeSpace

/-- The centre of `U(𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ))` acts on `V` through `π` by the scalars by which it acts
on an irreducible finite-dimensional representation of highest weight `wt`. -/
def HasInfinitesimalCharacterOfWeight {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ V) (wt : Bool → Fin n → ℤ) :
    Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (ρ : HarrisUnitaryLieAlgebra n Bool →ₗ⁅ℂ⁆ Module.End ℂ W),
    FiniteDimensional ℂ W ∧ IsIrreducibleLieRepresentation ρ ∧
    IsHarrisUnitaryHighestWeight ρ wt ∧
    ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (HarrisUnitaryLieAlgebra n Bool)),
      ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ ρ z = c • 1 ∧
        UniversalEnvelopingAlgebra.lift ℂ π z = c • 1

/-- The weight `(-w₀κ, κ)` of `𝔤𝔩_n(ℂ) × 𝔤𝔩_n(ℂ)`: `-w₀κ = (-κ(n - 1), …, -κ(0))` on the
holomorphic factor and `κ` on the antiholomorphic factor. -/
def baseChangeWeight (κ : Fin n → ℤ) : Bool → Fin n → ℤ :=
  fun b k => if b then κ k else -κ k.rev

/-- **The twisted traces of a twisted pseudo-coefficient.** For every unitary irreducible
representation `Π` of `GL_n(ℂ)` and every nonzero bounded operator `A` with
`A Π(g) = Π(θ g) A`, the twisted trace `tr(Π(φ) A)` exists; it is nonzero if `Π` has the
infinitesimal character of highest weight `wt`, and zero if it does not. -/
def HasTwistedTracesOfWeight (μG : Measure (ComplexGroup n)) (wt : Bool → Fin n → ℤ)
    (φ : ComplexGroup n → ℂ) : Prop :=
  ∀ P : ComplexGroupRepresentation n, ∀ A : P.Space →L[ℂ] P.Space, A ≠ 0 →
    (∀ g, A ∘L P.action g = P.action (σ.inverseUnits g) ∘L A) →
    (HasInfinitesimalCharacterOfWeight P.lie wt → ∃ t : ℂ, t ≠ 0 ∧ HasTrace P.action μG φ A t) ∧
    (¬ HasInfinitesimalCharacterOfWeight P.lie wt → HasTrace P.action μG φ A 0)

variable (n) in
/-- The vectors of a representation of `U(n - 1, 1)` that are finite under
`K = U(n - 1) × U(1)`. -/
abbrev noncompactFinite {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (action : (noncompactInvolution n).unitary →* (V →L[ℂ] V)) :=
  FiniteVectors.subrepresentation
    ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp action).comp
      (harrisUnitaryK n Unit ()).subtype)

variable (n) in
/-- A unitary irreducible representation of `U(n - 1, 1)` on a Hilbert space, with its
`(𝔤, K)`-module of `K`-finite vectors for the pair `harrisUnitaryPair n Unit ()`, the Lie action
obtained by differentiating along curves. -/
structure NoncompactRepresentation where
  /-- The Hilbert space. -/
  Space : Type
  /-- The normed additive group of the Hilbert space. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The complex inner product giving the norm. -/
  [innerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness. -/
  [completeSpace : CompleteSpace Space]
  /-- The action of `U(n - 1, 1)` by bounded operators. -/
  action : (noncompactInvolution n).unitary →* (Space →L[ℂ] Space)
  continuous_action : IsContinuousRepresentation action
  unitary (g : (noncompactInvolution n).unitary) (x y : Space) :
    ⟪action g x, action g y⟫_ℂ = ⟪x, y⟫_ℂ
  irreducible : IsTopologicallyIrreducible action
  /-- The action of `𝔤𝔩_n(ℂ)` on the `K`-finite vectors. -/
  lie : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ (noncompactFinite n action).toSubmodule
  isGKModule : (harrisUnitaryPair n Unit ()).IsGKModule
    (noncompactFinite n action).toRepresentation lie
  differentiates (c : ℝ → (noncompactInvolution n).unitary) (X : HarrisUnitaryLieAlgebra n Unit) :
    IsHarrisUnitaryTangent c X → ∀ x : (noncompactFinite n action).toSubmodule,
      HasDerivAt (fun t => action (c t) (x : Space)) (lie X x : Space) 0

attribute [instance] NoncompactRepresentation.normedAddCommGroup
  NoncompactRepresentation.innerProductSpace NoncompactRepresentation.completeSpace

/-- The Euler–Poincaré characteristic `∑_i (-1)^i dim H^i(𝔤, K; P ⊗ W)` of the relative Lie
algebra cohomology with coefficients `(ξK, ξ)`, in the degrees `0, …, 2(n - 1)`. -/
def NoncompactRepresentation.eulerPoincare (P : NoncompactRepresentation n) {W : Type}
    [AddCommGroup W] [Module ℂ W] (ξK : Representation ℂ (noncompactInvolution n).unitary W)
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W) : ℂ :=
  ∑ i ∈ Finset.range (2 * (n - 1) + 1), (-1 : ℂ) ^ i *
    (Module.finrank ℂ (harrisUnitaryTensorCohomology
      (noncompactFinite n P.action).toRepresentation P.lie ξK ξ i) : ℂ)

/-- `c` is a curve in the unitary group of `σ` through `1` whose matrix entries have the
entries of `X` as derivatives at `0`. -/
def IsUnitaryTangent (c : ℝ → σ.unitary) (X : MatrixAlgebra n) : Prop :=
  c 0 = 1 ∧ ∀ a b : Fin n, HasDerivAt (fun t => matrixOf (c t : ComplexGroup n) a b) (X () a b) 0

/-- `ξ` is the differential of the representation `ξK` of the unitary group of `σ`: along every
curve through `1` with tangent vector `X`, every matrix coefficient `t ↦ ℓ(ξK(c(t)) w)` has
derivative `ℓ(ξ(X) w)` at `0`. -/
def IsUnitaryDifferential {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ξK : Representation ℂ σ.unitary W) (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W) :
    Prop :=
  ∀ (c : ℝ → σ.unitary) (X : MatrixAlgebra n), IsUnitaryTangent σ c X →
    ∀ (w : W) (ℓ : W →ₗ[ℂ] ℂ),
      HasDerivAt (fun t => ℓ (ξK (c t) w)) (ℓ (ξ (HarrisUnitaryLieAlgebra.mk X) w)) 0

/-! ## The statements -/

variable (n) in
/-- **The real-place pair at a place of signature `(n - 1, 1)`.** Let `n ≥ 1`, let `κ` be a
strictly decreasing weight and `(ξK, ξ)` an irreducible finite-dimensional representation of
`U(n - 1, 1)` whose differential has highest weight `κ`. For all Haar measures `μG` on
`GL_n(ℂ)` and `μU` on `U(n - 1, 1)` there are smooth compactly supported `φ` on `GL_n(ℂ)`,
finite on both sides under `U(n)`, and `f` on `U(n - 1, 1)`, finite on both sides under
`K = U(n - 1) × U(1)`, such that:
(i) for every unitary irreducible `Π` of `GL_n(ℂ)` and every nonzero intertwiner `A` of `Π`
with `Π ∘ θ`, `tr(Π(φ) A) ≠ 0` if `Π` has the infinitesimal character of highest weight
`(-w₀κ, κ)`, and `tr(Π(φ) A) = 0` otherwise;
(ii) there is a constant `c ≠ 0` with `tr P(f) = c · EP(P ⊗ ξ)` for every unitary irreducible
`P` of `U(n - 1, 1)`;
(iii) `φ` and `f` are associated (`IsAssociated`);
(iv) the twisted orbital integrals of `φ` have the properties used in Lemme 4.5
(`HasEllipticTwistedOrbitalIntegrals`). -/
def NoncompactPlacePair : Prop :=
  1 ≤ n → ∀ κ : Fin n → ℤ, StrictAnti κ →
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
    (ξK : Representation ℂ (noncompactInvolution n).unitary W)
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W),
    FiniteDimensional ℂ W → IsIrreducibleLieRepresentation ξ →
    IsHarrisUnitaryHighestWeight ξ (fun _ => κ) → IsHarrisUnitaryDifferential ξK ξ →
  ∀ (μG : Measure (ComplexGroup n)) (μU : Measure (noncompactInvolution n).unitary),
    IsHaarMeasure μG → IsHaarMeasure μU →
  ∃ (φ : ComplexGroup n → ℂ) (f : (noncompactInvolution n).unitary → ℂ),
    IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) φ ∧
    IsBiFinite (compactInvolution n).unitary φ ∧
    IsTestFunction
      (fun u : (noncompactInvolution n).unitary => ((u : ComplexGroup n) : MatrixAlgebra n)) f ∧
    IsBiFinite (harrisUnitaryK n Unit ()) f ∧
    HasTwistedTracesOfWeight (noncompactInvolution n) μG (baseChangeWeight κ) φ ∧
    (∃ c : ℂ, c ≠ 0 ∧ ∀ P : NoncompactRepresentation n,
      HasTrace P.action μU f 1 (c * P.eulerPoincare ξK ξ)) ∧
    IsAssociated (noncompactInvolution n) μG μU φ f ∧
    HasEllipticTwistedOrbitalIntegrals (noncompactInvolution n) μG φ

variable (n) in
/-- **The real-place pair at a definite place.** Let `n ≥ 1`, let `κ` be a strictly decreasing
weight and `(ξK, ξ)` an irreducible finite-dimensional representation of `U(n)` whose
differential has highest weight `κ`, and let `f(u) = tr ξK(u) / μU(U(n))` be its character
against the normalized Haar measure. For all Haar measures `μG` on `GL_n(ℂ)` and `μU` on `U(n)`
there is a smooth compactly supported `φ` on `GL_n(ℂ)`, finite on both sides under `U(n)`, such
that (i) for every unitary irreducible `Π` of `GL_n(ℂ)` and every nonzero intertwiner `A` of `Π`
with `Π ∘ θ`, `tr(Π(φ) A) ≠ 0` if `Π` has the infinitesimal character of highest weight
`(-w₀κ, κ)`, and `tr(Π(φ) A) = 0` otherwise, and (iii) `φ` and `f` are associated. -/
def CompactPlacePair : Prop :=
  1 ≤ n → ∀ κ : Fin n → ℤ, StrictAnti κ →
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W]
    (ξK : Representation ℂ (compactInvolution n).unitary W)
    (ξ : HarrisUnitaryLieAlgebra n Unit →ₗ⁅ℂ⁆ Module.End ℂ W),
    FiniteDimensional ℂ W → IsIrreducibleLieRepresentation ξ →
    IsHarrisUnitaryHighestWeight ξ (fun _ => κ) → IsUnitaryDifferential (compactInvolution n) ξK ξ →
  ∀ (μG : Measure (ComplexGroup n)) (μU : Measure (compactInvolution n).unitary),
    IsHaarMeasure μG → IsHaarMeasure μU →
  ∃ φ : ComplexGroup n → ℂ,
    IsTestFunction (fun g : ComplexGroup n => (g : MatrixAlgebra n)) φ ∧
    IsBiFinite (compactInvolution n).unitary φ ∧
    HasTwistedTracesOfWeight (compactInvolution n) μG (baseChangeWeight κ) φ ∧
    IsAssociated (compactInvolution n) μG μU φ
      (fun u => LinearMap.trace ℂ W (ξK u) / ((μU Set.univ).toReal : ℂ))

/-- **The real-place inputs of Clozel's descent**, in every rank: the pairs at a place of
signature `(n - 1, 1)` and at a definite place. -/
def HarrisClozelRealPlaceInputs : Prop :=
  ∀ n : ℕ, NoncompactPlacePair n ∧ CompactPlacePair n

end Langlands.Shimura.ClozelRealPlace
