import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms
import Langlands.Analysis.OperatorTrace
import Langlands.Analysis.Local.QuotientMeasure
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Algebra.Lie.UniversalEnveloping
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Semisimple
import Mathlib.LinearAlgebra.Trace
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.Topology.Algebra.Group.Quotient

/-! # Real test functions for the Harris similitude group -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open scoped TensorProduct InnerProductSpace ENNReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution Langlands.Archimedean Langlands.Analysis.OperatorIdeals

universe u v w a h

section SplitCentre

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

/-- The diagonal real scalar `r·1`, with similitude multiplier `r²`. -/
def scalarPoint : ℝˣ →* σ.Points ℝ where
  toFun r := ⟨(scalarUnits r, r ^ 2), by
    rw [(σ.baseChange ℝ).mem_similitudes_iff]
    change algebraMap ℝ (ℝ ⊗[ℚ] A) (r : ℝ) *
      σ.baseChange ℝ (algebraMap ℝ (ℝ ⊗[ℚ] A) (r : ℝ)) =
        algebraMap ℝ (ℝ ⊗[ℚ] A) ((r ^ 2 : ℝˣ) : ℝ)
    rw [AlgebraInvolution.apply_algebraMap, Units.val_pow_eq_pow_val, pow_two, _root_.map_mul]⟩
  map_one' := by
    apply Subtype.ext
    change (scalarUnits (1 : ℝˣ), (1 : ℝˣ) ^ 2) = (1, 1)
    exact Prod.ext (map_one _) (one_pow _)
  map_mul' r s := by
    apply Subtype.ext
    change (scalarUnits (r * s), (r * s) ^ 2) =
      (scalarUnits r * scalarUnits s, r ^ 2 * s ^ 2)
    exact Prod.ext (_root_.map_mul _ r s) (mul_pow r s _)

/-- The real multiplier as a real unit. -/
abbrev multiplier : σ.Points ℝ →* ℝˣ := (σ.baseChange ℝ).multiplier

@[simp] theorem multiplier_scalarPoint (r : ℝˣ) : multiplier σ (scalarPoint σ r) = r ^ 2 := rfl

/-- Positive diagonal real scalars, the identity component `A_G(ℝ)⁰` of the split centre. -/
def positiveRealScalars : Subgroup ℝˣ where
  carrier := {r | 0 < (r : ℝ)}
  one_mem' := by simp
  mul_mem' {r s} hr hs := by
    change 0 < (r : ℝ) * (s : ℝ)
    exact mul_pos hr hs
  inv_mem' {r} hr := by
    change 0 < ((r⁻¹ : ℝˣ) : ℝ)
    rw [Units.val_inv_eq_inv_val]
    exact inv_pos.mpr hr

/-- The slice `|ν| = 1`, including the negative multiplier component when present. -/
def normOne : Subgroup (σ.Points ℝ) := ((powMonoidHom 2).comp (multiplier σ)).ker

/-- The Borel measurable structure of the real split-centre quotient section. -/
instance normOneMeasurableSpace : MeasurableSpace (normOne σ) := borel _

instance normOneBorelSpace : BorelSpace (normOne σ) := ⟨rfl⟩

/-- The unique positive scalar needed to put a real point on the slice `|ν| = 1`. -/
def scale (g : σ.Points ℝ) : ℝˣ :=
  Units.mk0 (Real.sqrt |((multiplier σ g : ℝˣ) : ℝ)|)
    (Real.sqrt_ne_zero'.2 (abs_pos.2 (multiplier σ g).ne_zero))

/-- The representative of the `A_G(ℝ)⁰` coset with multiplier of absolute value one. -/
def normalized (g : σ.Points ℝ) : normOne σ :=
  ⟨(scalarPoint σ (scale σ g))⁻¹ * g, by
    change (multiplier σ ((scalarPoint σ (scale σ g))⁻¹ * g)) ^ 2 = 1
    rw [_root_.map_mul, map_inv, multiplier_scalarPoint]
    apply Units.ext
    push_cast
    change ((Real.sqrt |(multiplier σ g : ℝ)| ^ 2)⁻¹ * (multiplier σ g : ℝ)) ^ 2 = 1
    rw [Real.sq_sqrt (abs_nonneg _), mul_pow, inv_pow, sq_abs, inv_mul_cancel₀]
    exact pow_ne_zero _ (multiplier σ g).ne_zero⟩

theorem scale_mem_positiveRealScalars (g : σ.Points ℝ) : scale σ g ∈ positiveRealScalars := by
  change 0 < Real.sqrt |(multiplier σ g : ℝ)|
  exact Real.sqrt_pos.2 (abs_pos.2 (multiplier σ g).ne_zero)

theorem scalarPoint_mul_normalized (g : σ.Points ℝ) :
    scalarPoint σ (scale σ g) * ((normalized σ g).val) = g := by
  change scalarPoint σ (scale σ g) * ((scalarPoint σ (scale σ g))⁻¹ * g) = g
  exact mul_inv_cancel_left _ _

/-- The actual quotient by the full real centre, used for the component factor in Lemma 3.2. -/
abbrev adjointQuotient := σ.Points ℝ ⧸ Subgroup.center (σ.Points ℝ)

/-- `|π₀(G(ℝ)/Z(ℝ))|`, with the quotient topology on the actual point quotient. -/
def componentCount : ℕ := Nat.card (ConnectedComponents (adjointQuotient σ))

/-- A real central character acts by scalars on the full real centre. -/
def HasCentralCharacter {V : Type a} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (σ.Points ℝ) V) (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) : Prop :=
  ∀ (z : Subgroup.center (σ.Points ℝ)) (x : V), τ z x = (χ z : ℂ) • x

/-- The central point attached to a real scalar. -/
def scalarCentral (r : ℝˣ) : Subgroup.center (σ.Points ℝ) :=
  ⟨scalarPoint σ r, Subgroup.mem_center_iff.mpr fun g => by
    apply Subtype.ext
    exact Prod.ext ((scalarUnits_commute r g.1.1).eq.symm) (mul_comm _ _)⟩

/-- A Kottwitz test function on the real group. The restriction to `|ν|=1` is the
compactly supported representative of the function on the split-centre quotient. -/
structure TestFunction (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) where
  toFun : σ.Points ℝ → ℂ
  smooth : σ.IsSmoothReal toFun
  compact : HasCompactSupport (fun g : normOne σ => toFun g)
  equivariant (r : positiveRealScalars) (g : σ.Points ℝ) :
    toFun (scalarPoint σ r.1 * g) = (χ (scalarCentral σ r.1) : ℂ) * toFun g

end SplitCentre

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

set_option quotPrecheck false

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

private abbrev compactFinitePart {V : Type h}
    [NormedAddCommGroup V] [NormedSpace ℂ V] (action : G →* (V →L[ℂ] V)) :=
  FiniteVectors.subrepresentation
    ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp action).comp (Subgroup.subtype K∞))

/-- A real irreducible admissible representation with its differentiated `K_∞`-finite
vectors. The subrepresentation is the actual finite-vector submodule of the restricted action. -/
structure RealRepresentation where
  /-- The Hilbert space of the representation. -/
  Space : Type h
  /-- The normed additive group of the Hilbert space. -/
  [normedAddCommGroup : NormedAddCommGroup Space]
  /-- The complex inner product giving the norm. -/
  [innerProductSpace : InnerProductSpace ℂ Space]
  /-- Completeness of the inner-product space. -/
  [completeSpace : CompleteSpace Space]
  /-- The real group action by bounded operators. -/
  action : G →* (Space →L[ℂ] Space)
  continuous_action : IsContinuousRepresentation action
  irreducible : IsTopologicallyIrreducible action
  admissible : Langlands.Archimedean.IsAdmissible action K∞
  lie : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (compactFinitePart D C action).toSubmodule
  isGKModule : (D.archimedeanPair C).IsGKModule (compactFinitePart D C action).toRepresentation lie
  differentiates (X : D.realLieAlgebra) (x : (compactFinitePart D C action).toSubmodule) :
    HasDerivAt (fun t : ℝ => action (D.pointsExp C (t • X)) (x : Space))
      (lie ((1 : ℂ) ⊗ₜ[ℝ] X) x : Space) 0

attribute [instance] RealRepresentation.normedAddCommGroup RealRepresentation.innerProductSpace
  RealRepresentation.completeSpace

namespace RealRepresentation

variable {D C}

/-- The representation on the group, with continuity of the operators forgotten. -/
abbrev linearAction (P : RealRepresentation.{u,v,w,h} D C) : Representation ℂ G P.Space :=
  ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp P.action

/-- The subrepresentation of `K_∞`-finite vectors, with its `K_∞` action. -/
abbrev finitePart (P : RealRepresentation.{u,v,w,h} D C) :=
  compactFinitePart D C P.action

/-- The representation of `K_∞` on its finite vectors. -/
abbrev compactAction (P : RealRepresentation.{u,v,w,h} D C) :
    Representation ℂ K∞ P.finitePart.toSubmodule := P.finitePart.toRepresentation

/-- Equivalence of Hilbert realizations as representations of the full real group. -/
def IsEquivalent (P Q : RealRepresentation.{u,v,w,h} D C) : Prop :=
  ∃ e : P.Space ≃L[ℂ] Q.Space, ∀ g x, e (P.action g x) = Q.action g (e x)

/-- Unitarity on the split-centre quotient section. The positive central character of the
original representation can be nonunitary. -/
def IsUnitaryOnNormOne (P : RealRepresentation.{u,v,w,h} D C) : Prop :=
  ∀ (g : G₁) (x y : P.Space), ⟪P.action g x, P.action g y⟫_ℂ = ⟪x, y⟫_ℂ

/-- The matrix coefficients on the split-centre quotient section are in `L^p` for all
pairs of `K_∞`-finite vectors. -/
def HasLpCoefficients (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁) (p : ℝ≥0∞) :
    Prop :=
  ∀ x y : P.finitePart.toSubmodule,
    MemLp (fun g : G₁ => ⟪(x : P.Space), P.action g (y : P.Space)⟫_ℂ) p μ

/-- An essentially discrete-series representation, in a Hilbert realization unitary on the
norm-one section. -/
def IsDiscreteSeries (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁) : Prop :=
  P.IsUnitaryOnNormOne ∧ P.HasLpCoefficients μ 2

/-- An essentially tempered representation, in a Hilbert realization unitary on the
norm-one section. -/
def IsTempered (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁) : Prop :=
  P.IsUnitaryOnNormOne ∧ ∀ p : ℝ, 2 < p → P.HasLpCoefficients μ (ENNReal.ofReal p)

/-- The character distribution evaluated by the trace-class integrated action on `|ν|=1`. -/
def HasTrace (P : RealRepresentation.{u,v,w,h} D C) (μ : Measure G₁) (f : G → ℂ)
    (c : ℂ) : Prop :=
  ∃ T : P.Space →L[ℂ] P.Space, IsTraceClass T ∧ operatorTrace T = c ∧
    ∀ x : P.Space,
      Integrable (fun g : G₁ => f g • P.action g x) μ ∧
      T x = ∫ g : G₁, f g • P.action g x ∂μ

end RealRepresentation

section Coefficients

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- Irreducibility of the algebraic coefficients after extension to `ℂ`. -/
def IsIrreducibleCoefficient : Prop :=
  Representation.IsIrreducible
    (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ))

/-- The contragredient of a Lie algebra action is its negative transpose on the dual. -/
private def dualLie {V : Type a} [AddCommGroup V] [Module ℂ V]
    (d : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) where
  toFun X := -(d X).dualMap
  map_add' X Y := by
    ext f x
    simp [LinearMap.dualMap_apply, add_comm]
  map_smul' c X := by
    ext f x
    simp [LinearMap.dualMap_apply]
  map_lie' {X Y} := by
    rw [LieHom.map_lie]
    ext f x
    simp [LieRing.of_associative_ring_bracket, LinearMap.dualMap_apply, Module.End.mul_apply,
      neg_sub]

/-- The centre of `U(𝔤)` acts by the same scalars as on the contragredient of `ξ`. -/
def HasDualInfinitesimalCharacter (P : RealRepresentation.{u,v,w,h} D C) : Prop :=
  ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤), ∃ c : ℂ,
    UniversalEnvelopingAlgebra.lift ℂ (dualLie D (D.coefficientLie ρ)) z = c • 1 ∧
    UniversalEnvelopingAlgebra.lift ℂ P.lie z = c • 1

/-- Relative Lie algebra cohomology with the actual tensor product actions of `π_∞` and `ξ`. -/
abbrev relativeCohomology (P : RealRepresentation.{u,v,w,h} D C) (i : ℕ) :=
  (D.archimedeanPair C).tensorCohomology P.compactAction P.lie
    (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) i

/-- The Euler–Poincaré characteristic in the full range of degrees of the Harris domain. -/
def eulerPoincare (P : RealRepresentation.{u,v,w,h} D C) : ℂ :=
  ∑ i ∈ Finset.range (2 * (n - 1) + 1),
    (-1 : ℂ) ^ i * (Module.finrank ℂ (relativeCohomology D C ρ P i) : ℂ)

end Coefficients

section Geometry

open Langlands.QuotientIntegration Langlands.TraceFormula
open Filter
open scoped Classical _root_.Topology Matrix Matrix.Norms.Operator

/-- The placewise matrix coordinates of an actual real point. -/
def pointMatrices (γ : G) : (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ :=
  D.realMatrixEquiv C γ.realElement

/-- A real point is semisimple when its matrices at all real places are semisimple. -/
def IsSemisimple (γ : G) : Prop :=
  ∀ τ, Module.End.IsSemisimple (Matrix.toLin' (pointMatrices D C γ τ))

/-- The elliptic spectral criterion for a semisimple Harris similitude. -/
def IsElliptic (γ : G) : Prop :=
  ∀ τ z, z ∈ (pointMatrices D C γ τ).charpoly.roots →
    Complex.normSq z = (multiplier σ γ : ℝ)

/-- Stable conjugacy of semisimple real points is conjugacy in the complex group. -/
def IsStablyConjugate (γ δ : G) : Prop :=
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  IsConj (AlgebraInvolution.pointsMap σ j γ) (AlgebraInvolution.pointsMap σ j δ)

/-- The factor `p_z q_z` for a fixed eigenvalue. The negative index is at most one. -/
private def signatureContribution (γ : G) (τ : E →+* ℝ) (z : ℂ) : ℕ :=
  if ∃ x : Fin n → ℂ, pointMatrices D C γ τ *ᵥ x = z • x ∧
      (dotProduct (star x)
        ((signatureMatrix n (if τ = C.distinguished then n - 1 else n)) *ᵥ x)).re < 0
  then (pointMatrices D C γ τ).charpoly.rootMultiplicity z - 1
  else 0

/-- The contribution to `q` from a quasi-split unitary block of size `m`. -/
private def quasiSplitContribution (m : ℕ) : ℕ := (m / 2) * (m - m / 2)

/-- The sum of the quasi-split unitary block contributions for the fixed eigenvalues
of a semisimple point. Paired eigenvalues give complex general linear blocks. -/
private def quasiSplitExponent (γ : G) : ℕ :=
  ∑ τ : E →+* ℝ, ∑ z ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset,
    if Complex.normSq z = (multiplier σ γ : ℝ)
    then quasiSplitContribution ((pointMatrices D C γ τ).charpoly.rootMultiplicity z)
    else 0

/-- Kottwitz's sign `e(G_γ)` for the centralizer of a semisimple point. -/
def centralizerSign (γ : G) : ℂ :=
  (-1) ^ (quasiSplitExponent D C γ +
    ∑ τ : E →+* ℝ, ∑ z ∈ (pointMatrices D C γ τ).charpoly.roots.toFinset,
      if Complex.normSq z = (multiplier σ γ : ℝ)
      then signatureContribution D C γ τ z else 0)

/-- Kottwitz's sign `e(I)` of the compact inner form modulo the positive split centre. -/
def compactFormSign (γ : G) : ℂ := (-1) ^ quasiSplitExponent D C γ

/-- The skew-adjoint centralizer Lie algebra in matrix coordinates. -/
private def skewCentralizer {B : Type*} [Ring B] [Algebra ℝ B]
    (s : AlgebraInvolution ℝ B) (γ : B) : Submodule ℝ B where
  carrier := {X | s X = -X ∧ Commute X γ}
  zero_mem' := ⟨by simp, Commute.zero_left γ⟩
  add_mem' {X Y} hX hY := by
    change (s X = -X ∧ Commute X γ) at hX
    change (s Y = -Y ∧ Commute Y γ) at hY
    exact ⟨by rw [s.apply_add, hX.1, hY.1, neg_add], hX.2.add_left hY.2⟩
  smul_mem' r X hX := by
    change (s X = -X ∧ Commute X γ) at hX
    exact ⟨by rw [s.apply_smul, hX.1, smul_neg], hX.2.smul_left r⟩

local notation "Matrices" => ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)

/-- Haar density at the identity from `B(X,Y) = ∑_τ Re Tr(X_τ Y_τ)`. The measure of
the exponential box with side `2ε`, divided by its coordinate volume, tends to
the given positive multiple of the `B`-density in any real basis. -/
def HasTraceDensity {H : Type*} [MeasurableSpace H] (μH : Measure H)
    (matrices : H → Matrices) (V : Submodule ℝ Matrices) (c : ℝ) : Prop :=
  ∀ (b : Module.Basis (Fin (Module.finrank ℝ V)) ℝ V),
    Tendsto (fun ε : ℝ =>
      (μH (matrices ⁻¹' ((fun X : V => NormedSpace.exp (X : Matrices)) ''
        {X | ∀ i, |b.repr X i| < ε}))).toReal / (2 * ε) ^ Module.finrank ℝ V)
      (𝓝[>] 0) (𝓝 (c * Real.sqrt |(Matrix.of fun i j =>
        ∑ τ : E →+* ℝ, (Matrix.trace ((b i : Matrices) τ * (b j : Matrices) τ)).re).det|))

/-- The real centralizer on the section of the split-centre quotient. -/
abbrev sliceCentralizer (γ : G) : Subgroup G₁ :=
  twistedCentralizer (MonoidHom.id G₁) (normalized σ γ)

/-- The space of left cosets of the real centralizer modulo the positive split centre. -/
abbrev orbitalQuotient (γ : G) := LeftQuotient (sliceCentralizer D γ)

instance sliceCentralizerMeasurableSpace (γ : G) :
    MeasurableSpace (sliceCentralizer D γ) := borel _

instance sliceCentralizerBorelSpace (γ : G) : BorelSpace (sliceCentralizer D γ) := ⟨rfl⟩

instance orbitalQuotientMeasurableSpace (γ : G) :
    MeasurableSpace (orbitalQuotient D γ) := borel _

instance orbitalQuotientBorelSpace (γ : G) : BorelSpace (orbitalQuotient D γ) := ⟨rfl⟩

/-- The section is second countable in the topology inherited from the real point group. -/
private instance [Module.Finite ℚ A] : SecondCountableTopology G₁ := by
  let : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ _
  have : SecondCountableTopology (ℝ ⊗[ℚ] A) :=
    (AlgebraInvolution.coordinateEquiv ℝ (Module.finBasis ℚ A)).toHomeomorph.secondCountableTopology
  have : SecondCountableTopology (ℝ ⊗[ℚ] A)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := ℝ ⊗[ℚ] A)).symm.secondCountableTopology
  have : SecondCountableTopology ℝᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := ℝ)).symm.secondCountableTopology
  have : SecondCountableTopology (ℝ ⊗[ℚ] A)ˣ :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology ℝˣ := Units.isEmbedding_embedProduct.secondCountableTopology
  have : SecondCountableTopology G := by
    change SecondCountableTopology
      {g : (ℝ ⊗[ℚ] A)ˣ × ℝˣ // g ∈ (AlgebraInvolution.baseChange σ ℝ).similitudes}
    exact TopologicalSpace.Subtype.secondCountableTopology _
  change SecondCountableTopology {g : G // g ∈ normOne σ}
  exact TopologicalSpace.Subtype.secondCountableTopology _

variable [Module.Finite ℚ A]

/-- A Haar measure on the actual real centralizer quotient and its Weil quotient
measure, with density determined by the common scale `c`. -/
structure OrbitalMeasures (μ : Measure G₁) (γ : G) (c : ℝ) where
  centralizer : Measure (sliceCentralizer D γ)
  /-- The centralizer measure is Haar. -/
  [haar : IsHaarMeasure centralizer]
  [rightInvariant : IsMulRightInvariant centralizer]
  normalizedDensity : HasTraceDensity centralizer
    (fun g => pointMatrices D C (g.1.1))
    (skewCentralizer (harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished)
      (pointMatrices D C γ)) c
  quotient : Measure (orbitalQuotient D γ)
  compatible : IsCompatible (sliceCentralizer D γ) μ centralizer quotient

/-- Real points of the definite unitary group at every real place. -/
abbrev CompactUnitaryPoints (E : Type u) [Field E] (n : ℕ) :=
  ∀ _ : E →+* ℝ, signatureUnitary n n

private def compactMatrices (δ : CompactUnitaryPoints E n) : Matrices :=
  fun τ => ((δ τ).val : Matrix (Fin n) (Fin n) ℂ)

/-- The compact centralizer model of `I(ℝ)/A_G(ℝ)⁰`. -/
abbrev compactCentralizer (δ : CompactUnitaryPoints E n) :=
  Subgroup.centralizer ({δ} : Set (CompactUnitaryPoints E n))

instance compactCentralizerMeasurableSpace (δ : CompactUnitaryPoints E n) :
    MeasurableSpace (compactCentralizer δ) := borel _

/-- A compact inner form of the elliptic centralizer, with its compatible Haar
measure. The definite unitary point has the placewise characteristic polynomials
of the normalized elliptic point. -/
structure CompactFormMeasure (γ : G) (c : ℝ) where
  point : CompactUnitaryPoints E n
  spectrum : ∀ τ, (compactMatrices point τ).charpoly =
    (pointMatrices D C (normalized σ γ).val τ).charpoly
  measure : Measure (compactCentralizer point)
  /-- The measure on the compact centralizer is Haar. -/
  [haar : IsHaarMeasure measure]
  normalizedDensity : HasTraceDensity measure (fun g => compactMatrices g.val)
    (skewCentralizer (AlgebraInvolution.pi fun _ : E →+* ℝ => signatureAdjoint n n)
      (compactMatrices point)) c
  volume_pos : 0 < (measure Set.univ).toReal

/-- A complete set of ordinary real conjugacy classes in a semisimple stable
class, with compatible orbital measures and compact-inner-form measure. -/
structure StableClassMeasures (μ : Measure G₁) (γ : G) where
  densityScale : ℝ
  densityScale_pos : 0 < densityScale
  size : ℕ
  representatives : Fin size → G
  semisimple (i : Fin size) : IsSemisimple D C (representatives i)
  inStableClass (i : Fin size) : IsStablyConjugate D γ (representatives i)
  distinct : Pairwise fun i j => ¬ IsConj (representatives i) (representatives j)
  exhaustive (δ : G) : IsStablyConjugate D γ δ → ∃ i, IsConj (representatives i) δ
  orbital (i : Fin size) : OrbitalMeasures D C μ (representatives i) densityScale
  compactForm : IsElliptic D C γ → CompactFormMeasure D C γ densityScale

/-- The restriction to the multiplier level of `γ`, written in the quotient section. -/
def orbitalTest (γ : G) (f : G → ℂ) (g : G₁) : ℂ := f (scalarPoint σ (scale σ γ) * g.val)

/-- The stable orbital integral with Kottwitz's centralizer signs. -/
def stableOrbitalIntegral {μ : Measure G₁} {γ : G} (M : StableClassMeasures D C μ γ)
    (f : G → ℂ) : ℂ :=
  ∑ i, centralizerSign D C (M.representatives i) *
    orbitalIntegral (normalized σ (M.representatives i)) (M.orbital i).quotient
      (orbitalTest D (M.representatives i) f)

end Geometry

section Statement

open Langlands.TraceFormula
open scoped Classical

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The two character conditions on the essentially discrete series in the packet. -/
def IsPacketMember (μ : Measure G₁) (χ : Subgroup.center G →* ℂˣ)
    (P : RealRepresentation.{u,v,w,h} D C) : Prop :=
  P.IsDiscreteSeries μ ∧ HasCentralCharacter σ P.linearAction χ⁻¹ ∧
    HasDualInfinitesimalCharacter D C ρ P

/-- The signed delta trace on tempered representations, and the vanishing and
integrality assertions for all irreducible admissible representations with the given centre. -/
def HasSignedPseudoCoefficientTraces (μ : Measure G₁) {χ : Subgroup.center G →* ℂˣ}
    (P₀ : RealRepresentation.{u,v,w,h} D C) (f : TestFunction σ χ) : Prop :=
  (∀ P : RealRepresentation.{u,v,w,h} D C,
    HasCentralCharacter σ P.linearAction χ⁻¹ → P.IsTempered μ →
    P.HasTrace μ f.toFun (if P.IsEquivalent P₀ then (-1 : ℂ) ^ (n - 1) else 0)) ∧
  ∀ P : RealRepresentation.{u,v,w,h} D C,
    HasCentralCharacter σ P.linearAction χ⁻¹ →
    (¬ HasDualInfinitesimalCharacter D C ρ P → P.HasTrace μ f.toFun 0) ∧
    (HasDualInfinitesimalCharacter D C ρ P → ∃ z : ℤ, P.HasTrace μ f.toFun (z : ℂ))

variable [FiniteDimensional L W] [Module.Finite ℚ A]

/-- Kottwitz's stable orbital formula on every semisimple stable class. -/
def HasStableOrbitalValues (μ : Measure G₁) (f : G → ℂ) : Prop :=
  ∀ (γ : G), IsSemisimple D C γ → ∀ M : StableClassMeasures D C μ γ,
    (∀ i, Integrable
      (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
        (orbitalTest D (M.representatives i) f)) (M.orbital i).quotient) ∧
    (¬ IsElliptic D C γ → stableOrbitalIntegral D C M f = 0) ∧
    ∀ e : IsElliptic D C γ, stableOrbitalIntegral D C M f =
      compactFormSign D C γ * LinearMap.trace ℂ (ℂ ⊗[L] W) (D.coefficientRepresentation ρ γ) /
        (((M.compactForm e).measure Set.univ).toReal : ℂ)

omit [FiniteDimensional L W] [Module.Finite ℚ A] in
/-- The pointwise average of the signed pseudo-coefficients. -/
def packetAverage {χ : Subgroup.center G →* ℂˣ} {m : ℕ}
    (f : Fin m → TestFunction σ χ) (g : G) : ℂ :=
  (m : ℂ)⁻¹ * ∑ i, (f i).toFun g

omit [Module.Finite ℚ A] in
/-- The real test functions of Kottwitz (1992), §1 and §3, for the Harris
similitude group and irreducible complex algebraic coefficients. -/
def HarrisKottwitzRealTestsStatement : Prop :=
  letI : Module.Finite ℚ A := D.finite_rat
  IsIrreducibleCoefficient D ρ →
  Finite (ConnectedComponents (adjointQuotient σ)) ∧ 0 < componentCount σ ∧
  ∃ χ : Subgroup.center G →* ℂˣ,
    HasCentralCharacter σ (D.coefficientRepresentation ρ) χ ∧
    ∀ μ : Measure G₁, IsHaarMeasure μ →
      (∀ γ : G, IsSemisimple D C γ → Nonempty (StableClassMeasures D C μ γ)) ∧
      ∃ (m : ℕ) (packet : Fin m → RealRepresentation.{u,v,w,h} D C)
        (f : Fin m → TestFunction σ χ),
        0 < m ∧
        (Pairwise fun i j => ¬ (packet i).IsEquivalent (packet j)) ∧
        (∀ i, IsPacketMember D C ρ μ χ (packet i)) ∧
        (∀ P : RealRepresentation.{u,v,w,h} D C,
          IsPacketMember D C ρ μ χ P → ∃ i, P.IsEquivalent (packet i)) ∧
        (∀ i, HasSignedPseudoCoefficientTraces D C ρ μ (packet i) (f i) ∧
          HasStableOrbitalValues D C ρ μ (f i).toFun) ∧
        HasStableOrbitalValues D C ρ μ (packetAverage D f) ∧
        ∀ P : RealRepresentation.{u,v,w,h} D C,
          HasCentralCharacter σ P.linearAction χ⁻¹ →
          (∀ i : ℕ, FiniteDimensional ℂ (relativeCohomology D C ρ P i)) ∧
          P.HasTrace μ (packetAverage D f)
            (eulerPoincare D C ρ P / ((m * componentCount σ : ℕ) : ℂ))

end Statement

end Langlands.Shimura.KottwitzReal
