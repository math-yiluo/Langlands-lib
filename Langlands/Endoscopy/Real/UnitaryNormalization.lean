import Langlands.Endoscopy.Real.UnitaryBaseChange
import Langlands.Endoscopy.PinnedTwist
import Langlands.Endoscopy.WhittakerTwist
import Langlands.Endoscopy.Real.LocalFormProduct
import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Representation.Archimedean.StandardModule
import Langlands.Representation.RealReductive.Representation
import Langlands.Analysis.OperatorTraceProof
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Whittaker normalization for the simple standard real unitary datum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Real.Unitary
open Parameter Whittaker HarmonicAnalysis SimultaneousTransfer RealReductive
open Analysis.OperatorIdeals MeasureTheory

universe u v w t r s
local instance : IsModuleTopology ℝ ℂ := isModuleTopologyOfFiniteDimensional

local instance glMeasurable (N : ℕ) : MeasurableSpace (ComplexGL N) := borel _
local instance unitaryMeasurable (N : ℕ) : MeasurableSpace (groupU N) := borel _
local instance glBorel (N : ℕ) : BorelSpace (ComplexGL N) := ⟨rfl⟩
local instance unitaryBorel (N : ℕ) : BorelSpace (groupU N) := ⟨rfl⟩

/-- Realization of the test space in the chosen Haar coordinate. -/
structure TestModel (G : Type) [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (X : Tests.{u,v}) where
  measure : Measure G
  haar : measure.IsHaarMeasure
  fn : X.Test →ₗ[ℂ] (G → ℂ)
  injective : Function.Injective fn
  continuous : ∀ f, Continuous (fn f)
  compact : ∀ f, HasCompactSupport (fn f)

section Traces
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {X : Tests.{u,v}} {F : TestModel G X} {π : HilbertRepresentation.{0,w} G}

/-- Integrated action on the chosen test space, with the trace-class input explicit. -/
structure Integrated (F : TestModel G X) (π : HilbertRepresentation.{0,w} G) where
  act : X.Test →ₗ[ℂ] (π.Space →L[ℂ] π.Space)
  integral : ∀ f x, Integrable (fun g => F.fn f g • π.action g x) F.measure ∧
    act f x = ∫ g, F.fn f g • π.action g x ∂F.measure
  traceClass : ∀ f, IsTraceClass (act f)

def Integrated.trace (D : Integrated F π) (A : π.Space →L[ℂ] π.Space) : X.Test →ₗ[ℂ] ℂ where
  toFun f := operatorTrace ((D.act f).comp A)
  map_add' f g := by
    rw [map_add, ContinuousLinearMap.add_comp]
    exact operatorTrace_add _ _ (isTraceClass_precomp _ A (D.traceClass f))
      (isTraceClass_precomp _ A (D.traceClass g))
  map_smul' c f := by
    rw [map_smul, ContinuousLinearMap.smul_comp]
    exact operatorTrace_smul _ _ (isTraceClass_precomp _ A (D.traceClass f))

theorem Integrated.trace_smul (D : Integrated F π) (c : ℂ) (A : π.Space →L[ℂ] π.Space)
    (f : X.Test) : D.trace (c • A) f = c * D.trace A f := by
  change operatorTrace ((D.act f).comp (c • A)) = _
  rw [ContinuousLinearMap.comp_smul]
  exact operatorTrace_smul _ _ (isTraceClass_precomp _ A (D.traceClass f))

/-- Ordinary or twisted orbital integral on the left centralizer quotient. -/
def IsOrbital [IsTopologicalGroup G] [BorelSpace G] (F : TestModel G X) (θ : MulAut G) (δ : G) (O : X.Test →ₗ[ℂ] ℂ) : Prop :=
  let B := TwistedSpace.ofAut θ
  let H := B.centralizer δ
  ∃ (_ : MeasurableMul H) (μ : Measure H) (_ : μ.IsHaarMeasure) (_ : μ.IsMulRightInvariant)
    (_ : MeasurableSpace (QuotientIntegration.LeftQuotient H))
    (_ : BorelSpace (QuotientIntegration.LeftQuotient H))
    (ν : Measure (QuotientIntegration.LeftQuotient H)),
    QuotientIntegration.IsCompatible H F.measure μ ν ∧
    ∀ f, Integrable (B.orbitFunction δ (F.fn f)) ν ∧ O f = B.orbitalIntegral δ ν (F.fn f)
end Traces

/-- The terms in the Artin convention for raw orbital integrals. -/
structure Factors where
  epsilon : UnitaryAdditiveCharacter ℝ → ℂˣ
  Inew : ℂˣ
  II : ℂˣ
  III : ℂˣ
  IV : ℝ
  IV_pos : 0 < IV

def Factors.artin (D : Factors) (ψ : UnitaryAdditiveCharacter ℝ) : ℂ :=
  D.epsilon ψ * ((D.Inew : ℂ) * D.III)⁻¹ * D.II * D.IV

/-- Orbital data for the simple standard datum. All stable sums here use raw integrals. -/
structure Geometry (N : ℕ) (ψ : UnitaryAdditiveCharacter ℝ) (X Y : Tests.{u,v}) where
  source : TestModel (ComplexGL N) X
  target : TestModel (groupU N) Y
  δ : X.Index → ComplexGL N
  regularGL : ∀ i, ((δ i * twistGL N (δ i)).val.charpoly).Separable
  twisted : ∀ i, IsOrbital source (twistGL N) (δ i) (X.orbital i)
  γ : Y.Index → groupU N
  regularU : ∀ j, (γ j).val.val.charpoly.Separable
  count : Y.Index → ℕ
  pos : ∀ j, 0 < count j
  point : ∀ j, Fin (count j) → groupU N
  conjugate : ∀ j k, IsConj (point j k).val (γ j).val
  distinct : ∀ j k l, IsConj (point j k) (point j l) → k = l
  covers : ∀ j (g : groupU N), IsConj g.val (γ j).val → ∃ k, IsConj g (point j k)
  ordinary : ∀ j, Fin (count j) → Y.Test →ₗ[ℂ] ℂ
  orbits : ∀ j k, IsOrbital target 1 (point j k) (ordinary j k)
  stable : ∀ j, Y.orbital j = ∑ k, ordinary j k
  artin : Matching X Y
  factors : artin.regular → X.Index → Factors
  index : artin.regular → X.Index → ℝ
  index_pos : ∀ j i, 0 < index j i
  support : ∀ j i, artin.coeff j i ≠ 0 ↔ IsConj (δ i * twistGL N (δ i)) (γ j.val).val
  coefficient : ∀ j i, artin.coeff j i ≠ 0 →
    artin.coeff j i = (index j i : ℂ) * (factors j i).artin ψ
  determines : artin.Determines
  transfer : X.Q →ₗ[ℂ] Y.Q
  transfers : artin.IsTransfer transfer

variable {n : ℕ} {ψ : UnitaryAdditiveCharacter ℝ} {X Y : Tests.{u,v}}
  {d : Discrete (n+1)}

/-- A pair of actual tests is matched by the orbital equations alone. -/
def Geometry.Matches (D : Geometry (n+1) ψ X Y) (f : X.Test) (h : Y.Test) : Prop :=
  ∀ j : D.artin.regular, Y.orbital j.val h = D.artin.row j f

/-- Only the first `N` positions occur in the normalized induction. -/
def angular {N : ℕ} (m : Fin N → ℤ) (i : ℕ) (z : ℂˣ) : ℂ :=
  if h : i < N then ((z : ℂ) / ‖(z : ℂ)‖) ^ m ⟨i,h⟩ else 1

/-- Smooth normalized principal series, its unitary globalization, and Whittaker extension. -/
structure LinearSide (d : Discrete (n+1)) (ψ : UnitaryAdditiveCharacter ℝ)
    (F : TestModel (ComplexGL (n+1)) X) where
  m : Fin (n+1) → ℤ
  weights : HasWeights d.param m
  V : Type t
  [add : AddCommGroup V]
  [moduleV : Module ℂ V]
  ρ : Representation ℂ (ComplexGL (n+1)) V
  identify : V ≃ₗ[ℂ] Langlands.Archimedean.principalSeries ℂ (n+1) (angular m)
  translate : ∀ g v x, (identify (ρ g v)).val x = (identify v).val (x * g)
  hilbert : HilbertRepresentation.{0,w} (ComplexGL (n+1))
  irreducible : hilbert.IsIrreducible
  unitary : hilbert.IsUnitary
  embed : V →ₗ[ℂ] hilbert.Space
  injective : Function.Injective embed
  dense : DenseRange embed
  equivariant : ∀ g v, embed (ρ g v) = hilbert.action g (embed v)
  ℓ : functionals (GeneralLinear.upperUnipotent (n+1) ℂ) (standardCharacter ψ.tracePullback n) ρ
  separating : Function.Injective (coefficientMap ρ ℓ)
  W : WhittakerTwist (twistGL (n+1)) ρ ℓ
  op : hilbert.Space →L[ℂ] hilbert.Space
  extendsW : ∀ v, op (embed v) = embed (W.op v)
  integrated : Integrated F hilbert

attribute [instance] LinearSide.add LinearSide.moduleV

/-- A finite list of occurrences over an independently supplied discrete packet relation. -/
structure Packet (d : Discrete (n+1)) (F : TestModel (groupU (n+1)) Y)
    (belongs : Discrete (n+1) → HilbertRepresentation.{0,r} (groupU (n+1)) → Prop) where
  Occ : Type s
  [finiteOcc : Fintype Occ]
  nonempty : Nonempty Occ
  π : Occ → HilbertRepresentation.{0,r} (groupU (n+1))
  irreducible : ∀ i, (π i).IsIrreducible
  unitary : ∀ i, (π i).IsUnitary
  members : ∀ τ, belongs d τ ↔ ∃ i, (π i).IsEquivalent τ
  separated : ∀ i j, (π i).IsEquivalent (π j) → i = j
  integrated : ∀ i, Integrated F (π i)

attribute [instance] Packet.finiteOcc

/-- The pinned trace character is fixed by the signed conjugate inverse transpose. -/
theorem pinned (ψ : UnitaryAdditiveCharacter ℝ) (g : GeneralLinear.upperUnipotent (n+1) ℂ) :
    standardCharacter ψ.tracePullback n (upperTwist Complex.conjAe conj_sq (n+1) g) =
    standardCharacter ψ.tracePullback n g :=
  standardCharacter_trace_upperTwist Complex.conjAe conj_sq ψ g

variable {belongs : Discrete (n+1) → HilbertRepresentation.{0,r} (groupU (n+1)) → Prop}
  {F : TestModel (ComplexGL (n+1)) X} {E : TestModel (groupU (n+1)) Y}

/-- Each occurrence contributes its ordinary trace, with coefficient one. -/
def Packet.sum (P : Packet d E belongs) : Y.Test →ₗ[ℂ] ℂ :=
  ∑ i, (P.integrated i).trace 1

def Packet.IsStableSum (P : Packet d E belongs) (S : Y.Q →ₗ[ℂ] ℂ) : Prop :=
  ∀ h : Y.Test, S (Y.classOf h) = P.sum h

def StableSumStatement (P : Packet d E belongs) : Prop :=
  ∃ S, P.IsStableSum S

def LinearSide.twisted (L : LinearSide d ψ F) : X.Test →ₗ[ℂ] ℂ :=
  L.integrated.trace L.op

def Geometry.pair (D : Geometry (n+1) ψ X Y) (L : LinearSide d ψ D.source)
    (S : Y.Q →ₗ[ℂ] ℂ) : LocalFormPair :=
  LocalFormPair.ofTransfer L.twisted S (D.transfer.comp X.classOf)

/-- The spectral identity on matching tests, independent of the comparison method. -/
def WhittakerIdentity (D : Geometry (n+1) ψ X Y) (L : LinearSide d ψ D.source)
    (P : Packet d D.target belongs) : Prop :=
  ∀ f h, D.Matches f h → L.twisted f = P.sum h

def StandardCharacterStatement (D : Geometry (n+1) ψ X Y) (L : LinearSide d ψ D.source)
    (P : Packet d D.target belongs) : Prop :=
  StableSumStatement P ∧ WhittakerIdentity D L P

/-- A second extension in the same smooth and Hilbert models. -/
structure ComparisonOperator (L : LinearSide d ψ F) where
  A : L.V ≃ₗ[ℂ] L.V
  intertwining : ∀ g v, A (L.ρ g v) = L.ρ (twistGL (n+1) g) (A v)
  involutive : Function.Involutive A
  op : L.hilbert.Space →L[ℂ] L.hilbert.Space
  extendsA : ∀ v, op (L.embed v) = L.embed (A v)

/-- A multiplier measured on the Whittaker line of the *comparison* operator. -/
def OperatorMultiplier {L : LinearSide d ψ F} (C : ComparisonOperator L) (a : ℂˣ) : Prop :=
  ∀ v, L.ℓ.val (C.A v) = (a : ℂ) * L.ℓ.val v

/-- Stable values on the regular locus, in complex matrix coordinates. -/
def StableValues {N : ℕ} (Θ : groupU N → ℂ) : Prop :=
  ∀ γ γ' : groupU N, γ.val.val.charpoly.Separable → IsConj γ.val γ'.val → Θ γ = Θ γ'

/-- A second system of rows on the same regular set and measures. Its normalization
is specified by integration against stable functions, independently of the packet. -/
structure NormTransfer (D : Geometry (n+1) ψ X Y) where
  coeff : D.artin.regular → X.Index →₀ ℂ
  support : ∀ j i, coeff j i ≠ 0 →
    IsConj (D.δ i * twistGL (n+1) (D.δ i)) (D.γ j.val).val
  transfer : X.Q →ₗ[ℂ] Y.Q
  transfers : (Matching.mk D.artin.regular coeff).IsTransfer transfer
  norm : ComplexGL (n+1) → groupU (n+1)
  norm_ae : ∀ᵐ δ ∂D.source.measure, (δ * twistGL (n+1) δ).val.charpoly.Separable ∧
    IsConj (δ * twistGL (n+1) δ) (norm δ).val
  push : ∀ Θ : groupU (n+1) → ℂ, StableValues Θ →
    ∀ f h, Y.classOf h = transfer (X.classOf f) →
      Integrable (fun δ => D.source.fn f δ * Θ (norm δ)) D.source.measure →
      Integrable (fun γ => D.target.fn h γ * Θ γ) D.target.measure →
      (∫ δ, D.source.fn f δ * Θ (norm δ) ∂D.source.measure) =
      ∫ γ, D.target.fn h γ * Θ γ ∂D.target.measure

/-- A multiplier on transfers of tests, from norm rows to Artin rows. -/
def GeometricMultiplier {D : Geometry (n+1) ψ X Y} (R : NormTransfer D) (b : ℂˣ) : Prop :=
  ∀ j, D.artin.coeff j = (b : ℂ) • R.coeff j

/-- The quasi-split sign in the regular comparison with the compact inner form. -/
def quasiSplitSign (N : ℕ) : ℂ := (-1) ^ (N / 2 * (N - N / 2))

/-- Independent normalization problem. Neither side uses a spectral identity. -/
def ScalarComparisonStatement {D : Geometry (n+1) ψ X Y} {L : LinearSide d ψ D.source}
    (C : ComparisonOperator L) (R : NormTransfer D) : Prop :=
  ∃ a b : ℂˣ, OperatorMultiplier C a ∧ GeometricMultiplier R b ∧
    (a : ℂ) * (b : ℂ) = quasiSplitSign (n+1)

/-- Distributional form required of the second extension and norm transfer. -/
def IntegratedComparison {D : Geometry (n+1) ψ X Y} {L : LinearSide d ψ D.source}
    (C : ComparisonOperator L) (R : NormTransfer D) (P : Packet d D.target belongs) : Prop :=
  ∀ f h, Y.classOf h = R.transfer (X.classOf f) →
    L.integrated.trace C.op f = quasiSplitSign (n+1) * P.sum h

section Bridges
variable {D : Geometry (n+1) ψ X Y}

/-- An involutive comparison extension acts on the Whittaker line by a sign. -/
theorem OperatorMultiplier.square {L : LinearSide d ψ F} {C : ComparisonOperator L}
    {a : ℂˣ} (ha : OperatorMultiplier C a) : (a : ℂ) ^ 2 = 1 := by
  have h : ∃ v, L.ℓ.val v ≠ 0 := by
    by_contra! hz
    apply L.W.nonzero
    apply Subtype.ext
    exact LinearMap.ext hz
  obtain ⟨v, hv⟩ := h
  have he := ha (C.A v)
  rw [C.involutive v, ha v, ← mul_assoc] at he
  apply mul_right_cancel₀ hv
  rw [pow_two, one_mul, ← he]

theorem OperatorMultiplier.op_eq {L : LinearSide d ψ F} {C : ComparisonOperator L}
    {a : ℂˣ} (ha : OperatorMultiplier C a) : C.op = (a : ℂ) • L.op := by
  have h (v : L.V) : C.A v = (a : ℂ) • L.W.op v := by
    apply L.separating
    ext g
    obtain ⟨x, rfl⟩ := (twistGL (n+1)).surjective g
    change L.ℓ.val (L.ρ (twistGL (n+1) x) (C.A v)) =
      L.ℓ.val (L.ρ (twistGL (n+1) x) ((a : ℂ) • L.W.op v))
    rw [← C.intertwining, ha, map_smul, ← L.W.intertwine, map_smul, L.W.normalized]
    rfl
  apply DFunLike.coe_injective
  apply L.dense.equalizer C.op.continuous ((a : ℂ) • L.op).continuous
  funext v
  simp only [Function.comp_apply, C.extendsA, h, map_smul, smul_apply,
    L.extendsW]

theorem OperatorMultiplier.trace_eq {L : LinearSide d ψ F} {C : ComparisonOperator L}
    {a : ℂˣ} (ha : OperatorMultiplier C a) (f : X.Test) :
    L.integrated.trace C.op f = (a : ℂ) * L.twisted f := by
  rw [ha.op_eq, Integrated.trace_smul]
  rfl

private theorem detect (D : Geometry (n+1) ψ X Y) (x y : Y.Q)
    (h : ∀ j : D.artin.regular, Y.eval j.val x = Y.eval j.val y) : x = y := by
  obtain ⟨g, hg⟩ := Submodule.Quotient.mk_surjective Y.kernel (x - y)
  rw [← sub_eq_zero, ← hg, Submodule.Quotient.mk_eq_zero]
  apply D.determines
  intro j
  change Y.eval j.val (Submodule.Quotient.mk g) = 0
  rw [hg, map_sub, h j, sub_self]

theorem Geometry.matches_iff (D : Geometry (n+1) ψ X Y) (f : X.Test) (h : Y.Test) :
    D.Matches f h ↔ Y.classOf h = D.transfer (X.classOf f) := by
  constructor
  · intro hm
    apply detect D
    intro j
    rw [D.transfers f j]
    exact hm j
  · intro he j
    change Y.eval j.val (Y.classOf h) = _
    rw [he, D.transfers f j]

theorem GeometricMultiplier.transfer_eq {R : NormTransfer D} {b : ℂˣ}
    (hb : GeometricMultiplier R b) (f : X.Test) :
    D.transfer (X.classOf f) = (b : ℂ) • R.transfer (X.classOf f) := by
  apply detect D
  intro j
  rw [D.transfers f j, map_smul, R.transfers f j]
  change Finsupp.linearCombination ℂ X.orbital (D.artin.coeff j) f =
    (b : ℂ) • Finsupp.linearCombination ℂ X.orbital (R.coeff j) f
  rw [hb j, map_smul, LinearMap.smul_apply]

/-- Integrated twisted character represented by the signed norm pullback. -/
def ComparisonOperator.HasNormDensity {L : LinearSide d ψ F} (C : ComparisonOperator L)
    (ν : ComplexGL (n+1) → groupU (n+1)) (Θ : groupU (n+1) → ℂ) : Prop :=
  ∀ f, Integrable (fun δ => F.fn f δ * Θ (ν δ)) F.measure ∧
    L.integrated.trace C.op f = quasiSplitSign (n+1) * ∫ δ, F.fn f δ * Θ (ν δ) ∂F.measure

def Packet.HasDensity (P : Packet d E belongs) (Θ : groupU (n+1) → ℂ) : Prop :=
  ∀ h, Integrable (fun γ => E.fn h γ * Θ γ) E.measure ∧
    P.sum h = ∫ γ, E.fn h γ * Θ γ ∂E.measure

theorem integrated_of_densities {L : LinearSide d ψ D.source} {C : ComparisonOperator L}
    {R : NormTransfer D} {P : Packet d D.target belongs}
    {Θ : groupU (n+1) → ℂ} (hΘ : StableValues Θ)
    (hC : C.HasNormDensity R.norm Θ) (hP : P.HasDensity Θ) :
    IntegratedComparison C R P := by
  intro f h he
  rw [(hC f).2, R.push Θ hΘ f h he (hC f).1 (hP h).1, (hP h).2]

/-- The two independently measured multipliers act on opposite sides of the pair. -/
theorem pair_values {L : LinearSide d ψ D.source} {C : ComparisonOperator L}
    {R : NormTransfer D} {P : Packet d D.target belongs} {S : Y.Q →ₗ[ℂ] ℂ}
    {a b : ℂˣ} (ha : OperatorMultiplier C a) (hb : GeometricMultiplier R b)
    (hS : P.IsStableSum S) (hc : IntegratedComparison C R P) (f : X.Test) :
    (a : ℂ) * (D.pair L S).twisted f = quasiSplitSign (n+1) * S (R.transfer (X.classOf f)) ∧
    (D.pair L S).stable f = (b : ℂ) * S (R.transfer (X.classOf f)) := by
  constructor
  · obtain ⟨h, he⟩ := Submodule.Quotient.mk_surjective Y.kernel (R.transfer (X.classOf f))
    change Y.classOf h = _ at he
    change (a : ℂ) * L.twisted f = _
    rw [← ha.trace_eq, hc f h he, ← hS h, he]
  · change S (D.transfer (X.classOf f)) = _
    rw [hb.transfer_eq, map_smul, smul_eq_mul]

theorem identity_iff_pair {L : LinearSide d ψ D.source} {P : Packet d D.target belongs}
    {S : Y.Q →ₗ[ℂ] ℂ} (hS : P.IsStableSum S) :
    WhittakerIdentity D L P ↔ (D.pair L S).twisted = (D.pair L S).stable := by
  constructor
  · intro hw
    apply LinearMap.ext
    intro f
    change L.twisted f = S (D.transfer (X.classOf f))
    obtain ⟨h, he⟩ := Submodule.Quotient.mk_surjective Y.kernel (D.transfer (X.classOf f))
    change Y.classOf h = _ at he
    rw [hw f h ((D.matches_iff f h).mpr he), ← hS h, he]
  · intro hpair f h hm
    have he := D.matches_iff f h |>.mp hm
    rw [← hS h, he]
    exact DFunLike.congr_fun hpair f

end Bridges

/-- Conditional reduction in the positive-rank discrete case, with all analytic
and normalization hypotheses exposed. -/
def NormalizationReductionStatement : Prop :=
  ∀ (n : ℕ) (d : Discrete (n+1)) (ψ : UnitaryAdditiveCharacter ℝ)
    (X Y : Tests.{u,v}) (D : Geometry (n+1) ψ X Y)
    (belongs : Discrete (n+1) → HilbertRepresentation.{0,r} (groupU (n+1)) → Prop)
    (P : Packet.{u,v,r,s} d D.target belongs) (L : LinearSide.{u,v,w,t} d ψ D.source)
    (C : ComparisonOperator L) (R : NormTransfer D) (S : Y.Q →ₗ[ℂ] ℂ),
    P.IsStableSum S → IntegratedComparison C R P → ScalarComparisonStatement C R →
    (D.pair L S).twisted = (D.pair L S).stable ∧ StandardCharacterStatement D L P

end Langlands.Endoscopy.Real.Unitary
