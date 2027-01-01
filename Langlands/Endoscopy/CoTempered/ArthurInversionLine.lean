import Langlands.Endoscopy.CoTempered.ArthurRadicalMap
import Langlands.Endoscopy.CoTempered.ArthurPacketOperators

/-! # Comparing two regular lines by the inverted roots and weights -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned
open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.NonabelianSystem
open Langlands.VirtualRepresentation PadicLift Langlands.Aubert.General WeylInversions
open scoped Classical Pointwise

universe u v l g r o h d

/-- The two finite lists carry different factors. Each inverted weight has a
Weil–Deligne pair and a shift, and each inverted root label has a local constant. -/
structure ArthurInversions {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) where
  Φ : GeometricFrobenius F E
  I : Type
  [finiteI : Fintype I]
  pair : I → Pair.{u,v} F E
  cont : ∀ i, (pair i).toFiniteRepresentation.IsContinuous
  shift : I → ℂ
  R : Type
  [finiteR : Fintype R]
  lam : R → ℂˣ

attribute [instance] ArthurInversions.finiteI ArthurInversions.finiteR

namespace ArthurInversions
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (X Y : ArthurInversions.{u,v} F E)

/-- Compare each factor before taking the product. Frobenius lifts may differ. -/
def Aligned : Prop :=
  (∃ b : X.I ≃ Y.I, ∀ i, X.shift i = Y.shift (b i) ∧
    Nonempty (WeilDeligneRepresentation.Equiv (X.pair i) (Y.pair (b i)))) ∧
  ∃ a : X.R ≃ Y.R, ∀ i, X.lam i = Y.lam (a i)

/-- Spectral values only at regular points of the line. The scalar of the lift
uses the central epsilon value and the inverse product of local constants. -/
def Realizes (e : ReciprocityFamily F) (σ : Assignment.{u,v} F) (law : IsSystem F e σ)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {D : Parabolic G} {Q : LeviParabolic D.M} (C : ArthurSection D Q) (c : ℂ) : Prop :=
  (∀ z ∈ C.region, ∀ s : ℂ, s = 0 ∨ s = 1 →
    ∃ t : ∀ i, CommonClosureWeilDeligne.SpectralRegularPoint F E (X.pair i) X.Φ,
      (∀ i, (t i).val = s + z * X.shift i) ∧
      C.L z s = ∏ i, (spectralLValue F E (X.pair i) X.Φ (t i) : ℂ)) ∧
  (∀ z s : ℂ, C.epsilon z s = ∏ i,
    (conditionalEpsilonValue F e σ law E ψ μ.val (X.pair i) (X.cont i) X.Φ
      (s + z * X.shift i) : ℂ)) ∧
  c = ((∏ i, X.lam i : ℂˣ) : ℂ)⁻¹ * C.epsilon 0 (1/2)

end ArthurInversions

/-- Index the inversion data by the actual two reversal sets. -/
def ArthurLifts.inversions {G : Type g} [Group G] [TopologicalSpace G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {D : Parabolic G} {Ω : Type o} [Monoid Ω]
    {π : Representation ℂ D.M V} {t : Ω → Lift D D} {κ εhalf : Ω → ℂ}
    (H : ArthurLifts.{u,v,l} π t κ εhalf) (a : Ω) (δ : Weight H.n →+ ℂ) :
    letI := H.prime
    ArthurInversions.{u,v} H.F H.E := by
  letI := H.prime
  exact {
    Φ := H.Φ
    I := ↥(reverses (positiveWeights H.L) (move (H.s a)))
    pair := fun i => H.pair i.val
    cont := fun i => H.cont i.val
    shift := fun i => δ i.val
    R := ↥(reverses (labels H.L) (H.s a).act)
    lam := fun i => ((H.splitting.root H.μ (shape H.L i.val)).toRank H.e H.σ H.system H.μ).factor }

/-- Extract the finite factorization for a packet operator. With common radical
coordinates the aligned factorizations give the full regular line comparison. -/
def ArthurInversionLineStatement : Prop :=
  (∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} {Ω : Type o} [Monoid Ω]
    {π : Representation ℂ D.M V} {t : Ω → Lift D D} {κ : Ω → ℂ}
    {A : ∀ τ : Representation ℂ D.M V, SameLeviFamily D.M τ}
    (J : ArthurOperatorData.{g,r,u,v,l,o} π t κ A) (a : Ω),
    let H := J.lifts
    letI := H.prime
    ∃ δ : Weight H.n →+ ℂ,
      (H.inversions a δ).Realizes H.e H.σ H.system H.ψ H.μ (J.line a) (κ a)) ∧
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {e : ReciprocityFamily F} {σ : Assignment.{u,v} F} {law : IsSystem F e σ}
    {ψ : AdditiveCharacter F E} {μ : SelfDualMeasure F E ψ}
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {D : Parabolic G} {w : Lift D D}
    {H : Type h} [Group H] [TopologicalSpace H] [LocallyCompactSpace H]
    [NonarchimedeanGroup H] {D' : Parabolic H} {w' : Lift D' D'}
    {C : ArthurSection D w.pullback} {B : ArthurSection D' w'.pullback} {c b : ℂ}
    {X Y : ArthurInversions.{u,v} F E},
    X.Realizes e σ law ψ μ C c → Y.Realizes e σ law ψ μ B b → X.Aligned Y →
    c = b ∧ (∀ z ∈ C.region ∩ B.region, C.factor z = B.factor z) ∧
    ∀ (j : H →* G) (rad : ∀ n : D'.N, j n ∈ D.N) (q : D.P),
      Continuous j → w.rep⁻¹ = q.val * j w'.rep⁻¹ →
      C.CommonMeasure.{g,h,d} B j rad → (C.region ∩ B.region).Nonempty →
      ∃ ι : w'.domain → w.domain,
        (∀ n : D'.N, ι (Quotient.mk _ n) = Quotient.mk _ (⟨j n,rad n⟩ : D.N)) ∧
        C.MatchesWeyl B ι c b

end Langlands.Endoscopy.CoTempered
