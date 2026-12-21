import Langlands.Endoscopy.CoTempered.ArthurSection
import Langlands.Endoscopy.CoTempered.ArthurLifts
import Langlands.Endoscopy.CoTempered.PacketStage
import Langlands.Endoscopy.Classification.GenericRealization

/-! # Arthur-normalized operators on co-tempered packet inductions -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered

open GenericIntertwining Langlands.Endoscopy.Classification Packet
open Langlands.LocalFactor.CommonClosureWeilDeligne WeylInversions
open scoped Classical

universe u v w i g r o a d f l j

section Families

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {V : Type r} [AddCommGroup V] [Module ℂ V]
  {D : Parabolic G} {Ω : Type j} [Monoid Ω]

/-- Artin factors of the same dual weight spaces along a line of unramified
characters. Only regular L-values in the convergence region are used. -/
def ArthurLifts.OnLine {π : Representation ℂ D.M V} {t : Ω → Lift D D}
    {κ εhalf : Ω → ℂ} (H : ArthurLifts.{d,f,l} π t κ εhalf) (a : Ω)
    (C : ArthurSection D (t a).pullback) : Prop :=
  let := H.prime
  let I := reverses (ClassicalWeight.positiveWeights H.L) (move (H.s a))
  ∃ shift : ClassicalWeight.Weight H.n →+ ℂ,
    (∀ z ∈ C.region, ∀ s : ℂ, s = 0 ∨ s = 1 →
      ∃ points : ∀ β : I, SpectralRegularPoint H.F H.E (H.pair β) H.Φ,
        (∀ β, (points β).val = s + z * shift β.val) ∧
        C.L z s = ∏ β : I, (spectralLValue H.F H.E (H.pair β) H.Φ (points β) : ℂ)) ∧
    (∀ z s : ℂ, C.epsilon z s = ∏ β ∈ I,
      (conditionalEpsilonValue H.F H.e H.σ H.system H.E H.ψ H.μ.val (H.pair β) (H.cont β)
        H.Φ (s + z * shift β) : ℂ))

/-- Restricted same-Levi inputs at the unitary point, with the same line
of normalization for every translate of the inducing representation. -/
structure ArthurOperatorData (π : Representation ℂ D.M V) (t : Ω → Lift D D)
    (κ : Ω → ℂ) (F : ∀ τ : Representation ℂ D.M V, SameLeviFamily D.M τ) where
  closed : IsClosed (D.M : Set G)
  smooth : IsSmooth π
  line : ∀ a, ArthurSection D (t a).pullback
  lifts : ArthurLifts.{d,f,l} π t κ (fun a => (line a).epsilon 0 (1/2))
  factors : ∀ a, lifts.OnLine a (line a)
  regular : ∀ a, (line a).Regular π (F π)
  translated : ∀ a b, (line b).Regular ((t a).act π) (F _)
  identity : ∀ f : D.sections π, F π D.toLevi D.toLevi f = f
  product : ∀ a b, (F π (t a).pullback (t (b * a)).pullback).comp
    (F π D.toLevi (t a).pullback) = F π D.toLevi (t (b * a)).pullback
  conjugate : ∀ a b (h : (t a).Transports (t (b * a)).pullback (t b).pullback),
    (h.left π 1).comp (F π (t a).pullback (t (b * a)).pullback) =
      (F ((t a).act π) D.toLevi (t b).pullback).comp ((t a).transports_pullback.left π 1)

end Families

/-- The unpaired inputs for the multiplicative action and the implication
for packet coordinates when the separate extension law is supplied. -/
def ArthurPacketOperatorsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} [NonarchimedeanGroup (B.group x).X]
    (p : B.Presentation x) (Z : ∀ c : p.Class, R.GenericRealization p c),
    x.G.CoTempered x.ψ →
    (∀ c, ArthurOperatorData.{g,r,d,f,l,0} ((Z c).model.rep (R.linear.inducing p c))
      (Z c).lift (Z c).scalar (Z c).family) →
    (∀ c, R.NormalizedUnit p c ∧ ∃ T : R.Translates p c,
      T.Natural ∧ T.Composes) ∧
    ((∀ c, R.ExtensionMultiplicative p c) → PacketCoordinates.Normalized R p)

end Langlands.Endoscopy.CoTempered
