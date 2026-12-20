import Langlands.Endoscopy.Tempered.WeakPlaces
import Langlands.Endoscopy.Tempered.WeakComponents

/-! # Global data for the restricted weak comparison at a finite place -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization
open NumberField Parameter Parameter.GlobalGL Parameter.LocalKind Real.RestrictedTrace

universe i k u w t s m r n l j
variable {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
  {D : LocalData I W} {P : Setting.{k,u}} {A : D.Simple P.C}

/-- The simple archimedean images, before taking the sum. `base` marks
one set of places before using the repetitions of their packet labels. -/
structure Infinity (P : Setting.{k,u}) (A : D.Simple P.C) where
  all : P.V = Finset.univ
  base : Finset (InfinitePlace P.K)
  nonempty : base.Nonempty
  pieces : InfinitePlace P.K → Block (LocalLabel archimedean P.W) → Multiset Atom
  target : ∀ v, P.Local v → Bool
  simple : InfinitePlace P.K → I → Multiset Atom
  decompose : ∀ v a, pieces v ⟨D.rank a, P.component v (D.rank a) (A.mu a), 1⟩ = simple v a
  fibre : InfinitePlace P.K → I → Fibre (FormalSum (LocalLabel archimedean P.W))
  discrete : ∀ v a, (fibre v a).Square (localize (P.component v) {A.entry a})
  distinct : ∀ v a, (simple v a).Nodup
  bound : ℕ
  realShape : D.series = .arthur → ∀ v a,
    ((simple v a).map fun x => if x matches .plane _ then 2 else 1).sum = (D.rank a : ℕ) ∧
    ∀ x ∈ simple v a, (∃ e, x = .line e ∧ D.sign a = false) ∨
      (∃ p, x = .plane p ∧ bound < p ∧ (-1 : ℂ)^p = if D.sign a then -1 else 1)
  gap : D.series = .arthur → ∀ v a b p q, .plane p ∈ simple v a → .plane q ∈ simple v b →
    (a ≠ b ∨ p ≠ q) → bound < Nat.dist p q
  ordinary : D.series = .arthur → ∀ v a, (D.rank a : ℕ) ≠ 1 →
    ∃ p, .plane p ∈ simple v a ∧ ∀ b, .plane p ∈ simple v b → b = a
  mark : D.series = .arthur → ∀ a, (D.rank a : ℕ) = 1 → D.sign a = false ∧
    ∃ v ∈ base, simple v a = {.line true} ∧ ∀ b, b ≠ a → .line true ∉ simple v b
  together : D.series = .arthur → ∀ a b, a ≠ b → (D.rank a : ℕ) = 1 → (D.rank b : ℕ) = 1 →
    ∃ v ∈ base, ∀ d, .line true ∈ simple v d ↔ d = a ∨ d = b
  unitary : D.series = .mok → ∀ v a, (simple v a).card = (D.rank a : ℕ) ∧
    ∀ x ∈ simple v a, ∃ p, x = .angular p ∧ ∀ b, x ∈ simple v b → b = a

namespace Infinity
variable (R : Infinity P A)

def spectrum : Spectrum P where
  pieces := R.pieces
  sign a := A.typeOf a.val.m a.val.label
  target := R.target

/-- The structural rules needed only for lifts in a compatible trace setting. -/
def FamilyTests : Prop :=
  P.seed = A.param → R.spectrum.Prescription ∧
    (R.spectrum.ImageRules →
      (∀ p, P.InFamily p → Finite (Subgroup.center (P.centralizer p)) →
        Nonempty (R.spectrum.Coordinates p)) → Spectrum.Tests (P := P))

/-- Each row is read off from the actual decomposition, omitting inactive parents. -/
def Row (B : Signs I) (v : InfinitePlace P.K) (r : Finset I) : Prop :=
  ∃ x, ∀ a, a ∈ r ↔ B.Active a ∧ x ∈ R.simple v a

/-- Local restrictions and repeated real packet labels. Zero restriction
imposes all the determinant equations at a place with one common scalar. -/
structure Packets {B : Signs I} (M : B.Presentation.{i,m}) where
  packet : InfinitePlace P.K → Signs.RealPacket.{i,m,l,j} M
  scalar : ∀ v ∈ R.base, ∀ a, (packet v).restrict (M.project a) = 0 →
    ∃ c : Bit, ∀ r, R.Row B v r → ∑ i ∈ r, a.val i = c * ∑ i ∈ r, B.z i
  separates : ∀ v ∈ R.base, ∀ y : (packet v).L, y ≠ 0 → ∃ a, (packet v).label a y ≠ 0
  trivial : ∀ v, ∃ a, (packet v).pull a = 0
  copy : (Σ v : ↥R.base, (packet v.val).members) ↪ InfinitePlace P.K
  same : ∀ b, ∃ a, (packet (copy b)).pull a = (packet b.1.val).pull b.2

/-- Both sign identifications, the component sets and the two uses of real packets. -/
def ComponentTests : Prop :=
  ∀ (G : D.signs.Presentation.{i,s}) (M : D.signs.residual.Presentation.{i,m})
    (U : D.signs.Presentation.{i,r}) (L : D.signs.residual.Presentation.{i,n}),
    D.signs.Identifies G U ∧ D.signs.residual.Identifies M L ∧
    (∀ c, D.signs.Pattern c → Signs.Comparison G M U L c) ∧
    (∀ T : R.Packets.{i,k,u,w,m,l,j} M, Signs.Covers T.packet) ∧
    (D.series = .mok → ∀ T : R.Packets.{i,k,u,w,s,l,j} G, Signs.Covers T.packet)

end Infinity

/-- The prescribed local data, chosen simple globalizations and real profiles
supply the assembled standard image and the tests for restricted comparison. -/
def WeakGlobalizationStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {W : Type w} [Group W] [TopologicalSpace W]
    (D : LocalData I W) (P : Setting.{k,u}) [CompactSpace (Global.AdeleQuotient P.E)]
    (A : D.Simple P.C) (H : Places.{i,k,u,w,t} P A) (R : Infinity P A),
    A.Assembled ∧ H.FiniteTests ∧ R.FamilyTests ∧ R.ComponentTests.{i,k,u,w,s,m,r,n,l,j}

end Langlands.Endoscopy.Tempered.WeakGlobalization
