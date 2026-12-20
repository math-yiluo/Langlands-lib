import Langlands.Endoscopy.Tempered.RealLeviSeparationStatement
import Langlands.Endoscopy.Tempered.WeakLeviTests
import Langlands.Endoscopy.Tempered.SimultaneousTestsStatement

/-! # Archimedean factors of the weak intertwining comparison -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization
open Signs Simultaneous

universe i s l j a g h c d u x z v r q p y

variable {I : Type i} [Fintype I] {B : Signs I} {M : B.Presentation.{i,s}}

/-- Induction occurrences and real packet pairings at one place. The two
base-point contributions are the constituent character at `origin` and
the residual normalization `scalar` on the inducing member. -/
structure RealInduction (P : RealPacket.{i,s,l,j} M) where
  D : RealPlace.{a,g}
  S : D.Spectrum.{a,g,h,c}
  regular : S.Regular
  fibres : S.Fibres.{a,g,h,c,j,d} P.members
  U : Type u
  [group : AddCommGroup U]
  fromLevi : P.L →+ U
  origin : U
  pairing : S.C → AddChar U ℂ
  invariant : ∀ i, pairing (S.conjugate i) = pairing i
  restrict : ∀ m k t, pairing (fibres.slot m k) (fromLevi t) =
    Packet.parityCharacter (P.label m t)
  scalar : P.members → ℂ
  nonzero : ∀ m, scalar m ≠ 0

attribute [instance] RealInduction.group

namespace RealInduction
variable {P : RealPacket.{i,s,l,j} M} (K : RealInduction.{i,s,l,j,a,g,h,c,d,u} P)

def weight (i : K.S.C) : ℂ := K.pairing i K.origin

abbrev space (m : P.members) (k : K.fibres.J m) := (K.S.π (K.fibres.slot m k)).Space

variable {F : Type r} {H : Space.{q,r} F}

/-- The decomposition of the operator model at one component. The action
identity concerns the actual image of an allowed test. The normalized operator
on each occurrence includes the extended packet weight. -/
structure Splitting (W : Model.{q,p,r} H) (ψ : K.D.allowed → F) (b : K.U) where
  inc : ∀ m k, K.space m k →ₗ[ℂ] W.V
  proj : ∀ m k, W.V →ₗ[ℂ] K.space m k
  left : ∀ m k x, proj m k (inc m k x) = x
  total : ∀ y, ∑ m, ∑ k, inc m k (proj m k y) = y
  integrated : ∀ t m k x, W.action (ψ t) (inc m k x) =
    inc m k (K.D.act (K.S.π (K.fibres.slot m k)) (K.D.full t.val) x)
  normalized : ∀ m k x, W.R (inc m k x) =
    (K.scalar m * K.pairing (K.fibres.slot m k) b) • inc m k x
  continuous : ∀ t j m k,
    Continuous (fun x => W.dual (ψ t) j (W.R (W.action (ψ t) (inc m k x))))

variable {X : Type x} {L : Lifts.{x,z} X}

/-- Localization of the common lifts in the ambient component group and
constituent relations for the very models selected by the normalizers. -/
structure Localizes (e : X ↪ M.S) (Q : Place.{x,z,q,p,r,y} L F)
    (ψ : K.D.allowed → F) where
  component : Q.loc.C → K.U
  based : ∀ b, component (Q.loc.component (L.component b)) =
    K.origin + K.fromLevi (P.restrict (e b))
  split : ∀ b, K.Splitting (Q.operator (Q.loc.normalizer (L.u b))) ψ
    (component (Q.loc.fromN (Q.loc.normalizer (L.u b))))

variable {V : Type v} {A : V → RealPacket.{i,s,l,j} M}

/-- The Levi trace retains all constituent weights at the origin. -/
def traces (R : ∀ v, RealInduction.{i,s,l,j,a,g,h,c,d,u} (A v)) : TraceData A where
  Y v := (R v).D.allowed
  trace v := (R v).fibres.trace (R v).weight
  scalar v := (R v).scalar
  nonzero v := (R v).nonzero

end RealInduction

/-- The real input to Levi isolation, on the matrices of the simultaneous tests. -/
def RealLeviExpansionStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {B : Signs I} {M : B.Presentation.{i,s}}
    {V : Type v} [Fintype V] {A : V → RealPacket.{i,s,l,j} M}
    (R : ∀ v, RealInduction.{i,s,l,j,a,g,h,c,d,u} (A v))
    {X : Type x} {L : Lifts.{x,z} X} (e : X ↪ M.S)
    {F : V → Type r} (Q : ∀ v, Place.{x,z,q,p,r,y} L (F v))
    (ψ : ∀ v, (R v).D.allowed → F v),
    (∀ v, Nonempty ((R v).Localizes e (Q v) (ψ v))) →
    let T := RealInduction.traces R
    (∀ v, Nonempty (T.Y v)) ∧
    (∀ v, LinearIndependent ℂ ((T.tests e).trace v)) ∧
    T.Expands e (fun v b t => ((Q v).block b (ψ v t)).matrix.trace)

end Langlands.Endoscopy.Tempered.WeakGlobalization
