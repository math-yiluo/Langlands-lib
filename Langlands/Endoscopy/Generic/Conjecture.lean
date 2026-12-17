import Langlands.Endoscopy.Generic.Datum
import Langlands.Endoscopy.Generic.Parameter
import Langlands.Endoscopy.Generic.Strong
import Langlands.Representation.Smooth.Definitions
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.RepresentationTheory.Character

/-! # The strong generic packet conjecture for a constructed packet -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Parameter

universe u g i s v e

/-- Irreducible component representations labeling the members of a packet
at a fixed Whittaker datum. Isomorphic labels must come from the same member. -/
structure PacketPairing {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W]
    {P : TemperedParameter k W} {S : Type s} [Group S] [Fintype S]
    (_C : P.Components S) (I : Type i) where
  E : I → Type e
  [add : ∀ a, AddCommGroup (E a)]
  [mod : ∀ a, Module ℂ (E a)]
  [finite : ∀ a, FiniteDimensional ℂ (E a)]
  ρ : ∀ a, Representation ℂ S (E a)
  [irr : ∀ a, (ρ a).IsIrreducible]
  distinct : ∀ a b, Nonempty ((ρ a).Equiv (ρ b)) → a = b

attribute [instance] PacketPairing.add PacketPairing.mod PacketPairing.finite PacketPairing.irr

/-- The trace pairing, including the dimension at the identity. -/
def PacketPairing.value {k : LocalKind} {W : Type u} [Group W] [TopologicalSpace W]
    {P : TemperedParameter k W} {S : Type s} [Group S] [Fintype S]
    {C : P.Components S} {I : Type i} (d : PacketPairing C I) (a : I) : S → ℂ :=
  (d.ρ a).character

/-- A constructed smooth packet of a tempered parameter, with its labeling
for the specified Whittaker datum. -/
structure SmoothPacket {F : Type} [Field F] [TopologicalSpace F]
    {G : Type g} [Group G] [TopologicalSpace G] (_w : WhittakerDatum F G)
    {W : Type u} [Group W] [TopologicalSpace W] {P : TemperedParameter .nonarchimedean W}
    {S : Type s} [Group S] [Fintype S] (C : P.Components S) where
  I : Type i
  [finite : Fintype I]
  [nonempty : Nonempty I]
  V : I → Type v
  [add : ∀ a, AddCommGroup (V a)]
  [mod : ∀ a, Module ℂ (V a)]
  π : ∀ a, Representation ℂ G (V a)
  adm : ∀ a, IsAdmissible (π a)
  irr : ∀ a, (π a).IsIrreducible
  distinct : ∀ a b, Nonempty ((π a).Equiv (π b)) → a = b
  pairing : PacketPairing.{u,i,s,e} C I

attribute [instance] SmoothPacket.finite SmoothPacket.nonempty SmoothPacket.add SmoothPacket.mod

/-- Conjecture D.1.1 at a nonarchimedean place for the given packet. -/
def SmoothConjecture {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] (w : WhittakerDatum F G)
    {W : Type u} [Group W] [TopologicalSpace W] {P : TemperedParameter .nonarchimedean W}
    {S : Type s} [Group S] [Fintype S] {C : P.Components S}
    (Q : SmoothPacket.{u,g,i,s,v,e} w C) : Prop :=
  SmoothStrong w.U w.χ Q.π Q.pairing.value

/-- Conjecture D.1.1 at an archimedean place for the given smooth
globalizations and the pairing for `w`. -/
def ContinuousConjecture {F : Type} [Field F] [CharZero F] [TopologicalSpace F]
    {G : Type g} [Group G] [TopologicalSpace G] (w : WhittakerDatum F G)
    {W : Type u} [Group W] [TopologicalSpace W] {P : TemperedParameter .archimedean W}
    {S : Type s} [Group S] [Fintype S] {C : P.Components S}
    {I : Type i} [Fintype I] [Nonempty I] {V : I → Type v}
    [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)] [∀ a, TopologicalSpace (V a)]
    (π : ∀ a, Representation ℂ G (V a)) (d : PacketPairing.{u,i,s,e} C I) : Prop :=
  ContinuousStrong w.U w.χ π d.value

end Langlands.Endoscopy.Generic
