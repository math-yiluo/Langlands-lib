import Langlands.Stabilization.Spectral.AdelicSpectralIdentity
import Langlands.Stabilization.Coefficient.SL2Coefficient
import Langlands.GroupScheme.SpecialLinear

/-! # Labesse–Langlands packets in the identity at two labels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Examples

open Langlands.Global GroupScheme TraceFormula.TwistedDiscrete Coefficient

universe v w v' w' u

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
  {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
  {V : Finset (FinitePlace F)} {E : AdelicEndoscopicFamily.{v,w,v',w',u} S}

/-- Transport of coefficient invariants to the standard quadratic datum. -/
structure TorusCoordinates (E : AdelicEndoscopicFamily.{v,w,v',w',u} S) (a : E.J) where
  L : IntermediateField F (AlgebraicClosure F)
  quadratic : Module.finrank F L = 2
  model : GlobalData F (slTwoDatum L quadratic)
  chart : SL2Coordinates L quadratic model
  sourceKernel : (E.globalData a).H.kernelOrder = model.H.kernelOrder
  targetKernel : (E.globalData a).G.kernelOrder = model.G.kernelOrder
  determinant : j (E.globalData a) = j model
  automorphisms : autComponentOrder (E.datum a).datum = autComponentOrder (slTwoDatum L quadratic)
  centres : delta (E.datum a).datum = delta (slTwoDatum L quadratic)

/-- A finite list of contributing source labels, with their unsigned
multiplicities and the local transfer sign on the target constituent. -/
def SignedRows (P : DiscreteSource.{v,w,v',w'} S)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V)
    (i : I) (total : ℕ) (sign : ℂˣ) : Prop :=
  ∃ (U : Finset (P.Pair V)) (n : P.Pair V → ℕ), (∑ p ∈ U, n p) = total ∧
    (∀ p ∈ U, P.MapsTo ν c p) ∧ ∀ p : P.Pair V, P.MapsTo ν c p →
      P.rows.coeff V p.1 p.2 i = if p ∈ U then n p * (sign : ℂ) else 0

/-- Packet inputs at a level containing the ramification of the contributing tori.
The identity of the component group indexes the principal datum. -/
structure SL2Packet (E : AdelicEndoscopicFamily.{v,w,v',w',u} S)
    (ν : CanonicalInfinitesimalCharacter F G D.smooth) (c : K.Character V) where
  split : G ≅ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  ordinary : D.theta = 1
  trivial : D.omega = 1
  untwisted : ∀ i, (S.rep i).twist = ContinuousLinearEquiv.refl ℂ _
  C : Type
  [group : CommGroup C]
  [finite : Fintype C]
  order : Fintype.card C = 1 ∨ Fintype.card C = 2 ∨ Fintype.card C = 4
  exponent : ∀ x : C, x ^ 2 = 1
  data : C ↪ E.J
  displayed : ∀ x, data x ∈ E.E V
  principal : E.weight (data 1) = 1
  tori : ∀ a ∈ E.E V, a ≠ data 1 → TorusCoordinates E a
  members : Set I
  labels : ∀ i ∈ members, (S.rep i).HasSphericalLabel K V c ∧ S.infinitesimal i = ν
  d : ℕ
  positive : 0 < d
  localSign : I → Place F → C →* ℂˣ
  places : I → Finset (Place F)
  unramified : ∀ i ∈ members, ∀ v ∉ places i, localSign i v = 1
  stable : ∀ i ∈ members, ∀ k ∈ members,
    (E.source (data 1)).transferredPart V ν c i = (E.source (data 1)).transferredPart V ν c k
  rows : ∀ i ∈ members, ∀ x : C, x ≠ 1 →
    SignedRows (E.source (data x)) ν c i (if Fintype.card C = 2 then 2*d else d)
      ((∏ v ∈ places i, localSign i v) x)
  others : ∀ i ∈ members, ∀ a ∈ E.E V, a ∉ Set.range data →
    ∀ p : (E.source a).Pair V, (E.source a).MapsTo ν c p →
      (E.source a).rows.coeff V p.1 p.2 i = 0

attribute [instance] SL2Packet.group SL2Packet.finite

def SL2Packet.pairing {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
    (X : SL2Packet E ν c) (i : I) : X.C →* ℂˣ := ∏ v ∈ X.places i, X.localSign i v

/-- MW X.8.1(2) in the ordinary SL₂ case, Labesse–Langlands §6. -/
def SL2PacketStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : AdelicTwist F G} {K : AdelicLevels F G} {ram : Finset (FinitePlace F)}
    {I : Type w} {S : AdelicSpectrum.{v,w} D K ram I}
    {E : AdelicEndoscopicFamily.{v,w,v',w',u} S} {V : Finset (FinitePlace F)}
    {ν : CanonicalInfinitesimalCharacter F G D.smooth} {c : K.Character V}
    (X : SL2Packet E ν c) (m : I → ℂ), E.SpectralIdentity m → ram ⊆ V →
    (∃ k ∈ X.members, X.pairing k = 1 ∧ S.part m V ν c k = X.d) →
    (∀ a ∈ E.E V, a ≠ X.data 1 → E.weight a = 1/4) ∧
    ∀ i ∈ X.members,
      (E.source (X.data 1)).transferredPart V ν c i = (X.d : ℂ) / Fintype.card X.C ∧
      S.part m V ν c i = (X.d : ℂ) / Fintype.card X.C * ∑ x, (X.pairing i x : ℂ) ∧
      S.part m V ν c i = if X.pairing i = 1 then (X.d : ℂ) else 0

end Langlands.Stabilization.Spectral.Examples

#check Langlands.Stabilization.Spectral.Examples.SL2Packet
#check Langlands.Stabilization.Spectral.Examples.SL2PacketStatement
