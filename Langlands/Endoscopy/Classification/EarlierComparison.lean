import Langlands.Endoscopy.Classification.LateStages

/-! # The earlier global comparison on a Hecke fibre

Conditional reduction modeled on Arthur, *The Endoscopic Classification of
Representations*, §7.4, (7.4.7)–(7.4.16), and Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, §8.4, (8.4.1)–(8.4.10).
The identities and finiteness hypotheses on the supplied data give a fibre
satisfying `Fibre.Earlier` and `Fibre.Discrete`. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket
open scoped Classical

universe u v w i g r o a e j z b n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable
variable (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- Weighted local terms with auxiliary labels. Only finitely many terms
contribute at each test. In the intended application one takes these data
from the discrete automorphic decomposition at fixed level away from the
distinguished place. Automorphic occurrence and the level are external to
this structure. -/
structure Summands (x : Key K) (Label : Type j) where
  Index : Type n
  away : Index → Label
  term : Index → (B.group x).DiscreteTerm.{g,r,b}
  weight : Index → ℝ
  nonneg : ∀ s, 0 ≤ weight s
  levelFinite : ∀ f : (B.group x).IdentityTest,
    {s | (weight s : ℂ) * (B.group x).theta (term s).label f.val ≠ 0}.Finite

namespace Summands
variable {B} {x : Key K} {Label : Type j}
    (S : B.Summands.{u,v,w,i,g,r,o,j,b,n} x Label)

/-- The finitely supported coefficients of the labels away from the
distinguished place: the weighted local characters at that place, summed over
the summands with the given label. -/
def coefficient (f : (B.group x).IdentityTest) : Label →₀ ℂ :=
  ∑ s ∈ (S.levelFinite f).toFinset,
    Finsupp.single (S.away s) ((S.weight s : ℂ) * (B.group x).theta (S.term s).label f.val)

/-- Summands with positive weight and a given label away from the distinguished
place. -/
def Selected (l : Label) : Set S.Index :=
  {s | S.weight s ≠ 0 ∧ S.away s = l}

end Summands

namespace Transfers
variable {B}

/-- Field, place, blocks and signs together with weighted local terms and
functions modeling the two expansions on product tests. An application must
identify the localization of the blocks, the terms and auxiliary traces,
and the trace-formula origin of the functions separately. -/
structure EarlierComparison (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) where
  E : Type e
  [field : Field E]
  [number : NumberField E]
  [compact : CompactSpace (AdeleQuotient E)]
  c : E ≃+* E
  involutive : Function.Involutive c
  classical : x.G.kind ≠ .unitary → c = RingEquiv.refl E
  unitary : x.G.kind = .unitary → c ≠ RingEquiv.refl E
  place : FinitePlace E
  blocks : Blocks c
  degree : Parameter.GlobalGL.degree blocks.sum = x.G.degree
  roots : PairFactors blocks
  signs : roots.Signs
  Label : Type j
  Aux : Type z
  trace : Label → Aux → ℂ
  chosen : AddChar (Late.components blocks x.G.kind) ℂ → Label
  auxiliary : Late.components blocks x.G.kind → Label →₀ ℂ
  stable : Late.components blocks x.G.kind → (B.group x).IdentityTest → ℂ
  spectral : B.Summands.{u,v,w,i,g,r,o,j,b,n} x Label
  discrete : (B.group x).IdentityTest → Aux → ℂ
  proper : (B.group x).IdentityTest → Aux → ℂ
  endoscopic : Late.components blocks x.G.kind → (B.group x).IdentityTest → Aux → ℂ

attribute [instance] EarlierComparison.field EarlierComparison.number
  EarlierComparison.compact

namespace EarlierComparison
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (C : D.EarlierComparison.{u,v,w,i,g,r,o,a,e,j,z,b,n} x)

/-- The slice with main coefficients computed from the weighted local terms. -/
def slice : Late.Slice C.blocks x.G.kind (B.group x).IdentityTest C.Label C.Aux where
  roots := C.roots
  signs := C.signs
  trace := C.trace
  chosen := C.chosen
  main := C.spectral.coefficient
  proper := C.proper
  auxiliary := C.auxiliary
  distinguished := C.stable

/-- The fibre carried by the comparison. -/
def fibre : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x where
  E := C.E
  c := C.c
  involutive := C.involutive
  classical := C.classical
  unitary := C.unitary
  place := C.place
  blocks := C.blocks
  degree := C.degree
  Label := C.Label
  Aux := C.Aux
  R := C.slice

/-- The global identities and local facts entering the earlier comparison. -/
structure Inputs : Prop where
  /-- Spectral expansion of the discrete part on product tests, Arthur (4.1.1)
  and p. 418, Mok p. 239. -/
  spectral : ∀ f t, C.discrete f t =
    Finsupp.linearCombination ℂ C.trace (C.spectral.coefficient f) t + C.proper f t
  /-- Endoscopic decomposition combined with the stable multiplicity formula,
  Arthur (7.4.7) and Lemma 7.3.2, Mok (8.4.1)–(8.4.2), after the shift by the
  Arthur element. The scalar retains the orbit factor of Arthur p. 418. -/
  stable : letI := Fintype.ofFinite (Late.components C.blocks x.G.kind)
    ∀ f t, C.discrete f t = Late.Slice.scalar (s := C.blocks) (k := x.G.kind) *
      ∑ y, C.slice.epsilon y * C.endoscopic y f t
  /-- Factorization of each stable linear form on product tests, Arthur
  (7.4.9)–(7.4.11), Mok (8.4.4)–(8.4.6). -/
  factor : ∀ y f t, C.endoscopic y f t =
    C.stable y f * Finsupp.linearCombination ℂ C.trace (C.auxiliary y) t
  /-- Vanishing of the proper Levi contribution, Arthur p. 418, Mok p. 239. -/
  proper : ∀ f t, C.proper f t = 0
  /-- Linear independence of the characters away from the distinguished place. -/
  independent : LinearIndependent ℂ C.trace
  /-- The auxiliary coefficients at the selected labels, Arthur pp. 421–422
  between (7.4.12) and (7.4.13), Mok pp. 239–240. -/
  prescribed : C.slice.Prescribed
  /-- The distinguished factor through the normalized transfer at the Arthur
  element. -/
  matched : C.fibre.Matched
  /-- Finiteness of the summands at each selected auxiliary label, Arthur
  (7.4.16), Mok (8.4.10). -/
  selected : ∀ ξ, (C.spectral.Selected (C.chosen ξ)).Finite

end EarlierComparison
end Transfers
end PacketTable

/-- The earlier comparison yields a fibre satisfying both `Earlier` and
`Discrete`. -/
def EarlierComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} (C : D.EarlierComparison.{u,v,w,i,g,r,o,a,e,j,z,b,n} x),
    C.Inputs → C.fibre.Earlier ∧ C.fibre.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b}

end Langlands.Endoscopy.Classification
