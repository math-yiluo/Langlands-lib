import Langlands.Endoscopy.Classification.EarlierComparison
import Langlands.Endoscopy.Classification.LocallyDiscrete

/-! # The earlier comparison without finiteness at the selected labels

The global identities of Arthur, *The Endoscopic Classification of
Representations*, §7.4, (7.4.7)–(7.4.13), and Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, §8.4, (8.4.1)–(8.4.7), give a
fibre satisfying `Fibre.Earlier` whose main coefficients are locally finite
nonnegative sums of characters of discrete terms (`Fibre.LocallyDiscrete`). -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket
open scoped Classical

universe u v w i g r o a e j z b n

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

namespace PacketTable.Transfers.EarlierComparison
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (C : D.EarlierComparison.{u,v,w,i,g,r,o,a,e,j,z,b,n} x)

/-- The global identities and local facts entering the earlier comparison,
without finiteness of the summands at the selected auxiliary labels. -/
structure Comparison : Prop where
  /-- Spectral expansion of the discrete part on product tests, Arthur (4.1.1)
  and p. 418, Mok p. 239. -/
  spectral : ∀ f t, C.discrete f t =
    Finsupp.linearCombination ℂ C.trace (C.spectral.coefficient f) t + C.proper f t
  /-- Endoscopic decomposition combined with the stable multiplicity formula,
  Arthur (7.4.7) and Lemma 7.3.2, Mok (8.4.1)–(8.4.2), after the shift by the
  Arthur element. -/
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

end PacketTable.Transfers.EarlierComparison

/-- The earlier comparison without finiteness at the selected labels yields a
fibre satisfying `Earlier` whose main coefficients are locally finite discrete
sums. -/
def EarlierLocallyDiscreteStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} (C : D.EarlierComparison.{u,v,w,i,g,r,o,a,e,j,z,b,n} x),
    C.Comparison → C.fibre.Earlier ∧ C.fibre.LocallyDiscrete.{u,v,w,i,g,r,o,a,e,j,z,b,n}

end Langlands.Endoscopy.Classification
