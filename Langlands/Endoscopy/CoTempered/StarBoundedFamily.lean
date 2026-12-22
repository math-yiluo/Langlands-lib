import Langlands.Endoscopy.CoTempered.StarBounded
import Langlands.Endoscopy.CoTempered.StarFieldSwap
import Langlands.Endoscopy.Classification.SwapLabels

/-! # Restricting the field models and assigned Aubert family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification PacketTable.AubertFamily
open scoped Classical
universe u g r i o t v k s l

namespace StarBounded
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {P : StarPlace.{u,t} V} (N : ℕ)

/-- The common field representatives do not depend on packet multiplicities. -/
def models (M : StarFieldModels P B) : StarFieldModels P (table B N) where
  rep := M.rep
  models := ⟨M.models.weil,M.models.compare⟩
  agrees := M.agrees
  first := M.first
  tensor := M.tensor
  simple := M.simple
  sign := M.sign
  good := M.good

def field {Λ : Type l} {S : StandardModules.{g,r,l} Λ} (A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S) :
    StarCommonField.{u,g,r,i,o,t,v,k,l} (table B N) S where
  P := A.P
  M := models N A.M
  C := ⟨A.C.rep,A.C.dual⟩
  rep := A.rep
  ext := A.ext
  base := A.base
  ψF := A.ψF
  μ := A.μ
  selfDual := A.selfDual
  E := A.E

def coordinates (A : PacketCoordinates B) : PacketCoordinates (table B N) where
  base := A.base
  E := A.E
  fieldE := A.fieldE
  topE := A.topE
  ringE := A.ringE
  conj := A.conj
  simple := A.simple
  faithful := A.faithful

def duality (J : B.Duality) : (table B N).Duality := ⟨J.dual,J.injective,J.sign,J.virtual⟩

def swap {x : Key K} (d : B.Swap x) : (table B N).Swap x :=
  ⟨d.φ,d.tempered,d.swapped,d.quotient⟩

variable {N} (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} B N)

/-- Keep the same swaps and weight strings at all keys in range. -/
def family : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} (table B N) N where
  R := U.R
  J := duality N U.J
  source x h c :=
    let X := U.source x h c
    ⟨swap N X.swap,X.weights,X.good,X.bad⟩

variable {U}

def bases (A : U.Bases) : (family U).Bases := fun x h c =>
  ⟨(A x h c).base,(A x h c).fixed,(A x h c).middle⟩

def labels {A : U.Bases} {M : StarFieldModels P B} (H : WeilLabels A M) :
    WeilLabels (bases A) (models N M) where
  names := H.names
  trivial := H.trivial
  label := H.label
  paired := H.paired

end StarBounded

/-- The assigned packet, sign and virtual character comparisons are all
invariant when the two sides of each swap are restricted together. -/
def StarBoundedFamilyStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {N : ℕ}
    (U : PacketTable.AubertFamily.{t,v,k,i,g,r,o,s} B N),
    ((StarBounded.family U).Assigned ↔ U.Assigned) ∧
    ((StarBounded.family U).Star ↔ U.Star) ∧
    ((StarBounded.family U).Virtual ↔ U.Virtual)

end Langlands.Endoscopy.CoTempered
