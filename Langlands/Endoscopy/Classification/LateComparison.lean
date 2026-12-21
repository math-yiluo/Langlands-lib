import Langlands.Endoscopy.Classification.IdentityUnitary
import Langlands.Endoscopy.Classification.LateExtraction

/-! # The distinguished place in the late comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket
open scoped Classical

universe u v w i g r o a e j z b

namespace LocalGroup
variable (H : LocalGroup.{g})

/-- A local constituent embedded in a representation with a positive form,
as occurs by restricting a unitary discrete automorphic representation. -/
structure DiscreteTerm where
  label : H.Irr.{g,r}
  space : Type b
  [add : AddCommGroup space]
  [mod : Module ℂ space]
  action : Representation ℂ H.X space
  form : InvariantPositiveForm action
  inclusion : ((H.model label).representation).IntertwiningMap action
  inj : Function.Injective inclusion

end LocalGroup

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K}

namespace PacketTable.Transfers

/-- A global sum at a fixed standard degree and one distinguished place.
The test group and the component convention come from the given key. -/
structure Fibre (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) where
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
  Label : Type j
  Aux : Type z
  R : Late.Slice blocks x.G.kind (B.group x).IdentityTest Label Aux

attribute [instance] Fibre.field Fibre.number Fibre.compact

namespace Fibre
variable {D : B.Transfers.{u,v,w,i,g,r,o,a}} {x : Key K}
    (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x)

abbrev dual := AddChar (Late.components F.blocks x.G.kind) ℂ

/-- Match a finite decomposition on irreducible characters at the shifted
origin using the very transfer and side packets of the table. -/
def Matched : Prop :=
  let T := D.E x (B.P x).sArthur
  ∀ f : (B.group x).IdentityTest, ∃ (n : ℕ) (c : Fin n → ℂ)
      (p : Fin n → (B.group x).IdentityTest) (q : Fin n → T.Tests),
    (∀ l, T.Matches (p l).val (q l)) ∧
    (∀ π : (B.group x).Irr.{g,r}, (B.group x).theta π f.val =
      ∑ l, c l * (B.group x).theta π (p l).val) ∧
    F.R.distinguished 0 f = ∑ l, c l * T.value (q l)

/-- Requirements on the comparison before auxiliary coefficient extraction. -/
structure Earlier : Prop where
  independent : LinearIndependent ℂ F.R.trace
  selected : F.R.Prescribed
  compared : F.R.Compared
  proper : ∀ f, F.R.proper f = 0
  matched : F.Matched

/-- The positive discrete terms for each selected auxiliary trace separately.
The weights include orbit and Haar normalizations. -/
def Discrete : Prop :=
  ∀ ξ : F.dual, ∃ (n : ℕ) (π : Fin n → (B.group x).DiscreteTerm.{g,r,b})
      (w : Fin n → ℝ), (∀ l, 0 ≤ w l) ∧
    ∀ f, F.R.main f (F.R.chosen ξ) =
      ∑ l, (w l : ℂ) * (B.group x).theta (π l).label f.val

/-- The late identity for this fibre includes every selected Fourier
coefficient and the comparison with the normalized unsigned local trace. -/
def Extracted : Prop :=
  F.R.Coefficients ∧ ∀ f, (∑ ξ : F.dual, F.R.main f (F.R.chosen ξ)) =
    (Late.orbitCount F.blocks x.G.kind : ℂ) * B.arthurTrace x f

end Fibre
end PacketTable.Transfers

/-- The two implications use separate parts of the trace calculation. -/
def LateComparisonStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} (F : D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x),
    (D.ECR2 x → F.Earlier → F.Extracted) ∧
    (0 < x.G.degree → F.Extracted →
      F.Discrete.{u,v,w,i,g,r,o,a,e,j,z,b} → B.UnitaryMembers x)

end Langlands.Endoscopy.Classification
