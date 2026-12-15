import Langlands.Endoscopy.Packet.Pairing
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Splitting a parameter and twisting its two parts (AGIKMS §§1.5–1.6) -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.ECR
open Packet

universe u v w i

/-- Group families for recording components and the character conditions. -/
inductive Kind
  | oddSO | symplectic | evenO | unitary
  deriving DecidableEq

/-- `U` models `Eˣ`. The block type consists of isomorphism classes of irreducibles.
`G` indexes classical groups and `belongs` interprets membership in `Ψ(G)`. -/
structure Catalog where
  U : Type u
  [unitsGroup : Group U]
  conjugate : U ≃* U
  character : (U →* ℂˣ) → Prop
  conjugateSymplectic : (U →* ℂˣ) → Prop
  G : Type v
  kind : G → Kind
  Block : Type w
  lDim : Block → ℕ
  arthurDim : Block → ℕ
  lPos : ∀ b, 0 < lDim b
  arthurPos : ∀ b, 0 < arthurDim b
  dualConj : Block → Block
  twist : (U →* ℂˣ) → Block → Block
  det : Multiset Block → U →* ℂˣ
  goodType : G → Block → Prop
  belongs : G → Multiset Block → Prop

attribute [instance] Catalog.unitsGroup

namespace Catalog
variable (C : Catalog.{u,v,w})

/-- Whole dimension of `φ ⊠ S_d`. -/
def dim (b : C.Block) : ℕ := C.lDim b * C.arthurDim b

/-- Dimension of the direct sum, including multiplicities. -/
def dimension (B : Multiset C.Block) : ℕ := (B.map C.dim).sum

/-- Expand the good family and both halves of the remaining summands. -/
def expand (bad : Multiset C.Block) {I : Type i} [Fintype I] (b : I → C.Block) :
    Multiset C.Block := bad + Finset.univ.val.map b + bad.map C.dualConj

end Catalog

/-- An admissible parameter with a chosen decomposition as on p. 20. -/
structure Parameter (C : Catalog.{u,v,w}) where
  group : C.G
  I : Type i
  [finiteI : Fintype I]
  block : I → C.Block
  bad : Multiset C.Block
  good : ∀ j, C.goodType group (block j)
  other : ∀ b ∈ bad, ¬ C.goodType group b ∧ ¬ C.goodType group (C.dualConj b)
  admissible : C.belongs group (C.expand bad block)

attribute [instance] Parameter.finiteI

namespace Parameter
variable {C : Catalog.{u,v,w}} (P : Parameter.{u,v,w,i} C)

/-- All summands of `ψ`. -/
def blocks : Multiset C.Block := C.expand P.bad P.block

/-- Use equality of block classes as the isomorphism relation. -/
def family : GoodFamily P.I where
  dim j := C.dim (P.block j)
  pos j := Nat.mul_pos (C.lPos (P.block j)) (C.arthurPos (P.block j))
  iso := Setoid.ker P.block
  dim_eq h := congrArg C.dim h

/-- The sign element `sψ`, written as the sum of the generators with even Arthur dimension. -/
def sArthur : A P.I := ∑ j with Even (C.arthurDim (P.block j)), e j

/-- The negative summands of `s`, with separate occurrences even at equal block classes. -/
def minus (s : A P.I) : Multiset C.Block :=
  (Finset.univ.filter fun j => s j ≠ 0).val.map P.block

/-- The complementary summands include both halves outside the good part. -/
def plus (s : A P.I) : Multiset C.Block :=
  P.bad + (Finset.univ.filter fun j => s j = 0).val.map P.block + P.bad.map C.dualConj

/-- Choice for one side, with the two special requirements of Remark 1.6.1(3). -/
structure Factor (B : Multiset C.Block) where
  eta : C.U →* ℂˣ
  isCharacter : C.character eta
  selfDual : ∀ x, eta (C.conjugate x) = (eta x)⁻¹
  symplectic : C.kind P.group = .symplectic → Odd (C.dimension B) → eta = C.det B
  unitary : C.kind P.group = .unitary → C.dimension B % 2 ≠ C.dimension P.blocks % 2 →
    C.conjugateSymplectic eta
  param : Parameter.{u,v,w,i} C
  twisted : param.blocks = B.map (C.twist eta)

/-- The ordered pair of choices over a fixed representative `s ∈ Aψ`. -/
structure Split (s : A P.I) where
  pos : P.Factor (P.plus s)
  neg : P.Factor (P.minus s)

end Parameter
end Langlands.Endoscopy.ECR
