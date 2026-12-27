import Langlands.Endoscopy.Classification.LateAssembly

/-! # The supplementary parameter and its exceptional place -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Packet Parameter Parameter.GlobalGL Parameter.LocalKind

universe u v w i g r o e

namespace Late.Supplement

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Repeat the indicated occurrences, retaining the original isomorphism relation. -/
def repeatFamily (F : GoodFamily ι) (p : κ → ι) : GoodFamily κ where
  dim j := F.dim (p j)
  pos j := F.pos (p j)
  iso := Setoid.comap p F.iso
  dim_eq h := F.dim_eq h

/-- The isomorphism class consists of these two occurrences. -/
def Pair (F : GoodFamily ι) (a b : ι) : Prop :=
  a ≠ b ∧ ∀ t, F.iso.r a t ↔ t = a ∨ t = b

variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} (i : s.Index)

def sum : FormalSum (fixedData c).Class := i.val ::ₘ s.sum

/-- The extra global occurrence is `none`. -/
def globalFamily : GoodFamily (Option s.Index) :=
  repeatFamily s.family (fun a => a.getD i)

variable (L : GlobalPacket.Localization s κ)

/-- The extra local occurrences are precisely the constituents of the marked block. -/
abbrev Occ := κ ⊕ {j // L.parent j = i}

def localFamily : GoodFamily (Occ i L) :=
  repeatFamily L.family (Sum.elim id Subtype.val)

def replicate : A (Option s.Index) →ₗ[ZMod 2] A (Occ i L) where
  toFun x := Sum.elim (fun j => x (some (L.parent j))) (fun _ => x none)
  map_add' _ _ := by funext j; cases j <;> rfl
  map_smul' _ _ := by funext j; cases j <;> rfl

/-- Localization respects the determinant and descends to the common quotient. -/
def Compatible : Prop :=
  (∀ x, (localFamily i L).det (replicate i L x) = (globalFamily i).det x) ∧
  ∃ f : (globalFamily i).Full →ₗ[ZMod 2] (localFamily i L).Full,
    ∀ x, f ((globalFamily i).centralRelations.mkQ x) =
      (localFamily i L).centralRelations.mkQ (replicate i L x)

/-- A local class of multiplicity two detects the global two-copy coordinate.
Both coordinates factor through the full quotients. -/
def Detects : Prop :=
  ∃ a b : Occ i L, Pair (localFamily i L) a b ∧
    ∃ t : (localFamily i L).Full →ₗ[ZMod 2] ZMod 2,
      (∀ y, t ((localFamily i L).centralRelations.mkQ y) = y a + y b) ∧
      ∀ x, t ((localFamily i L).centralRelations.mkQ (replicate i L x)) =
        x (some i) + x none

end Late.Supplement

namespace PacketTable.SimpleLifts
open Late.Supplement

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} (T : D.Places)

/-- The same places work for a supplementary copy of any one block. -/
structure Supplementary (i : D.blocks.Index) : Prop where
  degree : GlobalGL.degree (sum i) = i.val.degree + x.G.degree
  dual : SelfDual (fixedData D.c) (sum i)
  nongeneric : ¬ Generic (sum i)
  twice : multiplicity (sum i) i.val = 2
  others : ∀ j : D.blocks.Index, j ≠ i → multiplicity (sum i) j.val = 1
  pair : Pair (globalFamily i) (some i) none
  atV : ∀ v, localize (T.aux v).comp (sum i) =
    D.blocks.localBlock (T.aux v).comp i ::ₘ localize (T.aux v).comp D.blocks.sum
  compatible : ∀ v, Compatible i (T.aux v).localization
  isolated : ∀ v, (T.aux v).Isolated i → Detects i (T.aux v).localization
  exceptional : ∃ v, Detects i (T.aux v).localization
  simple : Subsingleton D.blocks.Index → ∀ v a b,
    (T.aux v).localization.family.iso.r a b → a = b

end PacketTable.SimpleLifts

def LateSupplementStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places},
    PacketTable.SimpleLifts.Assembly T → ∀ i : D.blocks.Index,
      PacketTable.SimpleLifts.Supplementary T i

end Langlands.Endoscopy.Classification
