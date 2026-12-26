import Langlands.Endoscopy.Classification.LateStages
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.GlobalPacket.Localization

/-! # Global data for the late local step

A conditional component and character calculation motivated by Arthur,
Proposition 7.2.1 and Mok, Proposition 8.3.1. -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Packet Parameter Parameter.GlobalGL Parameter.LocalKind Index

universe u v w i g r o a e j z t

/-- The component subgroup used by `Late.components`, for an arbitrary good
family. For kinds `.symplectic` and `.evenO`, with orthogonal duals,
take the image of the determinant kernel. Otherwise take the whole quotient. -/
def Late.familyComponents {ι : Type*} [Fintype ι] (F : GoodFamily ι) (k : ECR.Kind) :
    Submodule (ZMod 2) F.Full :=
  match k with
  | .symplectic | .evenO => F.plus.map F.centralRelations.mkQ
  | .oddSO | .unitary => ⊤

theorem Late.components_eq {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} (s : Blocks c) (k : ECR.Kind) :
    Late.components s k = Late.familyComponents s.family k := by
  cases k <;> rfl

section Blocks
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] {c : E ≃+* E}

/-- Dimension and class of the localization of a global block through the
given local correspondence. -/
def _root_.Langlands.Endoscopy.GlobalPacket.Blocks.localLabel (s : Blocks c) {k : LocalKind} {V : Type t} [Group V] [TopologicalSpace V]
    (f : Components (fixedData c) k V) (i : s.Index) : Σ N : ℕ, PlusClass k V N :=
  ⟨i.val.degree, blockClass i.val.n (s.localBlock f i).label⟩

end Blocks

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable
variable (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- Dimension and class of a block of the table, forgetting boundedness. -/
def blockLabel (x : Key K) (j : (B.P x).I) : Σ N : ℕ, PlusClass nonarchimedean x.G.Weil N :=
  ⟨B.C.dim ((B.P x).block j),
    Quotient.mk _ ⟨(B.block x.G x.field_eq ((B.P x).block j)).val,
      (B.block x.G x.field_eq ((B.P x).block j)).property.1⟩⟩

variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] {c : E ≃+* E}

/-- Match the distinguished table presentation block by block through the
supplied component function, preserving Arthur lengths. -/
structure PlaceMatch (x : Key K) (s : Blocks c)
    (f : Components (fixedData c) nonarchimedean x.G.Weil) where
  presents : B.Presents x
  parent : (B.P x).I ≃ s.Index
  bad : (B.P x).bad = 0
  label : ∀ j, B.blockLabel x j = s.localLabel f (parent j)
  arthur : ∀ j, B.C.arthurDim ((B.P x).block j) = (parent j).val.n

namespace PlaceMatch
variable {B} {x : Key K} {s : Blocks c} {f : Components (fixedData c) nonarchimedean x.G.Weil}

/-- The localization of the global blocks onto the key's own occurrences. -/
def localization (M : B.PlaceMatch x s f) : GlobalPacket.Localization s (B.P x).I where
  family := (B.P x).family
  parent j := M.parent j

end PlaceMatch
end PacketTable

section Auxiliary
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] {c : E ≃+* E}

/-- Local data for an auxiliary place. The component function and positive
subset are supplied. The trace identities compare the localized blocks with
the table presentation. -/
structure AuxiliaryPlace (s : Blocks c) (k : ECR.Kind) (N : ℕ) where
  Weil : Type u
  [group : Group Weil]
  [top : TopologicalSpace Weil]
  extension : Option (Quadratic Weil)
  table : PacketTable.{u,v,w,i,g,r,o} extension
  key : Key extension
  kind : key.G.kind = k
  degree : key.G.degree = N
  comp : Components (fixedData c) nonarchimedean key.G.Weil
  presents : table.Presents key
  parent : (table.P key).I → s.Index
  bad : (table.P key).bad = 0
  arthur : ∀ j, table.C.arthurDim ((table.P key).block j) = (parent j).val.n
  splits : ∀ i : s.Index, ∃ ρ : PlusRep nonarchimedean key.G.Weil i.val.degree,
    Quotient.mk _ ρ = blockClass i.val.n (s.localBlock comp i).label ∧
    ∀ t, Matrix.trace (ρ.val t).val = ∑ j with parent j = i,
      Matrix.trace ((table.block key.G key.field_eq ((table.P key).block j)).val t).val
  positive : Set (table.packet key).Occ

attribute [instance] AuxiliaryPlace.group AuxiliaryPlace.top

namespace AuxiliaryPlace
variable {s : Blocks c} {k : ECR.Kind} {N : ℕ} (A : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)

/-- The members of the local packet with their pairings. -/
abbrev packet := A.table.packet A.key

/-- The localization of the global blocks at this place. -/
def localization : GlobalPacket.Localization s (A.table.P A.key).I where
  family := (A.table.P A.key).family
  parent := A.parent

/-- The subgroup on which to read the local characters. -/
abbrev components := Late.familyComponents A.localization.family k

/-- Restrict the outer packet pairing to the component subgroup. -/
def character (π : A.packet.Occ) : AddChar A.components ℂ :=
  (A.packet.pairing π).compAddMonoidHom A.components.subtype.toAddMonoidHom

/-- A coefficient test constant on isomorphic occurrences and of even total
weight that detects the replicated vector. This allows repeated blocks. -/
def Detects (x : Packet.A s.Index) : Prop :=
  ∃ t : Packet.A (A.table.P A.key).I →ₗ[ZMod 2] ZMod 2,
    (∀ a b, A.localization.family.iso.r a b → t (e a) = t (e b)) ∧
    t (z _) = 0 ∧ t (A.localization.replicate x) ≠ 0

/-- Parent dimensions and the local generation property on the subgroup
used in the connected convention. -/
structure Conditions : Prop where
  dimensions : ∀ i, (∑ j with A.parent j = i, A.localization.family.dim j) = i.val.degree
  generates : Subgroup.closure (A.character '' A.positive) = ⊤
  trivial : ∃ π ∈ A.positive, A.character π = 1

end AuxiliaryPlace
end Auxiliary

namespace PacketTable
variable (B : PacketTable.{u,v,w,i,g,r,o} K)

/-- Formal localization data indexed by finite places. Arithmetic compatibility
of the component functions with the places must be supplied separately. -/
structure Globalization (x : Key K) where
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
  comp : Components (fixedData c) nonarchimedean x.G.Weil
  atPlace : B.PlaceMatch x blocks comp
  V : Type
  [finite : Fintype V]
  auxPlace : V → FinitePlace E
  auxInjective : Function.Injective auxPlace
  away : ∀ v, auxPlace v ≠ place
  aux : V → AuxiliaryPlace.{u,v,w,i,g,r,o} blocks x.G.kind x.G.degree
  conditions : ∀ v, (aux v).Conditions
  large : ∀ a : Packet.A blocks.Index, (∃ i j, a i ≠ a j) →
    Nat.card (Late.components blocks x.G.kind) ≤
      (Finset.univ.filter fun v => (aux v).Detects a).card + 1

attribute [instance] Globalization.field Globalization.number Globalization.compact
  Globalization.finite

namespace Globalization
variable {B} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,e} x)

/-- The product of the local pairings at the auxiliary places, restricted to
the global component subgroup. -/
def auxiliaryPairing (π : ∀ v, (Γ.aux v).packet.Occ) (y : Late.components Γ.blocks x.G.kind) : ℂ :=
  ∏ v, (Γ.aux v).packet.pairing (π v) ((Γ.aux v).localization.full y)

/-- Auxiliary coefficients of a slice given by the positive members at the
auxiliary places, embedded into its labels. -/
def Realizes {Test : Type a} {Label : Type j} {Aux : Type z}
    (R : Late.Slice Γ.blocks x.G.kind Test Label Aux)
    (embed : (∀ v, (Γ.aux v).packet.Occ) → Label) : Prop :=
  ∀ (y : Late.components Γ.blocks x.G.kind) (π : ∀ v, (Γ.aux v).packet.Occ),
    (∀ v, π v ∈ (Γ.aux v).positive) → R.auxiliary y (embed π) = Γ.auxiliaryPairing π y

/-- The fibre over the key with the given slice on these global blocks. -/
def fibre {D : B.Transfers.{u,v,w,i,g,r,o,a}} {Label : Type j} {Aux : Type z}
    (R : Late.Slice Γ.blocks x.G.kind (B.group x).IdentityTest Label Aux) :
    D.Fibre.{u,v,w,i,g,r,o,a,e,j,z} x where
  E := Γ.E
  c := Γ.c
  involutive := Γ.involutive
  classical := Γ.classical
  unitary := Γ.unitary
  place := Γ.place
  blocks := Γ.blocks
  degree := Γ.degree
  Label := Label
  Aux := Aux
  R := R

end Globalization
end PacketTable

/-- Replace the selected labels of a slice. -/
def Late.Slice.withChosen {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {Test : Type a} {Label : Type j} {Aux : Type z}
    (R : Late.Slice s k Test Label Aux) (chosen : AddChar (Late.components s k) ℂ → Label) :
    Late.Slice s k Test Label Aux :=
  { R with chosen := chosen }

/-- Identification at a distinguished key with injective block list, character
prescription and selection for any globalization, and the global range for
the mixed degree-four parameter under `DistinctGood`. -/
def LateGlobalizationStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) {E : Type e} [Field E] [NumberField E]
    [CompactSpace (AdeleQuotient E)] {c : E ≃+* E} {s : Blocks c}
    {f : Components (fixedData c) nonarchimedean x.G.Weil} (M : B.PlaceMatch x s f),
    Function.Injective (B.P x).block →
      Function.Bijective M.localization.full ∧
      (Late.components s x.G.kind).map M.localization.full =
        Late.familyComponents (B.P x).family x.G.kind ∧
      s.evenOrbitCount = Nat.card (ZMod 2 ⧸ LinearMap.range (B.P x).family.det)) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,e} x)
    (ε ξ : AddChar (Late.components Γ.blocks x.G.kind) ℂ),
    ∃ π : ∀ v, (Γ.aux v).packet.Occ, (∀ v, π v ∈ (Γ.aux v).positive) ∧
      ∀ y, Γ.auxiliaryPairing π y = (ε⁻¹ * ξ) y) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} (Γ : B.Globalization.{u,v,w,i,g,r,o,e} x)
    {Test : Type a} {Label : Type j} {Aux : Type z}
    (R : Late.Slice Γ.blocks x.G.kind Test Label Aux)
    (embed : (∀ v, (Γ.aux v).packet.Occ) → Label), Γ.Realizes R embed →
    ∃ chosen, (R.withChosen chosen).Prescribed ∧ ∀ ξ, ∃ π : ∀ v, (Γ.aux v).packet.Occ,
      (∀ v, π v ∈ (Γ.aux v).positive) ∧ chosen ξ = embed π) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W),
    (L.table none).DistinctGood ((oddSO 2).key (mixedPlane W)) →
      L.GlobalCase (oddSO 2) (mixedPlane W))

end Langlands.Endoscopy.Classification
