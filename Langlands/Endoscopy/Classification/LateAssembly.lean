import Langlands.Endoscopy.Classification.LateGlobalization
import Langlands.Endoscopy.Tempered.WeakAssembly

/-! # Assembling the late globalization from simple lifts and auxiliary tables -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Packet Parameter Parameter.GlobalGL Parameter.LocalKind Index

universe u v w i g r o a e
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

namespace PacketTable
variable (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- Rank and Arthur length come from the given table. -/
def factorRank (j : (B.P x).I) : ℕ+ := ⟨_, B.C.lPos ((B.P x).block j)⟩
def factorLength (j : (B.P x).I) : ℕ+ := ⟨_, B.C.arthurPos ((B.P x).block j)⟩

def IsFactor (j : (B.P x).I) (ρ : LRep nonarchimedean x.G.Weil (B.factorRank x j)) : Prop :=
  B.blockLabel x j = ⟨B.C.dim ((B.P x).block j), blockClass (B.factorLength x j) (lClassOf ρ)⟩

/-- Simple cuspidal lifts for the individual factors of a distinguished key.
The class comparison is made through a supplied component function. -/
structure SimpleLifts where
  E : Type e
  [field : Field E]
  [number : NumberField E]
  [compact : CompactSpace (AdeleQuotient E)]
  c : E ≃+* E
  involutive : Function.Involutive c
  classical : x.G.kind ≠ .unitary → c = RingEquiv.refl E
  unitary : x.G.kind = .unitary → c ≠ RingEquiv.refl E
  place : FinitePlace E
  comp : Components (fixedData c) nonarchimedean x.G.Weil
  first : (B.P x).I
  presents : B.Presents x
  faithful : ∀ j l, B.blockLabel x j = B.blockLabel x l → (B.P x).block j = (B.P x).block l
  rep : ∀ j, LRep nonarchimedean x.G.Weil (B.factorRank x j)
  simple : ∀ j, Tempered.WeakGlobalization.IrreducibleLocal (rep j)
  bounded : ∀ j, TemperedL (rep j)
  factor : ∀ j, B.IsFactor x j (rep j)
  mu : ∀ j, FixedClass c (B.factorRank x j)
  atU : ∀ j, comp _ (mu j) = lClassOf (rep j)

attribute [instance] SimpleLifts.field SimpleLifts.number SimpleLifts.compact

namespace SimpleLifts
variable {B x} (D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x)

def entry (j : (B.P x).I) : Block (FixedClass D.c) :=
  ⟨B.factorRank x j, D.mu j, B.factorLength x j⟩

def blocks : Blocks D.c where
  support := Finset.univ.image D.entry
  nonempty := ⟨_, Finset.mem_image.mpr ⟨D.first, Finset.mem_univ _, rfl⟩⟩

def index (j : (B.P x).I) : D.blocks.Index :=
  ⟨D.entry j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩

end SimpleLifts
end PacketTable

/-- The sign in the standard image convention for `Index.Param`. -/
def Index.standardParity : Index (Quadratic W) → ℂ
  | .oddSO _ => -1
  | .sp _ | .evenO _ _ _ => 1
  | .unitary _ n => (-1) ^ (n - 1)

def Index.standardAction (G : Index (Quadratic W)) :
    ConjugationData (ASource nonarchimedean G.Weil) :=
  match G with
  | .unitary q _ => quadraticAction q
  | .oddSO _ | .sp _ | .evenO _ _ _ => .untwisted _

namespace AuxiliaryPlace
variable {E : Type e} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
    {c : E ≃+* E} {s : Blocks c} {k : ECR.Kind} {N : ℕ}
    (P : AuxiliaryPlace.{u,v,w,i,g,r,o} s k N)

/-- A constituent of a given parent occurring only once in the entire list. -/
def Isolated (i : s.Index) : Prop :=
  ∃ j, P.parent j = i ∧ ∀ l, P.localization.family.iso.r j l → j = l

/-- Discreteness within each parent and tameness relative to the supplied
wild inertia subgroup of the coefficient Weil group. -/
structure TameAt (wild : Subgroup P.key.G.Weil) : Prop where
  distinct : ∀ j l, P.parent j = P.parent l → P.localization.family.iso.r j l → j = l
  small : ∀ j, (P.table.factorRank P.key j : ℕ) ≤ if k = .unitary then 1 else 2
  constituents : ∀ j, ∃ ρ, P.table.IsFactor P.key j ρ ∧
    Tempered.WeakGlobalization.IrreducibleLocal ρ ∧ TemperedL ρ ∧
    (∀ d, ρ.val (deligneIn nonarchimedean P.key.G.Weil d) = 1) ∧
    ∀ w ∈ wild, lWeil ρ.val w = 1

/-- Exclude the opposite parity on the same standard image. -/
def UniqueParity : Prop :=
  ∀ ρ, aClassOf ρ = P.key.ψ.val → ∀ ε, HasParity P.key.G.standardAction ρ.val ε →
    ε = P.key.G.standardParity

end AuxiliaryPlace

namespace PacketTable.SimpleLifts
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x)

/-- Simultaneous auxiliary data. For each other parent, sufficiently often
both it and the first parent have an isolated constituent. -/
structure Places where
  V : Type
  [finite : Fintype V]
  nonempty : Nonempty V
  place : V → FinitePlace D.E
  injective : Function.Injective place
  away : ∀ v, place v ≠ D.place
  aux : V → AuxiliaryPlace.{u,v,w,i,g,r,o} D.blocks x.G.kind x.G.degree
  wild : ∀ v, Subgroup (aux v).key.G.Weil
  tame : ∀ v, (aux v).TameAt (wild v)
  parity : ∃ v, (aux v).UniqueParity
  mok : x.G.kind = .unitary → ∀ v, (aux v).UniqueParity
  isolated : ∀ j, j ≠ D.first → ∃ S : Finset V,
    2 ^ Fintype.card (B.P x).I ≤ S.card + 1 ∧
    ∀ v ∈ S, (aux v).Isolated (D.index D.first) ∧ (aux v).Isolated (D.index j)

attribute [instance] Places.finite

variable {D} (T : D.Places)

/-- The local generation and identity assertions on the actual designated sets. -/
structure Places.LocalGeneration : Prop where
  generates : ∀ v, Subgroup.closure ((T.aux v).character '' (T.aux v).positive) = ⊤
  trivial : ∀ v, ∃ π ∈ (T.aux v).positive, (T.aux v).character π = 1

/-- Conclusions on the same lifts, places and packets. -/
structure Assembly where
  matchAt : B.PlaceMatch x D.blocks D.comp
  parents : ∀ j, matchAt.parent j = D.index j
  degree : Parameter.GlobalGL.degree D.blocks.sum = x.G.degree
  elliptic : Elliptic (fixedData D.c) D.blocks.sum
  dual : SelfDual (fixedData D.c) D.blocks.sum
  nongeneric : ¬ Generic D.blocks.sum
  conditions : ∀ v, (T.aux v).Conditions
  large : ∀ a : Packet.A D.blocks.Index, (∃ i j, a i ≠ a j) →
    Nat.card (Late.components D.blocks x.G.kind) ≤
      (Finset.univ.filter fun v => (T.aux v).Detects a).card + 1

/-- The assembled globalization keeps the same auxiliary data, including the
places used for the one-parent and parity tests. -/
def Assembly.globalization {T : D.Places} (A : Assembly T) : B.Globalization x where
  E := D.E
  c := D.c
  involutive := D.involutive
  classical := D.classical
  unitary := D.unitary
  place := D.place
  blocks := D.blocks
  degree := A.degree
  comp := D.comp
  atPlace := A.matchAt
  V := T.V
  auxPlace := T.place
  auxInjective := T.injective
  away := T.away
  aux := T.aux
  conditions := A.conditions
  large := A.large

end PacketTable.SimpleLifts

/-- The assembly for the entire late range and its mixed degree-four instance. -/
def LateAssemblyStatement : Prop :=
  (∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)) (ψ : G.Param), L.GlobalCase G ψ →
    ∀ (D : (L.table G.extension).SimpleLifts.{u,v,w,i,g,r,o,e} (G.key ψ))
      (T : D.Places), T.LocalGeneration → Nonempty (PacketTable.SimpleLifts.Assembly T)) ∧
  (∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W),
    (L.table none).DistinctGood ((oddSO 2).key (mixedPlane W)) →
    ¬ (oddSO 2).Tempered (mixedPlane W) ∧ ¬ (oddSO 2).CoTempered (mixedPlane W) ∧
    ∀ (D : (L.table none).SimpleLifts.{u,v,w,i,g,r,o,e} ((oddSO 2).key (mixedPlane W)))
      (T : D.Places), T.LocalGeneration → Nonempty (PacketTable.SimpleLifts.Assembly T))

end Langlands.Endoscopy.Classification
