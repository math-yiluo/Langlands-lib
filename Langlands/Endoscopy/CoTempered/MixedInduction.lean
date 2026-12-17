import Langlands.Endoscopy.Packet.InductionStatement
import Langlands.Representation.Classification.CanonicalConstituents
import Langlands.Representation.Smooth.IrreducibleCompositionFactors
import Mathlib.Data.Multiset.UnionInter

/-! # Mixed residual parameters in AGIKMS Lemma 7.6.1 -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.CoTempered
open Packet SmoothRep SmoothRep.IrreducibleGrothendieckProof
open Langlands.Classification

universe w g₀ v₀ g v a b c l p k s t i d

/-- Tempered parameters in irreducible block coordinates. The positive
integer is the dimension of the Deligne factor. -/
abbrev TemperedBlockMultiset (W : Type w) := Multiset (W × ℕ+)

/-- The GL block, the tempered part of the residual parameter and the
self-dual Weil class with Deligne dimension `n + 1 = 2x` and Arthur dimension two. -/
structure MixedBlocks (W : Type w) where
  dual : W → W
  gl : W × ℕ+
  base : TemperedBlockMultiset W
  rho : W
  fixed : dual rho = rho
  n : ℕ

namespace MixedBlocks
variable {W : Type w} (B : MixedBlocks W)

/-- Deligne and Arthur dimensions in that order. -/
def residual : Multiset (W × ℕ+ × ℕ+) :=
  B.base.map (fun z => (z.1, z.2, 1)) + {(B.rho, ⟨B.n + 1, by omega⟩, 2)}

/-- Adding the discrete GL parameter and its conjugate dual. -/
def extend (φ : TemperedBlockMultiset W) : TemperedBlockMultiset W :=
  {B.gl} + φ + {(B.dual B.gl.1, B.gl.2)}

/-- Tempered diagonal restriction, omitting the zero-dimensional term. -/
def diagonal : TemperedBlockMultiset W :=
  B.base + {(B.rho, ⟨B.n + 2, by omega⟩)} +
    if h : 0 < B.n then {(B.rho, ⟨B.n, h⟩)} else 0

/-- Component element in the signed correction packet. -/
def correctionElement {C : Type c} [AddCommGroup C] (e : W → ℕ+ → C) : C :=
  (if h : 0 < B.n then e B.rho ⟨B.n, h⟩ else 0) + e B.rho ⟨B.n + 2, by omega⟩

end MixedBlocks

section Modules
variable (G : Type g) [Group G] [TopologicalSpace G]

/-- A finite-length standard module with a specified simple head, including
uniqueness of the kernel for every irreducible quotient. -/
structure StandardModule where
  rep : SmoothRep.{0,g,v} ℂ G
  finiteLength : rep.HasFiniteLength
  top : SmoothRep.{0,g,v} ℂ G
  simpleHead : IsIrreducibleHead rep.representation top.representation

variable {G}

/-- The Langlands quotient class. -/
def StandardModule.label (U : StandardModule.{g,v} G) : IrreducibleIsoClass.{0,g,v} ℂ G :=
  irreducibleIsoClass U.top U.simpleHead.1

/-- The full Jordan–Hölder sum. -/
def StandardModule.factors (U : StandardModule.{g,v} G) : IrreducibleLattice.{0,g,v} ℂ G :=
  compositionFactors ⟨U.rep, U.finiteLength⟩

/-- Surjective map of finite sums in matrix coordinates. The target
is a direct sum of irreducibles, with a separate coordinate for each copy. -/
def SemisimpleQuotient {I : Type i} [Fintype I] {J : Type k} [Fintype J]
    (U : I → StandardModule.{g,v} G) (q : J → IrreducibleIsoClass.{0,g,v} ℂ G) : Prop :=
  ∃ V : J → IrreducibleObject.{0,g,v} ℂ G,
    (∀ j, irreducibleIsoClass (V j).val (V j).property = q j) ∧
    ∃ f : ∀ j i, (U i).rep.representation.IntertwiningMap (V j).val.representation,
      ∀ y : ∀ j, (V j).val, ∃ x : ∀ i, (U i).rep, ∀ j, ∑ i, f j i (x i) = y j

end Modules

/-- The multiset of labels in one induction. -/
def summands {I : Type i} [Fintype I] {Y : Type t} (q : I → Y) : Multiset Y :=
  Finset.univ.val.map q

/-- Tempered packet multiplicity one and the inclusions for one member
and for the sum of two distinct members of the same inducing packet. -/
structure TemperedBounds {W : Type w} {X Y : Type*} (B : MixedBlocks W)
    (atParam : X → TemperedBlockMultiset W → Prop) {R : X → Type i} [∀ x, Fintype (R x)]
    (q : ∀ x, R x → Y) where
  packet : TemperedBlockMultiset W → Multiset Y
  nodup : ∀ x φ, atParam x φ → (packet (B.extend φ)).Nodup
  one : ∀ x φ, atParam x φ → summands (q x) ≤ packet (B.extend φ)
  two : ∀ x y φ, atParam x φ → atParam y φ → x ≠ y →
    summands (q x) + summands (q y) ≤ packet (B.extend φ)

variable {W : Type w} {G₀ : Type g₀} [Group G₀] [TopologicalSpace G₀]
  {G : Type g} [Group G] [TopologicalSpace G]
  {A : Type a} [AddCommGroup A] {A' : Type b} [AddCommGroup A']
  {L : PairedPacket.{_,a,l} (IrreducibleIsoClass.{0,g₀,v₀} ℂ G₀) A}
  {P : PairedPacket.{_,b,p} (IrreducibleIsoClass.{0,g,v} ℂ G) A'}

/-- Local inputs for the fixed residual packet `L` of `B.residual` and
induction with the fixed GL factor. `none` denotes a non-tempered class. -/
structure MixedInputs (B : MixedBlocks W) (D : InductionData.{_,_,a,b,l,p,k} L P) where
  param₀ : IrreducibleIsoClass.{0,g₀,v₀} ℂ G₀ → Option (TemperedBlockMultiset W)
  param : IrreducibleIsoClass.{0,g,v} ℂ G → Option (TemperedBlockMultiset W)
  /-- Distinct inducing classes in the packet of `B.base`. -/
  SigmaClass : Type s
  [finiteSigma : Fintype SigmaClass]
  /-- The modules `Δ ⋊ σ` at residual rank. -/
  standard : SigmaClass → StandardModule.{g₀,v₀} G₀
  other : ∀ σ z, (standard σ).factors z ≠ 0 → z ≠ (standard σ).label → param₀ z ≠ none
  /-- The packet of the diagonal parameter. -/
  C : Type c
  [groupC : AddCommGroup C]
  correction : PairedPacket.{_,c,d} (IrreducibleIsoClass.{0,g₀,v₀} ℂ G₀) C
  generator : W → ℕ+ → C
  sign : correction.Occ → ℤ
  pairing : ∀ j, (sign j : ℂ) = correction.pairing j (B.correctionElement generator)
  diagonal : ∀ j, param₀ (correction.label j) = some B.diagonal
  transfer : (∑ σ, (standard σ).factors) =
    (∑ j, Finsupp.single (L.label j) (1 : ℤ)) +
    ∑ j, Finsupp.single (correction.label j) (sign j)
  /-- Induction of a tempered residual class. -/
  tempered : TemperedBounds B (fun z φ => z ∈ L.Support ∧ param₀ z = some φ) D.label
  extendsParam : ∀ z ∈ L.Support, ∀ φ, param₀ z = some φ →
    ∀ r, param (D.label z r) = some (B.extend φ)
  /-- Tempered constituents of the smaller inductions `π_GL ⋊ σ`. -/
  TempClass : Type t
  Index : SigmaClass → Type i
  [finiteIndex : ∀ σ, Fintype (Index σ)]
  inner : ∀ σ, Index σ → TempClass
  smaller : TemperedBounds B (fun _ φ => φ = B.base) inner
  /-- The modules `Δ ⋊ πᵢ` at ambient rank. -/
  outer : ∀ σ, Index σ → StandardModule.{g,v} G
  positive : ∀ σ r, param (outer σ r).label = none
  uniqueness : ∀ σ τ r u, (outer σ r).label = (outer τ u).label → inner σ r = inner τ u
  /-- Induced quotient after commuting the GL factors and splitting the
  tempered induction, for a non-tempered residual quotient in the packet. -/
  quotient : ∀ σ, (standard σ).label ∈ L.Support → param₀ (standard σ).label = none →
    SemisimpleQuotient (outer σ) (D.label (standard σ).label)

attribute [instance] MixedInputs.finiteSigma MixedInputs.finiteIndex MixedInputs.groupC

/-- Residual classification, type of every induced summand, and the two
induction conditions of AGIKMS Lemma 1.10.2 for the mixed parameter. -/
def MixedInductionStatement : Prop :=
  ∀ {W : Type w} {G₀ : Type g₀} [Group G₀] [TopologicalSpace G₀]
    {G : Type g} [Group G] [TopologicalSpace G]
    {A : Type a} [AddCommGroup A] {A' : Type b} [AddCommGroup A']
    {L : PairedPacket.{_,a,l} (IrreducibleIsoClass.{0,g₀,v₀} ℂ G₀) A}
    {P : PairedPacket.{_,b,p} (IrreducibleIsoClass.{0,g,v} ℂ G) A'}
    (B : MixedBlocks W) (D : InductionData.{_,_,a,b,l,p,k} L P)
    (H : MixedInputs.{w,g₀,v₀,g,v,a,b,c,l,p,k,s,t,i,d} B D),
    (∀ z ∈ L.Support, H.param₀ z ≠ none ∨ ∃ σ, z = (H.standard σ).label) ∧
    (∀ z ∈ L.Support, ∀ r, H.param (D.label z r) = none ↔ H.param₀ z = none) ∧
    D.MultiplicityFree ∧ D.Disjoint

end Langlands.Endoscopy.CoTempered
