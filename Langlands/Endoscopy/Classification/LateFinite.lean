import Langlands.Endoscopy.Classification.LateAssembly
import Langlands.Endoscopy.Tempered.WeakPlaces

/-! # Finite-place conditions for a sum with nontrivial Arthur factors -/

noncomputable section
open scoped Classical NumberField
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
open NumberField (IsTotallyReal IsTotallyComplex)
open Langlands.Global Langlands.Automorphic GlobalPacket Parameter
  Parameter.GlobalGL Parameter.LocalKind Real.ArthurPlace

universe u v w i g r o e
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    (D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x)

def genericEntry (j : (B.P x).I) : Block (FixedClass D.c) :=
  ⟨B.factorRank x j, D.mu j, 1⟩

/-- Keep each parent once, even if distinct Arthur lengths carry the same class. -/
def genericPart : FormalSum (fixedData D.c).Class :=
  Finset.univ.val.map D.genericEntry

structure Central where
  omega : (B.P x).I → HeckeCharacter D.E
  central : ∀ j, ∃ R : CuspidalOperatorRealization D.E ((B.factorRank x j).val - 1),
    R.isoClass = (D.mu j).val ∧ R.HasCentralCharacter (omega j)
  quadratic : x.G.kind ≠ .unitary → ∀ j, omega j ^ 2 = 1
  alternating : x.G.kind = .oddSO → ∀ j, Odd (B.factorLength x j).val → omega j = 1

variable {D} (C : D.Central)

def Central.determinant : HeckeCharacter D.E :=
  ∏ j, C.omega j ^ (B.factorLength x j).val

/-- The local correspondence and reciprocity map are supplied at the indicated prime. -/
structure Central.AtPrime (p : FinitePlace D.E) {Y : Type u} [Group Y] [TopologicalSpace Y]
    (f : Components (fixedData D.c) nonarchimedean Y) where
  ab : Y →* (p.adicCompletion D.E)ˣ
  onto : Function.Surjective ab
  rep : ∀ j, LRep nonarchimedean Y (B.factorRank x j)
  label : ∀ j, lClassOf (rep j) = f _ (D.mu j)
  det : ∀ j y, (C.omega j).finiteComponent p (ab y) =
    Matrix.GeneralLinearGroup.det (lWeil (rep j).val y)

/-- Triviality on principal units. -/
def Tame {F : Type e} [Field F] [TopologicalSpace F] [ValuativeRel F]
    (χ : HarmonicAnalysis.Quasicharacter F) : Prop :=
  ∀ a : Fˣ, ValuativeRel.valuation F ((a : F) - 1) < 1 → χ a = 1

structure Away (p : FinitePlace D.E) where
  Y : Type u
  [group : Group Y]
  [topology : TopologicalSpace Y]
  f : Components (fixedData D.c) nonarchimedean Y
  localData : C.AtPrime p f

attribute [instance] Away.group Away.topology

variable {C} {p : FinitePlace D.E} (A : Away C p)

structure Away.Ordinary where
  entries : ∀ b : Block (LocalLabel nonarchimedean A.Y),
    Fin b.m → HarmonicAnalysis.Quasicharacter (p.adicCompletion D.E)
  diagonal : ∀ j, ∀ b ∈ localize A.f {D.genericEntry j},
    DiagonalBlock A.localData.ab b (entries b)
  tame : ∀ j, ∀ χ ∈ expand entries (localize A.f {D.genericEntry j}), Tame χ
  single : ∀ j, Sparse (expand entries (localize A.f {D.genericEntry j}))
  exception : Option (B.P x).I
  outside : ∀ j, some j ≠ exception →
    ∀ χ ∈ expand entries (localize A.f {D.genericEntry j}), ¬ Ramified χ

structure Away.Unitary where
  inertia : Subgroup A.Y
  units : A.localData.ab '' (inertia : Set _) =
    {y : (p.adicCompletion D.E)ˣ | ValuativeRel.valuation _ (y : p.adicCompletion D.E) = 1}
  spherical : ∀ j, Real.UnramifiedFiniteImage (C := fixedData D.c) {D.genericEntry j}
    inertia A.f

variable (T : D.Places)

/-- Base field and primes, with non-splitting at the distinguished and auxiliary places. -/
structure Base where
  F : Type e
  [field : Field F]
  [number : NumberField F]
  [algebra : Algebra F D.E]
  real : IsTotallyReal F
  ordinary : x.G.kind ≠ .unitary → Module.finrank F D.E = 1
  u₀ : FinitePlace F
  v : T.V → FinitePlace F
  above : D.place.asIdeal.LiesOver u₀.asIdeal
  unique : ∀ p : FinitePlace D.E, p.asIdeal.LiesOver u₀.asIdeal → p = D.place
  auxAbove : ∀ a, (T.place a).asIdeal.LiesOver (v a).asIdeal
  auxUnique : ∀ a, ∀ p : FinitePlace D.E, p.asIdeal.LiesOver (v a).asIdeal → p = T.place a
  tame : x.G.kind = .unitary → ∀ a,
    Algebra.IsUnramifiedAt (𝓞 F) (T.place a).asIdeal ∨ (2 : 𝓞 F) ∉ (v a).asIdeal

attribute [instance] Base.field Base.number Base.algebra

variable {T} (H : Base T)

/-- Ambient, simple A-block and primary generic embeddings in the standard
image convention of `Index.Param`. -/
structure Base.Embeddings where
  complex : IsTotallyComplex D.E
  ambient : GlobalPacket.Unitary.Datum H.F D.E
  conjugation : ambient.conj.toRingEquiv = D.c
  sign : ambient.parity x.G.degree = x.G.standardParity
  simple : (B.P x).I → GlobalPacket.Unitary.Datum H.F D.E
  primary : (B.P x).I → GlobalPacket.Unitary.Datum H.F D.E
  same : ∀ j, (simple j).conj = ambient.conj ∧ (primary j).conj = ambient.conj
  parity : ∀ j, (simple j).parity (D.entry j).degree = ambient.parity x.G.degree
  genericParity : ∀ j, (primary j).parity (B.factorRank x j).val *
    (-1) ^ ((B.factorLength x j).val - 1) = (simple j).parity (D.entry j).degree

variable (T)

structure FiniteData where
  base : Base T
  mok : x.G.kind = .unitary → base.Embeddings
  center : D.Central
  distinguished : center.AtPrime D.place D.comp
  prescribed : distinguished.rep = D.rep
  auxiliary : ∀ a, center.AtPrime (T.place a) (T.aux a).comp
  wild : ∀ a, (auxiliary a).ab '' (T.wild a : Set _) =
    {y : ((T.place a).adicCompletion D.E)ˣ |
      ValuativeRel.valuation _ ((y : (T.place a).adicCompletion D.E) - 1) < 1}
  away : ∀ p : FinitePlace D.E, p ≠ D.place → p ∉ Set.range T.place → Away center p
  ordinary : x.G.kind ≠ .unitary → ∀ p h k, (away p h k).Ordinary
  unitary : x.G.kind = .unitary → ∀ p h k, (away p h k).Unitary

variable {T} (P : FiniteData T)

structure FiniteData.Tests : Prop where
  parents : D.blocks.sum = Finset.univ.val.map D.entry
  degreeDrop : Parameter.GlobalGL.degree D.genericPart < x.G.degree
  smaller : ∀ j, (B.factorRank x j).val < x.G.degree
  injective : Function.Injective P.base.v
  disjoint : ∀ a, P.base.v a ≠ P.base.u₀
  atU : ∀ y, P.center.determinant.finiteComponent D.place (P.distinguished.ab y) =
    ∏ j, Matrix.GeneralLinearGroup.det (lWeil (D.rep j).val y) ^ (B.factorLength x j).val
  atV : ∀ a y, P.center.determinant.finiteComponent (T.place a) ((P.auxiliary a).ab y) =
    ∏ j, Matrix.GeneralLinearGroup.det (lWeil ((P.auxiliary a).rep j).val y) ^
      (B.factorLength x j).val
  quadratic : x.G.kind ≠ .unitary → P.center.determinant ^ 2 = 1
  symplectic : x.G.kind = .oddSO → P.center.determinant = 1
  arthur : ∀ hn : x.G.kind ≠ .unitary, ∀ p h k,
    let A := P.away p h k
    let R := P.ordinary hn p h k
    (∀ b ∈ localize A.f D.genericPart, DiagonalBlock A.localData.ab b (R.entries b)) ∧
    (∀ χ ∈ expand R.entries (localize A.f D.genericPart), Tame χ) ∧
    Sparse (expand R.entries (localize A.f D.genericPart))
  mok : ∀ hn : x.G.kind = .unitary, ∀ p h k, Real.UnramifiedFiniteImage
    (C := fixedData D.c) D.genericPart (P.unitary hn p h k).inertia (P.away p h k).f

def LateFiniteStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places},
    Assembly T → ∀ P : FiniteData T, P.Tests

end Langlands.Endoscopy.Classification.PacketTable.SimpleLifts
