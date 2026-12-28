import Langlands.Endoscopy.Classification.LateDeterminant
import Langlands.Endoscopy.Classification.LateSupplement
import Langlands.Endoscopy.Parameter.HyperbolicPairProof

/-! # Ordinary simple data for the late globalization -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket Parameter Parameter.LocalKind Parameter.GlobalGL

universe u v w i g r o e

namespace Late.Ordinary
variable {E : Type e} [Field E] [NumberField E]

/-- Arthur's indexing triple for twisted endoscopic data. -/
structure Datum (E : Type e) [Field E] [NumberField E] where
  orthogonal : ℕ
  symplectic : ℕ
  eta : HeckeCharacter E

/-- Ellipticity and the simple dual type of a specified sign. -/
def Datum.Realizes (G : Datum E) (N : ℕ) (ε : ℂ) (χ : HeckeCharacter E) : Prop :=
  0 < N ∧ G.eta = χ ∧ G.eta ^ 2 = 1 ∧ Even G.symplectic ∧
  (G.orthogonal = 0 → G.eta = 1) ∧ (G.orthogonal = 2 → G.eta ≠ 1) ∧
  ((ε = 1 ∧ G.orthogonal = N ∧ G.symplectic = 0) ∨
   (ε = -1 ∧ G.orthogonal = 0 ∧ G.symplectic = N))

def datum (N : ℕ) (ε : ℂ) (χ : HeckeCharacter E) : Datum E :=
  if ε = 1 then ⟨N, 0, χ⟩ else ⟨0, N, χ⟩

def Classified (N : ℕ) (ε : ℂ) (χ : HeckeCharacter E) : Prop :=
  ∀ G : Datum E, G.Realizes N ε χ ↔ G = datum N ε χ

/-- Block sum of dual types and product of determinants. -/
def Datum.Sum (H G A : Datum E) : Prop :=
  A.orthogonal = H.orthogonal + G.orthogonal ∧
  A.symplectic = H.symplectic + G.symplectic ∧ A.eta = H.eta * G.eta

variable {W : Type u} [Group W] [TopologicalSpace W]

/-- The original group has the specified local type and discriminant. -/
def Datum.At (A : Datum E) (G : Index (Quadratic W)) (p : FinitePlace E)
    (ab : G.Weil →* (p.adicCompletion E)ˣ) : Prop :=
  ((G.kind = .oddSO ∧ A.orthogonal = 0 ∧ A.symplectic = G.degree) ∨
   ((G.kind = .evenO ∨ G.kind = .symplectic) ∧ A.orthogonal = G.degree ∧ A.symplectic = 0)) ∧
  ∀ y, A.eta.finiteComponent p (ab y) = G.weilDiscriminant y

/-- Local standard representation of the supplementary sum, with the sign
inherited from the two summands. -/
def Datum.AddedAt (A : Datum E) (G : Index (Quadratic W)) (ψ : G.Param)
    (p : FinitePlace E) (ab : G.Weil →* (p.adicCompletion E)ˣ)
    {N : ℕ} (τ : PlusRep nonarchimedean G.Weil N) : Prop :=
  HasParity (.untwisted _) τ.val G.standardParity ∧
  ∃ ρ, aClassOf ρ = ψ.val ∧ G.Fits ρ.val ∧
    let σ := HyperbolicPair.sumGL.comp (τ.val.prod ρ.val)
    HasParity (.untwisted _) σ G.standardParity ∧
    ∀ y, A.eta.finiteComponent p (ab y) = Matrix.GeneralLinearGroup.det (aWeil σ y)

end Late.Ordinary

namespace PacketTable.SimpleLifts
open Late.Ordinary
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places} (P : FiniteData T)

/-- Input on the primary generic pairs before adjoining the Arthur factors. -/
structure PrimaryForms where
  sign : (B.P x).I → ℂ
  tensor : ∀ j, sign j * (-1) ^ ((B.factorLength x j).val - 1) = x.G.standardParity
  atU : ∀ j, HasParity (.untwisted _) (D.rep j).val (sign j)
  atV : ∀ j v, HasParity (.untwisted _) ((P.auxiliary v).rep j).val (sign j)
  alternating : ∀ j, sign j = -1 → P.center.omega j = 1
  plane : ∀ j, sign j = 1 → (B.factorRank x j).val = 2 → P.center.omega j ≠ 1

def FiniteData.ambient := datum x.G.degree x.G.standardParity P.center.determinant

def FiniteData.summand (j : (B.P x).I) :=
  datum (D.entry j).degree x.G.standardParity (P.center.omega j ^ (B.factorLength x j).val)

def FiniteData.enlarged (j : (B.P x).I) :=
  datum ((D.entry j).degree + x.G.degree) x.G.standardParity (P.center.added j)

structure OrdinaryGroups (F : PrimaryForms P) : Prop where
  primary : ∀ j, Classified (B.factorRank x j).val (F.sign j) (P.center.omega j)
  simple : ∀ j, Classified (D.entry j).degree x.G.standardParity
    (P.center.omega j ^ (B.factorLength x j).val)
  original : Classified x.G.degree x.G.standardParity P.center.determinant
  supplementary : ∀ j, Classified ((D.entry j).degree + x.G.degree) x.G.standardParity
    (P.center.added j)
  product : ∀ j, (P.summand j).Sum P.ambient (P.enlarged j)
  atU : P.ambient.At x.G D.place P.distinguished.ab
  atV : ∀ v, P.ambient.At (T.aux v).key.G (T.place v) (P.auxiliary v).ab
  addedU : ∀ j, (P.enlarged j).AddedAt x.G x.ψ D.place P.distinguished.ab
    (blockRep (B.factorLength x j) (D.rep j))
  addedV : ∀ j v, (P.enlarged j).AddedAt (T.aux v).key.G (T.aux v).key.ψ
    (T.place v) (P.auxiliary v).ab (blockRep (B.factorLength x j) ((P.auxiliary v).rep j))
  least : ∃ j, (∀ k, (D.entry j).degree ≤ (D.entry k).degree) ∧
    ∃ v, Late.Supplement.Detects (D.index j) (T.aux v).localization

end PacketTable.SimpleLifts

def LateOrdinaryStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.SimpleLifts.{u,v,w,i,g,r,o,e} x} {T : D.Places},
    PacketTable.SimpleLifts.Assembly T → x.G.kind ≠ .unitary →
    (∀ i, PacketTable.SimpleLifts.Supplementary T i) →
    ∀ P : PacketTable.SimpleLifts.FiniteData T, P.Tests → P.Discriminants →
      ∀ F : PacketTable.SimpleLifts.PrimaryForms P, PacketTable.SimpleLifts.OrdinaryGroups P F

end Langlands.Endoscopy.Classification
