import Langlands.Endoscopy.Classification.PositiveWeights
import Langlands.Endoscopy.Classification.InducingRow
import Langlands.Endoscopy.Classification.InducedUnitarity
import Langlands.Representation.Induction.BlockFactors
import Langlands.Representation.Classification.SupercuspidalTwist
import Langlands.LocalField.Canonical

/-! # Full induction for an enlarged parameter -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Parameter PrincipalCuts
open scoped Classical
universe u v w i g r o b
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {ℓ : ℕ} [Fact ℓ.Prime] {F : PadicField.{g} ℓ}

local instance fieldTopology (F : PadicField.{g} ℓ) : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

/-- An ordered list of bounded GL blocks and their real exponents. -/
structure WeightedList (B : PacketTable.{u,v,w,i,g,r,o} K) (n : ℕ) where
  terms : List (B.C.Block × ℝ)
  degree : (terms.map (fun e => B.C.dim e.1)).sum = n

namespace WeightedList
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {n : ℕ} (L : B.WeightedList n)

def shape : Langlands.GeneralLinear.BlockShape n where
  length := L.terms.length
  size j := B.C.dim (L.terms.get j).1
  positive j := Nat.mul_pos (B.C.lPos _) (B.C.arthurPos _)
  sum_eq := by
    rw [← List.sum_ofFn]
    exact (congrArg List.sum (List.ofFn_getElem_eq_map L.terms
      (fun e => B.C.dim e.1))).trans L.degree

end WeightedList

/-- Use one coefficient field and the same block models as in bounded induction. -/
structure GeneralLinear.FieldCharts {B : PacketTable.{u,v,w,i,g,r,o} K}
    (T : B.GeneralLinear) (F : PadicField.{g} ℓ) where
  chart : ∀ n, (T.group n).X ≃ₜ* Langlands.GeneralLinear n F.Carrier

namespace GeneralLinear.FieldCharts
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {T : B.GeneralLinear}
    (E : T.FieldCharts F)

/-- The actual twist by the normalized determinant power. -/
def factor (b : B.C.Block) (s : ℝ) :
    SmoothRep.{0,g,r} ℂ (Langlands.GeneralLinear (B.C.dim b) F.Carrier) :=
  let A := F.canonicalTopologicalData
  (SmoothRep.pullback (E.chart _).symm ((T.group _).model (T.rep b))).twist
    (A.determinantPowerCharacter _ s) (A.isOpen_ker_determinantPowerCharacter _ s)

def product {n : ℕ} (L : B.WeightedList n) :
    SmoothRep.{0,g,max g r} ℂ (Langlands.GeneralLinear n F.Carrier) :=
  (F.canonicalTopologicalData.normalizedProductInductionFunctor L.shape).obj
    (fun j => E.factor (L.terms.get j).1 (L.terms.get j).2)

end GeneralLinear.FieldCharts

variable {G : Index (Quadratic W)} [IsTopologicalGroup G.Weil] {ν : WeilNorm G.Weil}
    {B : PacketTable.{u,v,w,i,g,r,o} G.extension} {x : G.PlusParam}
    {T : B.GeneralLinear}

namespace PositiveFactor
variable (D : PositiveFactor (G := G) B)

def weighted : B.WeightedList D.dim where
  terms := D.blocks.toList.map (fun b => (b,D.exponent))
  degree := by
    simp only [List.map_map, Function.comp_def,dim,ECR.Catalog.dimension]
    rw [← Multiset.coe_toList D.blocks, Multiset.map_coe,Multiset.sum_coe,
      Multiset.coe_toList]

def inducing (E : T.FieldCharts F) : SmoothRep.{0,g,max g r} ℂ (T.group D.dim).X :=
  SmoothRep.pullback (E.chart _) (E.product D.weighted)

end PositiveFactor

namespace PositivePresentation
variable (p : PositivePresentation B ν x)

/-- The GL induction associated to the full standard parameter uses the zero
exponents too. A negative exponent goes on the conjugate dual block. -/
def weights : Multiset (B.C.Block × ℝ) :=
  (B.P p.residual).blocks.map (fun b => (b,0)) +
    Finset.univ.val.bind (fun j : Fin p.t => (p.gl j).blocks.map
      (fun b => (b,(p.gl j).exponent))) +
    Finset.univ.val.bind (fun j : Fin p.t => (p.gl j).blocks.map
      (fun b => (B.C.dualConj b,-(p.gl j).exponent)))

/-- Check the GL list on the standard representation before applying a
representation-theoretic restriction to its product. -/
def Represents (L : B.WeightedList G.degree) : Prop :=
  (L.terms : Multiset (B.C.Block × ℝ)) = p.weights ∧
  L.terms.Pairwise (fun a b => b.2 ≤ a.2) ∧
  ∀ z, Matrix.trace (p.total.val z).val =
    (L.terms.map fun e => ((ν.norm z.1.1 ^ e.2 : ℝ) : ℂ) *
      Matrix.trace ((B.block G rfl e.1).val z).val).sum

/-- Arthur's intermediate condition is tested on the GL product, in standard
order. The unitary-group extension of Mok uses the entire enlarged domain. -/
def ExtensionRange (E : T.FieldCharts F) : Prop :=
  G.kind = .unitary ∨ ∃ L : B.WeightedList G.degree,
    p.Represents L ∧
    (E.product L).IsIrreducible ∧ IsUnitarizable (E.product L).representation

abbrev Levi (T : B.GeneralLinear) := (∀ j, (T.group (p.gl j).dim).X) ×
  (connected (B.group p.residual)).X

/-- Parabolic coordinates on the connected target of the specified rank. -/
structure PositiveParabolic (T : B.GeneralLinear) where
  target : B.C.G
  index : B.index target = G
  P : ParabolicModel (connected (B.Y.group target)).X (p.Levi T)
  normalized : P.Normalized (connected (B.Y.group target))
  positive : ∀ y, ∃ a : ℝ, 0 < a ∧ (P.half.toMonoidHom y : ℂ) = a

variable {p} {H : Type b} [AddCommGroup H] {q : H →+ (B.P p.residual).family.Full}
    (R : B.InducingRow p.residual q) (E : T.FieldCharts F) (P : p.PositiveParabolic T)

abbrev inducing (j : R.I) :=
  Langlands.Induction.BinaryTensor.external
    (FiniteTensor.external (fun k => ((p.gl k).inducing E).representation))
    (R.member j).rep

/-- Full induction, retaining every occurrence and its chosen connected representative. -/
def full (j : R.I) : SmoothRep.{0,g,max g r} ℂ (connected (B.Y.group P.target)).X :=
  SmoothRep.of (P.P.ind (inducing R E j)) (Langlands.Induction.smoothInduced_smooth _ _)

/-- The occurrence family in the appropriate enlargement. Labels are actual
smooth models and may be reducible. -/
def packet (_ : p.ExtensionRange E) : Packet.PairedPacket.{max g r + 1,b,o}
    (SmoothRep.{0,g,max g r} ℂ (connected (B.Y.group P.target)).X) H where
  Occ := R.I
  label := full R E P
  pairing := R.pairing

theorem packet_label (h : p.ExtensionRange E) (j : R.I) :
    (packet R E P h).label j = full R E P j := rfl

theorem packet_shifted (h : p.ExtensionRange E) (j : (B.packet p.residual).Occ)
    (s : Packet.A (B.P p.residual).I) (y : H)
    (hy : q y = (B.P p.residual).family.centralRelations.mkQ s) :
    (packet R E P h).pairing (R.res j) (y + R.arthur) =
      B.sign p.residual j (s + (B.P p.residual).sArthur) :=
  R.shifted j s y hy

theorem packet_signs (h : p.ExtensionRange E) (hp : B.Paired p.residual) (j : R.I) (y : H) :
    (packet R E P h).pairing j y = 1 ∨ (packet R E P h).pairing j y = -1 :=
  R.signs hp j y

end PositivePresentation
end Langlands.Endoscopy.Classification.PacketTable
