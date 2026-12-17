import Langlands.Endoscopy.Weighted.EquisingularComparison
import Langlands.Endoscopy.Weighted.RegularNormalization
import Langlands.Endoscopy.Weighted.RegularSupport
import Langlands.Endoscopy.Weighted.StableTower

/-! # The two regular sums in orbital coordinates -/

noncomputable section
open Langlands.LocalField Langlands.CharZeroLocalField Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r

/-- Compare the auxiliary ordinary terms before stable subtraction.
Each outgoing index is identified with a scalar tower index. -/
structure StableIdentification {B : Tests.{u,v}} (E : Tower.{u,v,w} B) (j : B.Index) where
  Y : Type w
  H : StableTower.{w,w} Y
  node : E.Node → Y
  children : ∀ n, E.Proper n ≃ H.proper (node n)
  child : ∀ n i, node (E.child n i) = H.child (node n) (children n i)
  weight : ∀ n i, E.weight n i = (H.index (node n) (children n i) : ℚ)⁻¹
  raw : Y → ℂ
  cells : ∀ n, Finset (E.data n).C
  disjoint : ∀ n, (E.data n).DisjointCells (cells n)
  resolves : ∀ n, (E.data n).Resolves (cells n) (B.eval j)
  ordinary : ∀ n, raw (node n) = ∑ x ∈ cells n,
    (↑((E.data n).χ x) : ℂ)⁻¹ * (E.data n).ordinary.r ((E.data n).atCenter x (B.eval j))

/-- Induction on the dimension of the distribution tower. -/
def StableIdentificationStatement : Prop :=
  ∀ (B : Tests.{u,v}) (E : Tower.{u,v,w} B) (j : B.Index) (V : StableIdentification E j),
    ∀ n, E.s n (B.eval j) = V.H.stable V.raw (V.node n)

/-- One induced datum, with a row and a scalar tower at each regular parameter. -/
structure RegularData (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  A : Tests.{u,v}
  B : Tests.{u,v}
  R : Ordinary A
  E : Tower.{u,v,w} B
  Z : Type w
  [comm : CommGroup Z]
  D : EndoscopicLifts Z
  [elliptic : Fintype D.inducedElliptic]
  root : D.inducedElliptic → E.Node
  h : Matching A B
  T : A.Q →ₗ[ℂ] B.Q
  transfer : h.IsTransfer T
  M : Subgroup R.G
  split : Subgroup R.G
  levi : Subgroup.centralizer (split : Set R.G) ≤ M
  n : ℕ
  m : ℕ
  pos : 0 < m
  unit : ¬ residueChar F ∣ m
  θ : Matrix (Fin n) (Fin n) ℤ
  order : θ ^ m = 1
  moving : (1 - θ).det ≠ 0
  locus : h.regular → Set R.X
  Rep : h.regular → Type v
  [finite : ∀ j, Fintype (Rep j)]
  sums : ∀ j, RegularSummands D R.space M (locus j) (Rep j)
  index : ∀ j, Rep j → A.Index
  abelian : ∀ j r, IsMulCommutative (R.space.centralizer ((sums j).δ r))
  contains : ∀ j r, split ≤ R.space.centralizer ((sums j).δ r)
  row : ∀ j, h.coeff j = leviRow R M (sums j).δ (sums j).connected (index j) (sums j).factor
    (residueNormalizedAbsoluteValue F ((1 - θ).det : F))
  integral : ∀ j r, R.r (A.eval (index j r)) = (sums j).integral r
  scalar : ∀ j : h.regular, StableIdentification E j.val
  stable : ∀ j q, (sums j).stable q =
    (scalar j).H.stable (scalar j).raw ((scalar j).node (root q))

attribute [instance] RegularData.comm RegularData.elliptic RegularData.finite

namespace RegularData
variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : RegularData.{u,v,w,t} F)

def endoscopic : Form P.B := P.E.rE P.root P.D.coefficient

def transferred : Form P.B := P.R.transferred P.T

/-- The regular hypothesis on the scalar sums, over all specified data. -/
def OnRegular {ι : Type r} (p : ι → RegularData.{u,v,w,t} F) : Prop :=
  RegularSupportIdentity (fun i => (p i).h.regular)
    (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred)

end RegularData

/-- Identify both sides separately, then specialize the regular hypothesis. -/
def RegularBridgeStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (ι : Type r) (p : ι → RegularData.{u,v,w,t} F),
    (∀ i (j : (p i).h.regular),
      (p i).endoscopic ((p i).B.eval j.val) = ((p i).sums j).endoscopic ∧
      (p i).transferred ((p i).B.eval j.val) = ((p i).sums j).transferred) ∧
    (RegularData.OnRegular p → ∀ i (j : (p i).h.regular),
      (p i).endoscopic ((p i).B.eval j.val) = (p i).transferred ((p i).B.eval j.val))

def RegularSumsStatement : Prop :=
  StableIdentificationStatement.{u,v,w} ∧ RegularBridgeStatement.{u,v,w,t,r}

end Langlands.Endoscopy.Weighted.Unramified
