import Langlands.Endoscopy.Weighted.RegularComparison
import Langlands.Endoscopy.Weighted.ShiftTransport
import Langlands.Endoscopy.Weighted.RootBounds
import Langlands.Endoscopy.Weighted.UnitEvaluation

/-! # Regular data from transfer diagrams and unit integrals -/

noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.LocalField Langlands.CharZeroLocalField

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r e l

variable {A B : Tests.{u,v}}

/-- The full Levi matching, before restriction to ambient regular elements.
The source indices distinguish rational Levi orbits. -/
structure LeviMatching (R : Ordinary A) (M : Subgroup R.G) (B : Tests.{u,v}) where
  X : Type u
  X' : Type u
  M' : Type u
  [group : Group M']
  [top : TopologicalSpace M']
  P : TwistedSpace M X
  Q : TwistedSpace M' X'
  Diagram : Type u
  ω : M →* ℂˣ
  U : UnramifiedCoefficient P Q Diagram ω
  incl : X → R.X
  injective : Function.Injective incl
  conj : ∀ (m : M) x, incl (P.conj m x) = R.space.conj m.val (incl x)
  p : A.Index → X
  q : B.Index → X'
  separates : ∀ i k, R.space.IsConjugate M (incl (p i)) (incl (p k)) → i = k
  allRows : Matching A B
  value : ∀ j : allRows.regular, ∀ i, allRows.coeff j i = U.value (q j.val) (p i)
  ambient : Set B.Index
  sub : ambient ⊆ allRows.regular
  T : A.Q →ₗ[ℂ] B.Q
  transfer : allRows.IsTransfer T

attribute [instance] LeviMatching.group LeviMatching.top

namespace LeviMatching
variable {R : Ordinary A} {M : Subgroup R.G} (L : LeviMatching R M B)

def rows : Matching A B := ⟨L.ambient, fun j => L.allRows.coeff ⟨j.val, L.sub j.property⟩⟩

/-- Correspondence of the representatives, connected subgroups and factors.
The component divisor and the determinant scale are kept out of `factor`. -/
def Presents {Z : Type w} [CommGroup Z] {D : EndoscopicLifts Z}
    {locus : Set R.X} {I : Type v} (j : L.rows.regular)
    (S : RegularSummands D R.space M locus I) (index : I → A.Index) : Prop :=
  (∀ i k, L.U.diagram k (L.q j.val) (L.p i) → L.incl (L.p i) ∈ locus) ∧
  ∀ i, S.δ i = L.incl (L.p (index i)) ∧
    S.connected i = (L.U.neutral (L.P.ad (L.p (index i)))).map M.subtype ∧
    ∃ k, L.U.diagram k (L.q j.val) (L.p (index i)) ∧
      S.factor i = (L.U.adjointFactor k (L.P.ad (L.p (index i))) : ℂ) *
        (L.U.source.lift (L.p (index i)) : ℂ) / (L.U.target.lift (L.q j.val) : ℂ)

end LeviMatching

/-- Recover the finitely supported row and its transfer law on the restriction. -/
def DiagramRowStatement : Prop :=
  ∀ (A B : Tests.{u,v}) (R : Ordinary A) (M : Subgroup R.G) (L : LeviMatching R M B),
    L.rows.IsTransfer L.T ∧ ∀ (Z : Type w) [CommGroup Z] (D : EndoscopicLifts Z)
    (locus : Set R.X) (I : Type v) [Fintype I] (j : L.rows.regular)
    (S : RegularSummands D R.space M locus I) (index : I → A.Index), L.Presents j S index →
    Function.Injective index ∧ ↑(L.rows.coeff j).support = Set.range index ∧
    ∀ d : ℝ, (L.U.scale : ℂ) = Real.sqrt d →
      L.rows.coeff j = leviRow R M S.δ S.connected index S.factor d

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Topological hypotheses for a regular presentation. -/
structure OrbitalTopology (R : Ordinary A) where
  [t2 : T2Space R.G]
  [lc : LocallyCompactSpace R.G]
  [sc : SecondCountableTopology R.G]
  topX : TopologicalSpace R.X
  space : @TwistedSpace.IsTopological _ _ _ R.space _ topX

/-- A scalar ordinary value at one node, before stable subtraction. -/
def Auxiliary.RegularAverage (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (D : Auxiliary B) (j : B.Index) (z : ℂ) : Prop :=
  ∃ T : OrbitalTopology D.ordinary, ∃ f : D.C → ℂ, HasCompactSupport f ∧
    (∀ c k, k ∈ D.measure.K → f (c * k) = f c) ∧
    (∀ c, (D.atCenter c (B.eval j), f c) ∈ Submodule.span ℂ
      {p : Module.Dual ℂ D.aux.Q × ℂ | ∃ δ H,
        @IsUnitEvaluation.{u,v,e,t,l} F _ _ _ _ D.aux D.ordinary T.topX p.1 δ H p.2}) ∧
    z = ∫ c, (↑(D.χ c) : ℂ)⁻¹ * f c ∂D.measure.μ

/-- Finite reduction of the compactly supported scalar average. -/
def RegularAverageStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (B : Tests.{u,v}) (D : Auxiliary B) (j : B.Index) (z : ℂ),
    D.RegularAverage.{u,v,t,e,l} F j z → ∃ P : Finset D.C,
      D.DisjointCells P ∧ D.Resolves P (B.eval j) ∧
      z = ∑ x ∈ P, (↑(D.χ x) : ℂ)⁻¹ * D.ordinary.r (D.atCenter x (B.eval j))

/-- The same proper elliptic parameters and inverse indices on forms. -/
def distributionTower {Y : Type w} (H : StableTower.{w,w} Y) (aux : Y → Auxiliary B) :
    Tower.{u,v,w} B where
  Node := Y
  dim := H.dim
  data := aux
  Proper := H.proper
  finite := H.finite
  child := H.child
  decreases := H.decrease
  weight n i := (H.index n i : ℚ)⁻¹

/-- Regular input for one induced datum. The scalar tower and its raw values
are common to the scalar and distribution calculations. -/
structure InducedRegular (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  A : Tests.{u,v}
  B : Tests.{u,v}
  R : Ordinary A
  top : OrbitalTopology R
  M : Subgroup R.G
  split : Subgroup R.G
  levi : M = Subgroup.centralizer (split : Set R.G)
  L : LeviMatching R M B
  rank : ℕ
  dim : ℕ
  bound : ExponentialBound F rank dim
  n : ℕ
  size : n ≤ dim
  θ : Matrix (Fin n) (Fin n) ℤ
  finiteOrder : IsOfFinOrder θ
  moving : (1 - θ).det ≠ 0
  scale : (L.U.scale : ℂ) = Real.sqrt (residueNormalizedAbsoluteValue F ((1 - θ).det : F))
  Z : Type w
  [comm : CommGroup Z]
  D : EndoscopicLifts Z
  [elliptic : Fintype D.inducedElliptic]
  Y : Type w
  tower : StableTower.{w,w} Y
  aux : Y → Auxiliary B
  root : D.inducedElliptic → Y
  locus : L.rows.regular → Set R.X
  Rep : L.rows.regular → Type v
  [finite : ∀ j, Fintype (Rep j)]
  sums : ∀ j, RegularSummands D R.space M (locus j) (Rep j)
  index : ∀ j, Rep j → A.Index
  abelian : ∀ j r, IsMulCommutative (R.space.centralizer ((sums j).δ r))
  contains : ∀ j r, split ≤ R.space.centralizer ((sums j).δ r)
  diagrams : ∀ j, L.Presents j (sums j) (index j)
  integrals : ∀ j r, @IsUnitEvaluation.{u,v,e,t,l} F _ _ _ _ A R top.topX (A.eval (index j r))
    ((sums j).δ r) ((sums j).connected r) ((sums j).integral r)
  raw : L.rows.regular → Y → ℂ
  averages : ∀ j n, (aux n).RegularAverage.{u,v,t,e,l} F j.val (raw j n)
  stable : ∀ j q, (sums j).stable q = tower.stable (raw j) (root q)

attribute [instance] InducedRegular.comm InducedRegular.elliptic InducedRegular.finite

namespace InducedRegular
variable (P : InducedRegular.{u,v,w,t,e,l} F)

/-- Intermediate comparisons for use with `RegularData`. -/
structure Comparison : Prop where
  pos : 0 < orderOf P.θ
  unit : ¬ residueChar F ∣ orderOf P.θ
  transfer : P.L.rows.IsTransfer P.L.T
  row : ∀ j, P.L.rows.coeff j = leviRow P.R P.M (P.sums j).δ (P.sums j).connected
    (P.index j) (P.sums j).factor (residueNormalizedAbsoluteValue F ((1 - P.θ).det : F))
  integral : ∀ j r, P.R.r (P.A.eval (P.index j r)) = (P.sums j).integral r
  reduce : ∀ j : P.L.rows.regular, ∀ n, ∃ V : Finset (P.aux n).C,
    (P.aux n).DisjointCells V ∧ (P.aux n).Resolves V (P.B.eval j.val) ∧
    P.raw j n = ∑ x ∈ V, (↑((P.aux n).χ x) : ℂ)⁻¹ *
      (P.aux n).ordinary.r ((P.aux n).atCenter x (P.B.eval j.val))

/-- Retain the same matching, measures, representative indices and scalar sums. -/
def toRegular (h : P.Comparison) : RegularData.{u,v,w,t} F where
  A := P.A
  B := P.B
  R := P.R
  E := distributionTower P.tower P.aux
  Z := P.Z
  D := P.D
  root := P.root
  h := P.L.rows
  T := P.L.T
  transfer := h.transfer
  M := P.M
  split := P.split
  levi := P.levi.ge
  n := P.n
  m := orderOf P.θ
  pos := h.pos
  unit := h.unit
  θ := P.θ
  order := pow_orderOf_eq_one P.θ
  moving := P.moving
  locus := P.locus
  Rep := P.Rep
  sums := P.sums
  index := P.index
  abelian := P.abelian
  contains := P.contains
  row := h.row
  integral := h.integral
  scalar j := {
    Y := P.Y
    H := P.tower
    node := id
    children := fun _ => Equiv.refl _
    child := fun _ _ => rfl
    weight := fun _ _ => rfl
    raw := P.raw j
    cells := fun n => Classical.choose (h.reduce j n)
    disjoint := fun n => (Classical.choose_spec (h.reduce j n)).1
    resolves := fun n => (Classical.choose_spec (h.reduce j n)).2.1
    ordinary := fun n => (Classical.choose_spec (h.reduce j n)).2.2 }
  stable := P.stable

end InducedRegular

/-- Construct the comparison and identify both forms for the original sums. -/
def InducedComparisonStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (ι : Type r)
    (p : ι → InducedRegular.{u,v,w,t,e,l} F),
    ∃ h : ∀ i, (p i).Comparison,
      (∀ i j, ((p i).toRegular (h i)).endoscopic ((p i).B.eval j.val) = ((p i).sums j).endoscopic ∧
        ((p i).toRegular (h i)).transferred ((p i).B.eval j.val) = ((p i).sums j).transferred) ∧
      (RegularSupportIdentity (fun i => (p i).L.rows.regular)
        (fun i j => ((p i).sums j).endoscopic) (fun i j => ((p i).sums j).transferred) ↔
        RegularData.OnRegular (fun i => (p i).toRegular (h i)))

def InducedRegularStatement : Prop :=
  DiagramRowStatement.{u,v,w} ∧ RegularAverageStatement.{u,v,t,e,l} ∧
    InducedComparisonStatement.{u,v,w,t,r,e,l}

end Langlands.Endoscopy.Weighted.Unramified
