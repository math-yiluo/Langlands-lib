import Langlands.Endoscopy.CoTempered.ComponentHNT
import Langlands.Endoscopy.CoTempered.StarFieldTests

/-! # One-block tests on component-tempered standard rows

AGIKMS, arXiv:2410.13504v3, §§6.4–6.5, pp. 109–119. This interface takes
both the specialized diagram and the scalar equation as explicit inputs
on the component branch. The binary operator is the one on the given count.
-/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne NonabelianSystem.DeligneHenniart
open Langlands.VirtualRepresentation.Weil StandardParameter
open scoped Classical
universe u g r i o t v k a l

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {x : Key K} {Λ : Type l}
    {S : StandardModules.{g,r,l} Λ} (A : StarCommonField.{u,g,r,i,o,t,v,k,l} B S)

/-- The inducing datum of `StarStandardRow` using the component criterion. -/
structure ComponentStandardRow (p : B.Presentation x) (j : Fin p.t)
    (d : (B.packet p.residual).Occ) where
  ρ : Λ
  marked : matrixConstituents (A.E.weil ρ) =
    matrixConstituents (wdWeil (artinNorm A.P.F A.P.E) (A.M.first (p.gl j)))
  m : HalfMultisegment Λ
  y : Key K
  same : p.residual.G.SameFamily y.G
  temp : y.G.Tempered y.ψ
  c : (B.packet y).Occ
  standard : S.IsComponentStandardModule ((B.packet p.residual).label d) m ((B.packet y).label c)
  degree : y.G.degree + 2 * (m.map S.size).sum = p.residual.G.degree
  central : Odd (B.C.arthurDim (p.gl j)) → Nonempty (StarCentralModel A.M S ρ x (p.gl j) y c)

variable {A} {p : B.Presentation x} {j : Fin p.t} {d : (B.packet p.residual).Occ}

/-- Use the given field, the block at `j` and the paired segment realization
of the ordinary parameter of the inducing occurrence. -/
structure ComponentInducing (X : ComponentStandardRow A p j d) where
  I : StarInducing.{u,g,r,i,o,t,v,k} p
  index : I.j = j
  fixes : A.Fixes I.F I.base
  delta : HEq I.F.δ (A.M.first (p.gl j))
  gl : HEq I.F.gl (A.M.rep (p.gl j))
  weil : HEq I.F.ρ (wdWeil (artinNorm A.P.F A.P.E) (A.M.first (p.gl j)))
  φ : LRep nonarchimedean (weilSubgroup A.P.F A.P.E) X.y.G.degree
  parameter : ∃ ψ, aClassOf ψ = X.y.ψ.val ∧ ∀ w t a,
    Matrix.trace (ψ.val ((w,t),a)).val =
      Matrix.trace (φ.val (A.M.models.weil X.y.G X.y.field_eq w,t)).val
  ordinary : ∃ φ₀ : LRep nonarchimedean (weilSubgroup A.P.F A.P.E) p.residual.G.degree,
    HEq I.F.φπ₀ φ₀ ∧ Realizes φ₀
      (⟨_, φ⟩ ::ₘ paired A.P.lift (X.m.map fun s => ⟨S.size s, A.E.segment s⟩))

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B} (R : J.Operators)
    (N : p.Counts) {X : ComponentStandardRow A p j d}

set_option maxHeartbeats 2000000 in
/-- A packet realization of the chosen highly non-tempered summand.
The two inductions are indexed by the actual row and occurrence. -/
structure ComponentSelection (Q : ComponentInducing X)
    (s : N.Summand ((B.packet p.residual).label d)) where
  z : Key K
  c : (B.packet z).Occ
  T : StarTempered Q.I z
  tail : S.ComponentHNTTempered X.ρ 1 ⟨_, B.C.arthurPos (p.gl j)⟩
    ((B.packet X.y).label X.c) ((B.packet z).label c)
  positive : (X.m.hnt X.ρ 1 ⟨_, B.C.arthurPos (p.gl j)⟩).Positive
  L : S.Induced (B.group x) (B.group z) (X.m.hnt X.ρ 1 ⟨_, B.C.arthurPos (p.gl j)⟩)
  sorted : Antitone (fun i => (L.seg i).mid)
  head : HasHead (L.ind ((B.packet z).label c)) (N.label _ s)
  incl : ((B.group x).model (N.label _ s)).representation.IntertwiningMap
    ((R.blockModel p Q.I.one Q.I.j).ind (R.blockRep p Q.I.j ((B.packet p.residual).toSupport d)))
  retract : ∃ κ : ((R.blockModel p Q.I.one Q.I.j).ind
      (R.blockRep p Q.I.j ((B.packet p.residual).toSupport d))).IntertwiningMap
      ((B.group x).model (N.label _ s)).representation, Function.LeftInverse κ incl

variable {R N} {Q : ComponentInducing X} {s : N.Summand ((B.packet p.residual).label d)}

set_option maxHeartbeats 2000000 in
/-- Lemma 6.4.3, the specialized comparison in Theorem 6.5.1 and (⋆) in
Corollary 6.5.2. The germ value is that of the same quotient in both formulas. -/
def ComponentStarTest (Y : ComponentSelection R N Q s) : Prop :=
  let b := Q.I.F.b.val
  let ambient := B.sign x (N.matchOcc ⟨d,s⟩) (p.component p.flipAll)
  let residual := (StarMember.ofKey B Y.z Y.c).value Y.T.gen
  let pairedOp := (R.blockOp p Q.I.one Q.I.j p.flipAll ((B.packet p.residual).toSupport d)).selfMap
  Langlands.Endoscopy.LocalFactor.ExtendsAtZero Q.I.F.ratio
    (if Even b then ambient else ambient / residual) ∧
  ∃ (P₂ : Inducing.{g,r} (B.group x).X)
    (into : (Y.L.ind ((B.packet Y.z).label Y.c)).IntertwiningMap P₂.act)
    (top : P₂.act.IntertwiningMap P₂.act)
    (vertical : P₂.act.IntertwiningMap ((R.blockModel p Q.I.one Q.I.j).ind
      (R.blockRep p Q.I.j ((B.packet p.residual).toSupport d)))),
    Function.Injective into ∧ Set.range (vertical ∘ into) = Set.range Y.incl ∧
    (∀ v, top (into v) = (if Even b then (1 : ℂ) else residual) • into v) ∧
    ∃ c : ℂ, Langlands.Endoscopy.LocalFactor.ExtendsAtZero Q.I.F.ratio c ∧ c ≠ 0 ∧
      ∀ v, pairedOp (vertical v) = c • vertical (top v)

section
variable (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (F : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S)
    {p : (L.table K).Presentation x} (N : p.Counts)

/-- Standard data and comparisons for every inducing occurrence. Comparisons
are conditional on a highly non-tempered summand of that very occurrence. -/
def ComponentOneDiagram : Prop :=
  ∃ j : Fin p.t, ∀ d : ((L.table K).packet p.residual).Occ,
    ∃ X : ComponentStandardRow F p j d,
      ComponentExistenceInputs N S X.ρ 1 ⟨_, (L.table K).C.arthurPos (p.gl j)⟩ d X.m
        (((L.table K).packet X.y).label X.c) ∧
      ∃ Q : ComponentInducing X,
        ∀ s : N.Summand (((L.table K).packet p.residual).label d),
          S.IsComponentHNT (N.label _ s) X.ρ 1 ⟨_, (L.table K).C.arthurPos (p.gl j)⟩ X.m
            (((L.table K).packet X.y).label X.c) →
          ∃ Y : ComponentSelection (L.ops K) N Q s, ComponentStarTest Y

/-- A single tested summand above each inducing occurrence. -/
def HasComponentStarTests : Prop :=
  ∀ d : ((L.table K).packet p.residual).Occ, ∃ (j : Fin p.t)
    (X : ComponentStandardRow F p j d) (Q : ComponentInducing X)
    (s : N.Summand (((L.table K).packet p.residual).label d))
    (Y : ComponentSelection (L.ops K) N Q s), ComponentStarTest Y
end

section
universe e h z j₁ d₁ m n
variable (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    {S : StandardModules.{g,max g r,l} Λ}
    (F : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table K) S)

/-- Decide coverage before requiring the recursive packet models or an
ordinary diagram. The choice can depend on the realized count. -/
def StarDiagramCoverage {p : (L.table K).Presentation x} (N : p.Counts) (models : Prop) : Prop :=
  (models ∧ StarOneDiagram.{u,g,r,i,o,t,v,k,a,l,e,h,z,j₁,d₁,m,n} L F N) ∨
    ComponentOneDiagram L F N
end

/-- At each realized count keep the tests in the language of its branch. -/
def CoveredStarTestsAt (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    (F : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S) (x : Key K) : Prop :=
  ∀ p : (L.table K).Presentation x, p.t = 1 → ∀ N, (L.ops K).Realizes p N →
    HasStarTests.{u,g,r,i,o,t,v,k,a} (L.ops K) p N ∨ HasComponentStarTests L F N

/-- Select the marked test and read the distinguished action on any splitting. -/
def ComponentStarFieldTestsStatement : Prop :=
  ComponentHNTExistenceStatement.{t,v,k,i,g,r,o,a,l} → OneBlockStatement.{t,v,k,i,g,r,o,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (F : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S)
    {x : Key K} (p : (L.table K).Presentation x), p.t = 1 →
  ∀ (N : p.Counts), (L.ops K).Realizes p N → ComponentOneDiagram L F N →
    HasComponentStarTests L F N ∧
    (((L.table K).packet x).MultiplicityFree → ∀ D : (L.ops K).Splitting p N,
      (L.ops K).Distinguished p N D)

end Langlands.Endoscopy.CoTempered
