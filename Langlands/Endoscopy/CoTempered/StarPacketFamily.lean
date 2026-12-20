import Langlands.Endoscopy.CoTempered.StarGoodBlocks
import Langlands.Endoscopy.CoTempered.StarInduction
import Langlands.Endoscopy.CoTempered.StarMixedAction
import Langlands.Endoscopy.CoTempered.HighlyNonTemperedStar
import Langlands.Endoscopy.CoTempered.GoodPartStar
import Langlands.Endoscopy.CoTempered.StandardParameter

/-! # The packet family for induction on the scalar equation -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil StandardParameter
open scoped Classical

universe u g r i o w t v k a l d
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {x : Key K} {p : B.Presentation x} {D : StarData.{u,g,r,i,o}}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {ρ : Λ}

/-- The ordinary parameter of the inducing representation. The tempered key
belongs to the standard module of `π₀`, before the central segment is added. -/
structure StarOrdinary (T : StarKeyData D B p) (H : HNTRealization D S ρ) where
  key : Key K
  same : p.residual.G.SameFamily key.G
  temp : key.G.Tempered key.ψ
  occ : (B.packet key).Occ
  group : H.K₀ = B.group key
  label : HEq H.τ₀ ((B.packet key).label occ)
  coord : StarCoordinates D.factors key.G T.base
  φ : LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) key.G.degree
  parameter : ∃ ψ, aClassOf ψ = key.ψ.val ∧ ∀ w d z,
    Matrix.trace (ψ.val ((w,d),z)).val = Matrix.trace (φ.val (coord.move w,d)).val
  weil : ∀ b : Λ, weilSubgroup D.factors.F D.factors.E →* ComplexGL (S.deg b)
  simple : ∀ b, (matrixObject (weil b)).IsIrreducible
  continuous : ∀ b, (matrixObject (weil b)).IsContinuous
  marked : matrixConstituents (weil ρ) = matrixConstituents D.factors.ρ
  segment : ∀ s : HalfSegment Λ,
    LRep nonarchimedean (weilSubgroup D.factors.F D.factors.E) ((S.deg s.ρ).val * s.len.val)
  formula : ∀ s ∈ H.m₀, ∀ w z j k r t,
    ((segment s).val (w,z)).val (finProdFinEquiv (j,r)) (finProdFinEquiv (k,t)) =
      ((artinNorm D.factors.F D.factors.E).half w : ℂ) ^ s.mid *
        (weil s.ρ w).val j k * GlobalGL.arthurEntry s.len z r t
  decomposes : Realizes D.factors.φπ₀ (⟨_, φ⟩ ::ₘ paired D.factors.lift
    (H.m₀.map fun s => ⟨_, segment s⟩))

/-- A chosen summand in the splitting, its standard module and its packet
coordinates. This does not prescribe any action of an intertwiner. -/
structure StarMarked (R : J.Operators) (S : StandardModules.{g,r,l} Λ)
    (T : StarKeyData D B p) (N : p.Counts) (y : N.Occ) where
  realizes : R.Realizes p N
  ambient : T.ambientOcc = N.matchOcc y
  inducing : T.inducingOcc = y.1
  ρ : Λ
  hnt : HNTRealization D S ρ
  ordinary : StarOrdinary T hnt
  models : StarInductionModels T R T.residualOcc S (hnt.m₀.hnt ρ D.factors.a D.factors.b)

/-- The comparison of a packet table and the local field data can have a
restricted domain, for example the groups up to a fixed degree. -/
abbrev StarPacketRange (R : J.Operators) (S : StandardModules.{g,r,l} Λ) :=
  ∀ {x : Key K} {p : B.Presentation x} {D : StarData.{u,g,r,i,o}}
    {T : StarKeyData D B p} {N : p.Counts} {y : N.Occ}, StarMarked R S T N y → Prop

/-- Index the induction by the full choices of packet and standard-module data. -/
structure StarPacketCase (R : J.Operators) (S : StandardModules.{g,r,l} Λ) (W : Type w)
    (ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S) where
  key : Key K
  pres : B.Presentation key
  N : pres.Counts
  y : N.Occ
  X : StarCaseData.{u,g,r,i,o,w} W
  T : StarKeyData X.D B pres
  mark : StarMarked R S T N y
  inRange : ok mark
  blocks : StarCaseRealization X T
  lengthParity : ∀ b n m, (b,n) ∈ X.φ₀ → (b,m) ∈ X.φ₀ → n % 2 = m % 2

/-- The smaller mixed case uses the action on its own presentation, with the
operator of the diagram identified on the same marked occurrence. -/
def StarPacketMixed (R : J.Operators) {W : Type w} (X : StarCaseData.{u,g,r,i,o,w} W) : Prop :=
  ∃ (z : Key K) (q : B.Presentation z) (N : q.Counts) (y : N.Occ)
    (Y : StarData.{u,g,r,i,o}) (T : StarKeyData Y B q) (M : StarMaps Y),
    StarAt R q N y T M ∧ R.Acts q N ∧ Y.factors.n < X.D.factors.n ∧
    M.Specialization ∧ MainDiagram.Commutes M.top M.paired M.vertical Y.factors.ratio ∧
    (Y.Equation → X.D.Equation)

/-- Representation-theoretic inputs in §§7.2–7.6, at each actual packet case. -/
structure StarPacketSteps (R : J.Operators) (S : StandardModules.{g,r,l} Λ)
    (W : Type w) [DecidableEq W] (ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S) where
  parabolics : ∀ c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok, c.X.Parabolics
  initial : ∀ c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok,
    c.X.Almost (parabolics c) → c.X.D.Equation
  derivatives : ∀ c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok,
    ¬ c.X.Almost (parabolics c) →
    StarCaseData.Derivatives.{u,g,r,i,o,w,d} c.X (parabolics c)
  caseA : ∀ c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok,
    ¬ c.X.Almost (parabolics c) → ∀ C : StarChain c.X.φ₀ c.X.p₀,
    C.CaseA → c.X.Smaller (StarPacketCase.X (R := R) (S := S) (W := W) (ok := ok))
  caseB : ∀ c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok,
    ¬ c.X.Almost (parabolics c) → ∀ C : StarChain c.X.φ₀ c.X.p₀,
    C.CaseB → c.X.Smaller (StarPacketCase.X (R := R) (S := S) (W := W) (ok := ok))
  caseC : ∀ c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok,
    ¬ c.X.Almost (parabolics c) → ∀ C : StarChain c.X.φ₀ c.X.p₀,
    C.CaseC → StarPacketMixed R c.X

/-- Specialize the induction to good-parity presentations on one packet table. -/
def StarPacketFamilyStatement : Prop :=
  StarInductionStatement.{u,g,r,i,o,w,d,max (u+1) (g+1) (r+1) (i+1) (o+1) w t k l} →
  StarChainStatement.{w,d} → StarScalarStatement.{u,g,r,i,o} →
  StarGoodBlocksStatement.{u,g,r,i,o,w,t,v,k} → GoodPartValuesStatement.{u,g,r,i,o,t,v,k} →
  StarMixedActionStatement.{u,g,r,i,o,t,v,k,a} → OneBlockStatement.{t,v,k,i,g,r,o,a} →
  StarSummandStatement.{u,g,r,i,o,t,v,k,a} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    (R : J.Operators) {Λ : Type l} (S : StandardModules.{g,r,l} Λ)
    (W : Type w) [DecidableEq W] (ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S),
    BlockTraceCatalog B →
    StarPacketSteps.{u,g,r,i,o,w,t,v,k,a,l,d} R S W ok →
    ∀ {x : Key K} {p : B.Presentation x} {D : StarData.{u,g,r,i,o}} (T : StarKeyData D B p)
      {N : p.Counts} {y : N.Occ} (H : StarMarked R S T N y), ok H → ∀ A : StarGoodBlocks T,
      (∀ j k, (A.block j).base = (A.block k).base →
        B.C.arthurDim ((B.P p.residual).block j) % 2 =
        B.C.arthurDim ((B.P p.residual).block k) % 2) →
      (W ≃ IrreducibleBasis.{u,0} (weilSubgroup D.factors.F D.factors.E)) → D.Equation

end Langlands.Endoscopy.CoTempered
