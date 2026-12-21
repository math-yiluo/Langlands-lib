import Langlands.Endoscopy.CoTempered.StarPacketInitial
import Langlands.Endoscopy.CoTempered.TableDetects
import Langlands.Endoscopy.CoTempered.InitialUnitary
import Langlands.Endoscopy.CoTempered.GoodPartValues
import Langlands.Endoscopy.CoTempered.JacquetAmbient

/-! # Packet and operator data for the almost supercuspidal row -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet ECR Aubert.General
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Finsupp
open Langlands.VirtualRepresentation.Weil ExactCoefficients Matrix
open scoped Classical

universe u g r i o w t v k a l h f

section
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (Y : F.TopologicalData)
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {W : Type w}

/-- Actual Jacquet multiplicities, matching Levis and the negative real twists used on the inducing support. -/
structure NegativeModels (x : TableIrr B) (J : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ))
    (dim : W → ℕ) (φ : Multiset (W × ℕ)) where
  C : letI := Y.topology; ClassicalParabolics F.Carrier (B.Y.group x.1).X
  N : letI := Y.topology; TableJacquetData B F.Carrier W
  actual : letI := Y.topology; N.Actual J
  levi : letI := Y.topology; N.LeviMatch x.1 C
  segment : letI := Y.topology
            ∀ b d, 2 ≤ d → (b,d) ∈ φ → N.rank b = dim b ∧
            ∃ ρ : GeneralLinear.SupercuspidalRep.{u,r} (F := F.Carrier) (n := N.rank b),
              IsUnitarizable ρ.obj.representation ∧
              N.seg b d = Y.segmentFactor ρ.obj (-(((d : ℝ)-1)/2))

end

variable {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
  {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
  (T : JacquetTable B W)

/-- The signed exponents are indexed by length, with negative exponent `-(d-1)/2` for `neg`. -/
structure InitialOperators where
  A : Equiv.Perm (TableIrr B)
  neg : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  ind : W → Module.End ℕ (TableIrr B →₀ ℕ)
  res : TableIrr B → T.system.Rep
  seg : TableIrr B → Multiset (W × ℤ × ℕ)
  standard : InitialStandardStep T.system T.spectrum.code A neg ind res seg
  multiplicity : ∀ b d, 2 ≤ d → ∀ p q,
    T.jac b d (single p 1) q = neg b d (single (A p) 1) (A q)

namespace InitialOperators
variable {T} (O : InitialOperators T)

structure AtZero (b : W) : Prop where
  highest : InitialZero T.system T.spectrum.code (T.jac b 1) b
  dual : ∀ p q, T.jac b 1 (single p 1) q = O.neg b 1 (single (O.A p) 1) (O.A q)
  restrict : ∀ t, PairRestriction T.system T.spectrum.code t (O.ind b) (Multiset.replicate 2 (b,1))

structure Isolated (b : W) : Prop where
  dual : ∀ p q, O.ind b (single p 1) q = O.ind b (single (O.A p) 1) (O.A q)
  rankOne : InitialRankOne T.system T.spectrum.code O.A b (T.jac b 1) (O.ind b)

/-- Read the segment list and the residual class from the inducing description of a standard module. -/
def ReadsAt (S : StandardModules.{g,r,l} Λ) (f : Λ → W) (q : TableIrr B) : Prop :=
  ∀ (m : HalfMultisegment Λ) (y : Key K) (i : (B.packet y).Occ), y.G.Tempered y.ψ →
    S.IsStandardModule (H := B.Y.group q.1) (K := B.group y) q.2 m ((B.packet y).label i) →
      O.seg q = m.map (recordSegment f) ∧
      TableOcc.code (O.res q) = ⟨(B.P y).group,(B.packet y).label i⟩

/-- An opposite embedding with the indicated enumeration of standard factors. -/
def PullAt (S : StandardModules.{g,r,l} Λ) (f : Λ → W) (q : TableIrr B) : Prop :=
  ∃ pull, HalfPull O.neg pull ∧ ∀ (m : HalfMultisegment Λ) (H K : LocalGroup.{g})
    (π : H.Irr.{g,r}) (τ : K.Irr.{g,r}) (L : S.Induced H K m),
    H = B.Y.group q.1 → HEq π q.2 → Antitone (fun i => (L.seg i).mid) →
    HasHead (L.ind τ) π → pull q (List.ofFn (recordSegment f ∘ L.seg))

end InitialOperators

def JacquetTable.EvenPreviousAt (σ : TableOcc B) : Prop :=
  ∀ b d, 2 ≤ d → (b,d) ∈ T.spectrum.param σ →
    2 ≤ (T.spectrum.param σ).count (b,d) → Even ((T.spectrum.param σ).count (b,d)) →
    T.spectrum.power b d σ ((T.spectrum.param σ).count (b,d)) = 0 →
    Nonempty (PreviousDerivative (T.jac b d) (T.spectrum.code σ) ((T.spectrum.param σ).count (b,d)))

abbrev tableDualCode (J : B.Duality) (σ : TableOcc B) : TableIrr B :=
  ⟨σ.code.1,J.dual _ σ.code.2⟩

variable {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (O : InitialOperators T) (U : B.Duality)

local notation "Y₀" => fieldData c.X.D.factors.F c.X.D.factors.E

/-- The inducing data at one occurrence of the swapped packet. -/
structure InitialRules where
  negative : NegativeModels Y₀ (tableDualCode U D.occ) O.neg c.X.dim c.X.φ₀
  parabolics : HEq negative.C P
  agrees : O.A D.occ.code = tableDualCode U D.occ
  even : T.EvenPreviousAt D.occ
  zero : ∀ b ∈ initialOnes c.X.φ₀, O.AtZero b
  isolated : ∀ b ∈ initialGaps c.X.φ₀, O.Isolated b

local notation "F₀" => c.X.D.factors
local notation "O₀" => c.mark.ordinary

/-- Each block has the indicated Weil class and the positive Deligne length read by the table. -/
structure TemperedBlockLabels (L : TableLabels B W) {F : StarFactors.{u}}
    {groundMap : V ≃ₜ* Langlands.Weil.Local.localWeilGroup F.F}
    (basis : W ↪ IrreducibleBasis.{u,0} (weilSubgroup F.F F.E))
    (y : Key K) (e : StarCoordinates F y.G groundMap) where
  pos : ∀ i, 0 < (L.label y i).2
  dim : (B.P y).I → ℕ
  base : ∀ i, weilSubgroup F.F F.E →* ComplexGL (dim i)
  simple : ∀ i, (matrixObject (base i)).IsIrreducible
  label : ∀ i, matrixConstituents (base i) = {basis (L.label y i).1}
  trace_eq : ∀ i w d a,
    trace ((B.block y.G y.field_eq ((B.P y).block i)).val ((w,d),a)).val =
      trace ((base i) (e.move w)).val * trace (GlobalGL.arthurHom (L.label y i).2.toPNat' d).val

abbrev InitialTemperedLabels (y : Key K) (e : StarCoordinates (F₀) y.G c.T.base) :=
  TemperedBlockLabels T.L c.blocks.basis y e

/-- The supercuspidal labels in the standard module and at the distinguished GL factor. -/
structure InitialSegmentLabels where
  f : Λ → W
  label : ∀ s ∈ c.mark.hnt.m₀,
    matrixConstituents ((O₀).weil s.ρ) = {c.blocks.basis (f s.ρ)}
  marked : matrixConstituents ((O₀).weil c.mark.ρ) = {c.blocks.basis (f c.mark.ρ)}

local notation "q₀" => initialInducingCode c
local notation "qπ" => initialAmbientCode c

/-- Additional operator and label hypotheses for a GL block of good type. -/
structure InitialGoodRules (M : InitialSegmentLabels c) where
  ambient : JacquetAmbient c T D
  agrees : O.A (ambient.dual c.y.2).code = tableDualCode U (ambient.dual c.y.2)
  cat : ¬Even c.X.D.b → BlockTraceCatalog B
  residual : ¬Even c.X.D.b → InitialTemperedLabels T c c.T.τ c.T.fieldτ
  read : ¬Even c.X.D.b → O.ReadsAt S M.f qπ
  emb : TableIrr B → List (W × ℤ × ℕ) → T.system.Rep → Prop
  opposite : ¬Even c.X.D.b → InitialOpposite O.neg O.res O.seg emb
  pull : Even c.X.D.b → ¬(∃ d, (c.X.block,d) ∈ c.X.φ₀ ∧ c.X.D.b ≤ d) →
    0 < (c.X.D.b - lowerNeighbor c.X.φ₀ c.X.block c.X.D.b)/2 → O.PullAt S M.f qπ
  zero : ¬Even c.X.D.b → (c.X.block,1) ∉ c.X.φ₀ → O.AtZero c.X.block
  isolated : ¬Even c.X.D.b → (∀ d, (c.X.block,d) ∉ c.X.φ₀) → O.Isolated c.X.block

/-- Comparisons of the actual marked standard modules, labels and Jacquet operators. -/
structure InitialRowData where
  ops : InitialOperators T
  rules : InitialRules T c P D ops U
  labels : InitialSegmentLabels c
  ordinary : InitialTemperedLabels T c (O₀).key (O₀).coord
  read : ops.ReadsAt S labels.f q₀
  separate : ∀ (x : TableOcc B) (y : Key K) (i : (B.packet y).Occ), y.G.Tempered y.ψ →
    x.code = ⟨(B.P y).group,(B.packet y).label i⟩ → x.key = y
  same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
    InitialGoodRules T c D ops U labels

/-- Supply the initial input of scalar induction from comparison data on a single table. -/
def StarInitialRowsStatement : Prop :=
  ∀ {W : Type w} [DecidableEq W] {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K}
    {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) (U : B.Duality),
    (∀ x, B.Presents x) → T.Previous → D.dual = U →
    B.Y.group D.occ.code.1 = c.X.D.inducing.group →
    HEq ((B.Y.group D.occ.code.1).model (U.dual _ D.occ.code.2)) c.X.D.π₀ →
    (c.X.Almost P → Nonempty (InitialRowData T c P D U)) →
    c.X.Almost P → ∃ H : InitialTableInputs.{u,g,r,i,o,w,t,v,k,a,l,h,f} c P T D,
      Nonempty (InitialOrdinaryRow c P T D H) ∧
        (B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) → Nonempty (InitialSameTable c P T D H))

end Langlands.Endoscopy.CoTempered
