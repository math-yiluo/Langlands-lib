import Langlands.Endoscopy.CoTempered.ComponentStarRows
import Langlands.Endoscopy.CoTempered.DiagramSpecialization
import Langlands.Endoscopy.CoTempered.StarNormalization

/-! # A component test from the two varying columns -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet
open Langlands.Weil.Local Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Parameter.GlobalGL StandardParameter Filter _root_.Topology
open scoped Classical TensorProduct
open MainDiagram
universe u g r i o t v k a l
set_option maxHeartbeats 5000000

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    {Q : ComponentInducing X} {s : N.Summand ((B.packet p.residual).label d)}

/-- Three ways of comparing the scalar. The last uses the difference of
Artin orders after matching infinitesimal parameters. -/
def ComponentScalarEvidence (Y : ComponentSelection R N Q s) : Prop :=
  (¬ B.C.goodType (B.P x).group (p.gl Q.I.j) ∧
    ((X.y = p.residual ∧ X.m = 0) ∨
      (∀ t, character (associatedArtinRep Q.I.F.ψ₀) t = character Q.I.F.φπ₀ t))) ∨
  (BlockTraceCatalog B ∧ X.y = p.residual ∧ X.m = 0 ∧ Q.I.F.b.val = 1 ∧
    SamePairing B x Y.z (N.matchOcc ⟨d,s⟩) Y.c) ∨
  (Q.I.F.ResidualMatch ∧
    let ambient := B.sign x (N.matchOcc ⟨d,s⟩) (p.component p.flipAll)
    let residual := (StarMember.ofKey B Y.z Y.c).value Y.T.gen
    Q.I.F.orderSign = if Even Q.I.F.b.val then ambient else ambient / residual)

/-- A regular family before specialization. The two raw normalizers have
one common factor. The maximal map is identified with the actual binary
operator, and the sorted map acts on section values through the middle. -/
structure ComponentColumn (Y : ComponentSelection R N Q s) where
  line : ℂ → Fiber.{g,r} (B.group x).X
  charts : Charts line
  regularLeft : ∀ f (l : Module.Dual ℂ (line 0).wI.Sec), AnalyticAt ℂ
    (fun z => l (charts.target z ((line z).maximal ((line z).left.vertical (charts.sorted z f))))) 0
  regularRight : ∀ f (l : Module.Dual ℂ (line 0).wI.Sec), AnalyticAt ℂ
    (fun z => l (charts.target z ((line z).right.vertical ((line z).sorted (charts.sorted z f))))) 0
  bottom : ∀ z, (line z).Bottom
  common : ℂ → ℂ
  upper : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (line z).Upper (bottom z)
  raw : ∀ᶠ z in 𝓝[≠] (0 : ℂ), (line z).RawComparison (bottom z)
    (common z * normalizedGamma.{u,u} Q.I.F.F Q.I.F.E Q.I.F.numerator Q.I.F.ψE Q.I.F.μ z)
    (common z * normalizedGamma.{u,u} Q.I.F.F Q.I.F.E Q.I.F.denominator Q.I.F.ψE Q.I.F.μ z)
  e : (line 0).Identification
  natural : e.Natural
  model : ((R.blockModel p Q.I.one Q.I.j).ind
    (R.blockRep p Q.I.j ((B.packet p.residual).toSupport d))).Equiv (line 0).I.act
  paired : ∀ v, model ((R.blockOp p Q.I.one Q.I.j p.flipAll
    ((B.packet p.residual).toSupport d)).selfMap v) = e.paired (model v)
  into : (Y.L.ind ((B.packet Y.z).label Y.c)).IntertwiningMap (line 0).P₂.act
  injective : Function.Injective into
  nonzero : ∃ v, (line 0).left.vertical (into v) ≠ 0
  U : Type r
  [addU : AddCommGroup U]
  [moduleU : Module ℂ U]
  middle : SmoothRep.{0,g,r} ℂ (B.group Y.z).X
  ι : ((B.group Y.z).model ((B.packet Y.z).label Y.c)).representation.IntertwiningMap
    middle.representation
  mid : middle.representation.IntertwiningMap middle.representation
  trivial : Even Q.I.F.b.val ∨ Y.T.gen = none → ∀ v, mid (ι v) = ι v
  central : Odd Q.I.F.b.val → Y.T.gen ≠ none → ∀ v,
    mid (ι v) = (StarMember.ofKey B Y.z Y.c).value Y.T.gen • ι v
  view : (line 0).P₂.Sec →ₗ[ℂ] ((B.group x).X → U ⊗[ℂ] middle)
  faithful : Function.Injective view
  selected : ∀ v g, ∃ w : U ⊗[ℂ] (B.group Y.z).model ((B.packet Y.z).label Y.c),
    view (into v) g = TensorProduct.map LinearMap.id ι.toLinearMap w
  sorted : ∀ f g, view (e.top f) g = TensorProduct.map LinearMap.id mid.toLinearMap (view f g)

attribute [instance] ComponentColumn.addU ComponentColumn.moduleU
end

/-- Obtain the full marked test on the chosen component row from a
regular two-column family and one of the three scalar comparisons. -/
def ComponentColumnTestStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {x : Key K} {p : B.Presentation x} {N : p.Counts}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {F : StarCommonField.{u,g,r,i,o,t,v,k,l} B S}
    {j : Fin p.t} {d : (B.packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    {Q : ComponentInducing X} {s : N.Summand ((B.packet p.residual).label d)}
    (Y : ComponentSelection R N Q s),
    (B.packet x).MultiplicityFree → R.Splitting p N → ComponentScalarEvidence Y →
    ComponentColumn Y → ComponentStarTest Y

end Langlands.Endoscopy.CoTempered
