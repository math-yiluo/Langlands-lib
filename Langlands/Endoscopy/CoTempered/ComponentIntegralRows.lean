import Langlands.Endoscopy.CoTempered.ComponentMark
import Langlands.Endoscopy.CoTempered.ComponentColumnActions
import Langlands.Endoscopy.CoTempered.ComponentIntegralPaths
import Langlands.Endoscopy.CoTempered.DiagramRegularity

/-! # Integral models on the component-tempered branch -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet MainDiagram
open Langlands.LocalFactor CommonClosure CommonClosureSpectral NonabelianSystem.DeligneHenniart
open GenericIntertwining MeasureTheory PairedExtension
open scoped Classical TensorProduct
universe u g r i o t v k a l w m n h j₀
set_option maxHeartbeats 5000000

section
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    {x : Key K} {p : (L.table K).Presentation x} {N : p.Counts}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    {F : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S}
    {j : Fin p.t} {d : ((L.table K).packet p.residual).Occ} {X : ComponentStandardRow F p j d}
    {Q : ComponentInducing X} {s : N.Summand (((L.table K).packet p.residual).label d)}
    [NonarchimedeanGroup ((L.table K).group x).X] [SecondCountableTopology ((L.table K).group x).X]

/-- Arrow families, product charts at zero and the selected standard module.
The reflection identity concerns the auxiliary GL block. The operative
maximal map is matched to the product model before descending the charts. -/
structure ComponentIntegralModel (Y : ComponentSelection (L.ops K) N Q s) where
  line : ℂ → Fiber.{g,r} ((L.table K).group x).X
  charts : Charts line
  intermediate : charts.Intermediate
  admissible : (line 0).AdmissibleSteps
  arrows : intermediate.RegularArrows
  bottom : ∀ z, (line z).Bottom
  upper : Nonempty (UpperLine.{g,r,w} Q.I.F.b line bottom)
  integral :
    let A := Q.I.F
    ∃ (P M U : Subgroup ((L.table K).group x).X) (O : OuterParabolic P M U) (W : Reflection O),
      ((L.ops K).lift p p.flipAll.toWeyl).rep = W.w ∧
      ∃ (μ : SelfDualMeasure A.F (baseExtension A.F) A.ψF) (b : ℕ)
        (T : LRep nonarchimedean (weilSubgroup A.F (baseExtension A.F)) b)
        (I : InversionFields A.ψF),
        Nonempty (IntegralLine.{g,r,m,n} W charts bottom
          (A.maximalMultiplier μ T I) (A.refinedMultiplier μ T I))
  e : (line 0).Identification
  model : (((L.ops K).blockModel p Q.I.one Q.I.j).ind
    ((L.ops K).blockRep p Q.I.j (((L.table K).packet p.residual).toSupport d))).Equiv (line 0).I.act
  reorder : ∃ (P Q' : Parabolic ((L.table K).group x).X) (w₂ : Lift P Q')
      (U : Type h) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : MeasurableSpace w₂.domain)
      (Z : Reordering w₂ U) (ν : Measure w₂.domain) (b : ℂ → ℂ),
      IsClosed (P.M : Set ((L.table K).group x).X) ∧ Z.Converges ν b ∧ Z.Regular ∧
        Nonempty (e.ReorderModels Z)
  product :
    let B := L.table K
    let c := (B.packet p.residual).toSupport d
    ∃ (H : Index (Quadratic V)) (hy : H.extension = K) (ψ₁ : H.Param),
      BlockImage B (p.gl Q.I.j) H hy ψ₁ ∧
      let D := L.transfer H.extension
      let y := H.key ψ₁
      ∃ (M : Model B p.residual (B.group x) (D.gl y).glGroup (D.gl y).rep) (A : Standard D y)
        (T : Type j₀) (_ : AddCommGroup T) (_ : Module ℂ T)
        (q₀ : T →ₗ[ℂ] (B.group p.residual).model c.val) (C : PairedModels e M c A q₀),
        ReflectionIdentity D y M ∧ ∀ f, C.source (model (((L.ops K).blockOp p Q.I.one Q.I.j
          p.flipAll c).selfMap f)) = M.paired c (C.source (model f))
  into : (Y.L.ind (((L.table K).packet Y.z).label Y.c)).IntertwiningMap (line 0).P₂.act
  injective : Function.Injective into
  nonzero : ∃ v, (line 0).left.vertical (into v) ≠ 0
  U : Type r
  [addU : AddCommGroup U]
  [moduleU : Module ℂ U]
  middle : SmoothRep.{0,g,r} ℂ ((L.table K).group Y.z).X
  ι : (((L.table K).group Y.z).model (((L.table K).packet Y.z).label Y.c)).representation.IntertwiningMap
    middle.representation
  mid : middle.representation.IntertwiningMap middle.representation
  trivial : Even Q.I.F.b.val ∨ Y.T.gen = none → ∀ v, mid (ι v) = ι v
  central : Odd Q.I.F.b.val → Y.T.gen ≠ none → ∀ v,
    mid (ι v) = (StarMember.ofKey (L.table K) Y.z Y.c).value Y.T.gen • ι v
  view : (line 0).P₂.Sec →ₗ[ℂ] (((L.table K).group x).X → U ⊗[ℂ] middle)
  faithful : Function.Injective view
  selected : ∀ v g, ∃ w : U ⊗[ℂ] ((L.table K).group Y.z).model (((L.table K).packet Y.z).label Y.c),
    view (into v) g = TensorProduct.map LinearMap.id ι.toLinearMap w
  sorted : ∀ f g, view (e.top f) g = TensorProduct.map LinearMap.id mid.toLinearMap (view f g)

attribute [instance] ComponentIntegralModel.addU ComponentIntegralModel.moduleU
end

/-- The required models concern only the summands with the specified
standard module and the inclusion fixed by the given splitting. -/
def ComponentIntegralRows {V : Type t} [Group V] [TopologicalSpace V]
    (L : LocalSystem.{t,v,k,i,g,r,o,a} V) {K : Option (Quadratic V)}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (F : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S)
    {x : Key K} {p : (L.table K).Presentation x} (N : p.Counts) (D : (L.ops K).Splitting p N)
    [NonarchimedeanGroup ((L.table K).group x).X] [SecondCountableTopology ((L.table K).group x).X] : Prop :=
  let B := L.table K
  ∃ j : Fin p.t, ∀ d : (B.packet p.residual).Occ, ∃ X : ComponentStandardRow F p j d,
    ComponentExistenceInputs N S X.ρ 1 ⟨_, B.C.arthurPos (p.gl j)⟩ d X.m
      ((B.packet X.y).label X.c) ∧
    ∀ (Q : ComponentInducing X) (s : N.Summand ((B.packet p.residual).label d)),
      S.IsComponentHNT (N.label _ s) X.ρ 1 ⟨_, B.C.arthurPos (p.gl j)⟩ X.m
        ((B.packet X.y).label X.c) →
      ∀ Y : ComponentSelection (L.ops K) N Q s,
        (∀ v, Y.incl v = (L.ops K).blockInd p Q.I.one Q.I.j ((B.packet p.residual).toSupport d)
          ((D ((B.packet p.residual).toSupport d)).inc s v)) →
        ComponentScalarEvidence Y ∧ Nonempty (ComponentIntegralModel.{u,g,r,i,o,t,v,k,a,l,w,m,n,h,j₀} L Y)

/-- From integral data obtain both the component diagram and a single
column with scalar evidence above each inducing occurrence. -/
def ComponentIntegralRowsStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] (L : LocalSystem.{t,v,k,i,g,r,o,a} V)
    {K : Option (Quadratic V)} {Λ : Type l} {S : StandardModules.{g,r,l} Λ}
    (F : StarCommonField.{u,g,r,i,o,t,v,k,l} (L.table K) S) (_ : PacketCoordinates (L.table K))
    {x : Key K} (p : (L.table K).Presentation x) (N : p.Counts) (D : (L.ops K).Splitting p N)
    [NonarchimedeanGroup ((L.table K).group x).X] [SecondCountableTopology ((L.table K).group x).X],
    L.PacketInput x.G → (L.table K).Presents x → x.G.CoTempered x.ψ → p.t = 1 →
    (((L.table K).packet x).MultiplicityFree) → (((L.table K).packet p.residual).MultiplicityFree) →
    ComponentIntegralRows.{u,g,r,i,o,t,v,k,a,l,w,m,n,h,j₀} L F N D →
    ComponentOneDiagram L F N ∧ ComponentColumnRows L F N

end Langlands.Endoscopy.CoTempered
