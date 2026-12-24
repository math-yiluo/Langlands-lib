import Langlands.Endoscopy.Classification.ParabolicSlices
import Langlands.Endoscopy.Classification.ResidualGLTests
import Langlands.Endoscopy.Classification.CompositionRow

/-! # Construction of the induction matrix from product coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis SimultaneousTransfer ECR.Parabolic
open scoped Classical
universe u v w i g r o l

namespace Points
variable {D : ECR.Catalog.{u,v,w}} (Y : Points.{u,v,w,g} D) (G H : D.G)
    {X : Type g} [Group X] [TopologicalSpace X]
    (P : ParabolicModel (Y.group G).X (X × (Y.group H).X))
    {V : Type (max g r)} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ X V)

/-- For the matrix the induced representations must have finite length on
all residual classes, including those outside the residual packet. -/
def InductionLength : Prop := ∀ c : LocalGroup.Irr.{g,max g r} (Y.group H),
  IsFiniteLength (MonoidAlgebra ℂ (Y.group G).X)
    (P.ind (MixedProductTensor.external σ ((Y.group H).model c).representation)).asModule

variable [MeasurableSpace X] [IsTopologicalGroup X] [BorelSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
    [NonarchimedeanGroup (Y.group G).X] [SecondCountableTopology (Y.group G).X]
    [SecondCountableTopology (Y.group H).X]
    {μ : Measure X} [μ.IsHaarMeasure]
    (C : P.Coordinates (μ.prod (Y.group H).haar))
    (ha : IsAdmissible σ) (hl : Y.InductionLength G H P σ)

/-- The composition factors of induction from a fixed GL representation. -/
def inducedRow (c : LocalGroup.Irr.{g,max g r} (Y.group H)) :
    LocalGroup.Irr.{g,max g r} (Y.group G) →₀ ℂ :=
  Y.compositionRow G (P.admissible_ind C.compact
    (TwoFactorExternalTensor.admissible σ ((Y.group H).model c).representation ha c.property)) (hl c)

theorem inducedRow_trace {b : Multiset D.Block} (M : GLTestChart.{u,v,w,g,l} D b X)
    (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (c : LocalGroup.Irr.{g,max g r} (Y.group H)) (f : SchwartzBruhat (Y.group G).X) :
    let θ := Character.distribution μ σ ha
    let E := C.slices (M.tests θ) f
    Y.spectrum.realize G (Y.inducedRow G H P σ C ha hl c) f =
      ∑ j, (M.data θ).theta (E.gl j) * (Y.group H).theta c (E.rest j) := by
  intro θ E
  let τ := ((Y.group H).model c).representation
  let ρ := MixedProductTensor.external σ τ
  have hρ : IsAdmissible ρ := TwoFactorExternalTensor.admissible σ τ ha c.property
  have hi := P.admissible_ind C.compact hρ
  have e := Y.realize_compositionRow G hi (hl c) f
  have eq := C.trace (ρ := ρ) ord hρ f hi
  refine (e.trans eq).trans ?_
  exact Generic.externalTrace μ (Y.group H).haar (C.constant f)
    (fun j => M.tests θ (E.gl j)) E.rest (C.slices_expand (M.tests θ) f)
    σ τ ha c.property hρ

end Points

namespace PacketTable.ProperInduction
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    (p : B.ProperInduction x) (T : B.GeneralLinear)
    (P : ParabolicModel (B.group x).X (p.Levi T))

variable [NonarchimedeanGroup (B.group x).X] [SecondCountableTopology (B.group x).X]
  [SecondCountableTopology (B.group p.residual).X]
  [∀ j, SecondCountableTopology (T.group (B.C.dim (p.gl j))).X]

/-- Input in the case where GL matrix coordinates are available on the GL
product. Finite length is required on all classes to define the full matrix. -/
structure MatrixChart where
  dg : Measure (p.GLProduct T)
  [haar : dg.IsHaarMeasure]
  coords : P.Coordinates (dg.prod (B.group p.residual).haar)
  components : coords.Components
  gl : GLTestChart.{u,v,w,g,l} B.C p.glBlocks (p.GLProduct T)
  finite : B.Y.InductionLength (B.P x).group (B.P p.residual).group P (p.glModel T)

namespace MatrixChart
variable {p T P} (C : p.MatrixChart.{u,v,w,i,g,r,o,l} T P)
attribute [local instance] haar

/-- Actual distribution of the GL factor of the inducing representation. -/
def theta : Distribution (p.GLProduct T) :=
  Character.distribution C.dg (p.glModel T) (p.glModel_admissible T)

abbrev data := C.gl.data C.theta

/-- Each row is the formal sum of composition factors of the actual induction. -/
def matrix : p.MatrixOfClasses :=
  B.Y.inducedRow (B.P x).group (B.P p.residual).group P (p.glModel T)
    C.coords (p.glModel_admissible T) C.finite

abbrev expansion (f : B.S.Test (B.P x).group) := C.coords.slices (C.gl.tests C.theta) f

set_option maxHeartbeats 500000 in
theorem trace (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (c : B.S.Irr (B.P p.residual).group) (f : B.S.Test (B.P x).group) :
    B.S.realize (B.P x).group (C.matrix c) f =
      ∑ j, C.data.theta ((C.expansion f).gl j) *
        B.S.theta (B.P p.residual).group c ((C.expansion f).rest j) := by
  have e := B.Y.inducedRow_trace (B.P x).group (B.P p.residual).group P (p.glModel T)
    C.coords (p.glModel_admissible T) C.finite C.gl ord c f
  dsimp only at e
  unfold matrix data expansion theta
  exact e

/-- Formal normalized induction with the actual sampled expansion. -/
def induction (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) :
    Induction C.data B.S (B.P p.residual) (B.P x) C.matrix where
  index := fun h => p.residual_kind.symm.trans h
  linear := B.Y.testLinearity _
  ct := C.expansion
  trace := C.trace ord
  component := fun f j z hz => C.coords.slices_component (C.gl.tests C.theta) C.components f j z hz

/-- The pointwise contraction used in descent is the evaluation of the
actual GL character on the normalized constant term in its GL variable. -/
theorem contract (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r})
    (f : B.S.Test (B.P x).group) (z : (B.group p.residual).X) :
    (C.induction ord).contract f z = C.theta (C.coords.glSlice f z) := by
  have eq := C.coords.slices_average (C.gl.tests C.theta) C.theta (C.gl.character C.theta)
    f (sheets (B.C.kind (B.P x).group) (B.C.kind (B.P p.residual).group)) z
  refine eq.trans ?_
  rw [p.residual_kind]
  simp [sheets]

/-- In particular the constructed formal matrix and ordinary parabolic
model have compatible constant terms on the residual packet. -/
def compatible (ord : ParabolicChart.OrdinaryInductionTraceStatement.{g,max g r}) :
    p.ConstantTerm T P (C.induction ord) where
  dg := C.dg
  coords := C.coords
  gl := C.gl.tests C.theta
  character := C.gl.character C.theta
  expansion := fun f => C.coords.slices_expand (C.gl.tests C.theta) f

end MatrixChart
end PacketTable.ProperInduction
end Langlands.Endoscopy.Classification
