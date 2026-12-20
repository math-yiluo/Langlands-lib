import Langlands.Endoscopy.Weighted.PairedStableNormalization
import Langlands.Endoscopy.Weighted.RationalLie

/-! # Stable Lie recursions from integral models with a common centralizer torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RationalLie

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory MulAction
open GroupScheme Langlands.AlgebraicGeometry.PointTopology QuotientIntegration Ngo.Nonstandard
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie ENNReal

universe u i j k s t r

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance modelTop {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] :
    TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- The ambient model, the rational class representatives with a common
scheme centralizer, and the real measure and projected vertices for the weight. -/
structure ModelNode (T : CommGroupScheme (Spec (CommRingCat.of F))) where
  G : GroupScheme (Spec (CommRingCat.of F))
  reductive : IsConnectedReductive G
  [affineHom : IsAffineHom G.X.hom]
  [affine : IsAffine G.X.left]
  [smooth : Smooth G.X.hom]
  model : IntegralModel ↥𝒪[F] F G
  C : Type k
  [finite : Finite C]
  point : C → Space G
  closed : ∀ c, IsClosed (stabilizer (rationalPoints G) (point c) : Set (rationalPoints G))
  embedding : C → (T.toGrp ⟶ G)
  subgroup : ∀ c, IsClosedSubgroup (embedding c)
  represents : ∀ c, (Lie.elementCentralizer G (point c).toMul).IsRepresentedBy (embedding c)
  I : Type i
  [parabolics : Finite I]
  V : Type j
  [add : NormedAddCommGroup V]
  [realSpace : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [meas : MeasurableSpace V]
  [borelV : BorelSpace V]
  dv : Measure V
  [haarV : dv.IsAddHaarMeasure]
  vertices : ∀ c, LeftQuotient (stabilizer (rationalPoints G) (point c)) → I → V

attribute [instance] ModelNode.affineHom ModelNode.affine ModelNode.smooth ModelNode.finite
  ModelNode.parabolics ModelNode.add ModelNode.realSpace ModelNode.fd ModelNode.meas
  ModelNode.borelV ModelNode.haarV

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}

namespace ModelNode

variable (N : ModelNode T)

/-- The class sum uses the model lattice, with ambient mass one on integral points. -/
def data : LieSumData F := ofModel N.model N.point N.closed N.dv N.vertices

variable [IsAffine T.X.left]

/-- The topological and measure properties for the quotient integrals,
including the canonical identification of the stabilizers. -/
def Realized : Prop :=
  T2Space N.data.G ∧ N.data.dg.Regular ∧ N.data.dg.IsMulRightInvariant ∧
    ∃! f : N.data.TorusIdentifications T,
      ∀ c z, (f c z).val = rationalPoints.map (N.embedding c) z

/-- Reduction normalization tested on the image of the positive subgroup
under each centralizer embedding. -/
def Normalized {X : Type r} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) (m : N.data.Measures) : Prop :=
  ∀ c, m.dt c {g | g.val ∈ rationalPoints.map (N.embedding c) ''
    (torusPositive T hT : Set (rationalPoints T.toGrp))} = ↑(reductionMass e)

end ModelNode

/-- Assemble the model sums with the stabilizer identifications induced
by the closed embeddings. -/
def modelTower [IsAffine T.X.left] {α : Type s} (H : StableTower.{s,t} α)
    (N : α → ModelNode.{u,i,j,k} T) (p : ∀ x, (N x).Realized) : TorusLieTower T where
  Index := α
  tower := H
  data x := (N x).data
  hausdorff x := (p x).1
  regular x := (p x).2.1
  right x := (p x).2.2.1
  ident x := (p x).2.2.2.choose

/-- Existence of the model tower and a characterization of its reduction
evaluation using only volumes on the actual rational stabilizers. -/
def ModelTowerStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    [IsAffine T.X.left] {X : Type r} [AddCommGroup X] (e : X ≃ₗ[ℤ] geometricCharacters T)
    (hT : IsTorus T.toGrp) {α : Type s} (H : StableTower.{s,t} α)
    (N : α → ModelNode.{u,i,j,k} T) : Prop :=
  (∀ x, (N x).Realized) ∧
  (∃! m : ∀ x, (N x).data.Measures, ∀ x, (N x).Normalized e hT (m x)) ∧
  ∀ (p : ∀ x, (N x).Realized) (dt : pointMeasure T), ReductionHaar e hT dt →
    ∀ z : α → ℂ, (modelTower H N p).Evaluates dt z ↔
      ∃ m : ∀ x, (N x).data.Measures, (∀ x, (N x).Normalized e hT (m x)) ∧
        ∀ x, z x = LieSumData.stableValue H (fun y => (N y).data) m x

end Langlands.Endoscopy.Weighted.RationalLie
