import Langlands.Endoscopy.Archimedean.OrdinaryMatrix

/-! # Scalar integrals for smooth tests on a real twisted space -/

noncomputable section
open MeasureTheory Langlands.RealReductive
open scoped Classical
namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v w a b d

namespace SliceBlock.Frames
variable {A : Tests.{u,v}} [MeasurableSpace A.G] [BorelSpace A.G]
  {δ : A.X} {μ : Measure A.G} {ω : A.G →* ℂ}
  {B : SliceBlock.{u,v,w,a,b} A δ μ ω} {β : AddChar B.S.R ℂ} (P : B.Frames β)

/-- The integrated action on the input model in the coordinates of the output model. -/
def Integrates (f : A.test) (F : B.S.X → Module.End ℂ P.Space) : Prop :=
  ∀ x v, let u := fun k : (⊤ : Subgroup A.G) => f.val (A.twist.left k.val δ) •
      (B.rep x).action k.val (P.inp x v)
    Integrable u (μ.comap Subtype.val) ∧ (∫ k, u k ∂μ.comap Subtype.val) = P.out x (F x v)

/-- Scalar matrix coefficient integrated directly against a test in the group chart. -/
def scalarIntegral (f : A.test) (v : P.Space) (l : P.Space →ₗ[ℂ] ℂ) (x : B.S.X) : ℂ :=
  ∫ k : (⊤ : Subgroup A.G), f.val (A.twist.left k.val δ) *
    l (ContinuousLinearMap.adjoint (P.out x).toContinuousLinearMap
      ((B.rep x).action k.val (P.inp x v))) ∂μ.comap Subtype.val

/-- Span of scalar integrals over all tests of the output left type. -/
def integralSpan : Submodule ℂ (B.S.X → ℂ) :=
  Submodule.span ℂ {g | ∃ f : A.test, f.val ∈ A.leftPart {B.ktype β} ∧
    ∃ v l, g = P.scalarIntegral f v l}

end SliceBlock.Frames

/-- On real smooth tests each test of the output left type defines a unique
matrix family. The required scalar coverage can be checked by scalar integrals. -/
def SmoothMatrixStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [m : MeasurableSpace G] [bG : BorelSpace G] (R : RealReductiveGroup 𝔸 G)
    {X : Type v} [TopologicalSpace X] (D : TwistedSpace G X) (hD : D.IsTopological) (δ : X),
    let A := Tests.smooth R D hD δ
    letI : MeasurableSpace A.G := m
    letI : BorelSpace A.G := bG
    A.LeftCompactRightGroupStable ∧ ∀ (μ : Measure G) [μ.IsHaarMeasure] (ω : G →* ℂ)
      (B : SliceBlock.{u,v,w,a,b} A δ μ ω) (β : AddChar B.S.R ℂ) (P : B.Frames β),
      (∀ f : A.test, f.val ∈ A.leftPart {B.ktype β} → ∃! F, P.Integrates f F) ∧
      P.integralSpan = P.entries ∧
      ((∀ g, B.S.IsCoefficient β g → g ∈ P.integralSpan) → B.HasMatrixType β)

end Langlands.Endoscopy.Archimedean.CompactTransfer
