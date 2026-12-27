import Langlands.Endoscopy.Archimedean.RegularSlices
import Langlands.Endoscopy.Archimedean.SmoothMatrix
import Langlands.Endoscopy.Archimedean.LeviInterpolation

/-! # Compact type bounds by interpolation at regular parameters -/

noncomputable section
open MeasureTheory Langlands.RealReductive
open scoped Classical
namespace Langlands.Endoscopy.Archimedean
open CompactTransfer PW.Levi PW.Levi.Characters

universe u v w a b c d l x i j k z q t

namespace CompactTransfer

/-- A finite collection of sampled blocks on a level of the compact dual.
On the samples, earlier types and selected types of other blocks are absent. -/
structure SampleLevel (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G]
    (δ : A.X) (μ : Measure A.G) (ω : A.G →* ℂ) (E : TypeExhaustion A) (n : ℕ) where
  size : ℕ
  block : Fin size → SliceBlock.{u,v,w,a,b} A δ μ ω
  samples : ∀ i, (block i).Samples.{u,v,w,a,b,c}
  bound : ∀ i β, (block i).ktype β ∈ E.types n
  earlier : ∀ m < n, ∀ τ ∈ E.types m, ∀ i r x (hx : x ∈ (samples i).points r),
    ¬Occurs (A := A) τ (compactAction (A := A)
      ((block i).twisted r x ((samples i).inside r hx)))
  separate : ∀ i j, i ≠ j → ∀ β r x (hx : x ∈ (samples j).points r),
    ¬Occurs (A := A) ((block i).ktype β) (compactAction (A := A)
      ((block j).twisted r x ((samples j).inside r hx)))

namespace SampleLevel
variable {A : Tests.{u,v}} [MeasurableSpace A.G] [BorelSpace A.G]
  {δ : A.X} {μ : Measure A.G} {ω : A.G →* ℂ} {E : TypeExhaustion A} {n : ℕ}
  (Z : SampleLevel.{u,v,w,a,b,c} A δ μ ω E n)

/-- Pointwise closure on all tests of the span of sampled trace evaluations. -/
def closedSpan : Set (A.test → ℂ) :=
  closure (↑(Submodule.span ℂ {t : A.test → ℂ | ∃ i r x, x ∈ (Z.samples i).points r ∧
    t = (Z.block i).eval r x}) : Set (A.test → ℂ))

/-- Scalar coverage by ordinary integrated matrix coefficients for each block. -/
def Covers : Prop :=
  ∀ i β, ∃ P : (Z.block i).Frames β,
    ∀ g, (Z.block i).S.IsCoefficient β g → g ∈ P.integralSpan

end SampleLevel
end CompactTransfer

/-- A sampled criterion for both directions of compact type comparison,
including realization of entire invariant families when the image is known. -/
def SampleInterpolationStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [m : MeasurableSpace G] [bG : BorelSpace G] (R : RealReductiveGroup 𝔸 G)
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
    (δ : X) (μ : Measure G) [μ.IsHaarMeasure] (ω : G →* ℂ), UnitaryCharacter ω →
    ∀ {L : Type l} [Finite L] {U : Type x} (C : L → Characters.{x,i,j,k,z} U)
      {J : L → Type q} (D : ∀ m, (C m).blocks.Coordinates (J m)) (s : ∀ m, J m → ℕ),
      (∀ m n, {j | s m j = n}.Finite) → (∀ m u, {ξ | (C m).ambient ξ = u}.Finite) →
    let A := Tests.smooth R B hB δ
    letI : MeasurableSpace A.G := m
    letI : BorelSpace A.G := bG
    ∀ (E : TypeExhaustion A) (Z : ∀ n, SampleLevel.{u,v,w,a,b,c} A δ μ ω E n)
      (Φ : A.test →ₗ[ℂ] Families (data C)), (∀ n, (Z n).Covers) →
      (∀ n i f, ((Z n).samples i).Expands C (Φ f) f) →
      (∀ m j (y : PW.imaginary (C m).blocks.dim), traceAt C Φ m ((D m).basis j) y.val ∈
        (Z (s m j)).closedSpan) →
      let I := inducing C D s Φ
      letI : PartialOrder I.Label := (inferInstance : PartialOrder ℕ)
      let T := spectrum (data C) (types C) Φ
      (∃ P : Interpolation A I, P.lowest = E.types) ∧ Nonempty (SupportLink I T) ∧
      T.TypeComparison A.bounded ∧
      ∀ {W : Type t} [Group W] (ρ : W →* (Families (data C) ≃L[ℂ] Families (data C))),
        LinearMap.range Φ = fixed (data C) ρ →
        ∀ S : Finset U, ∃ Ω : Finset A.Types, ∀ F ∈ fixed (data C) ρ,
          (∀ y, label (data C) (types C) y ∉ S → values (data C) F y = 0) →
          ∃ g : A.test, A.bounded Ω g ∧ Φ g = F

end Langlands.Endoscopy.Archimedean
