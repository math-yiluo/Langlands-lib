import Langlands.Endoscopy.Archimedean.TwistedSlices
import Langlands.Endoscopy.Archimedean.TraceOccurrence

/-! # Realization of twisted slice values on one inducing block -/

noncomputable section
open MeasureTheory Langlands.RealReductive
open scoped Classical

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v w a b

/-- A family of ordinary Hilbert representations with twisted operators
on the parameter slices and a compact type for each character. -/
structure SliceBlock (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G]
    (δ : A.X) (μ : Measure A.G) (ω : A.G →* ℂ) where
  S : TwistedSlices.{a,b}
  rep : S.X → HilbertRepresentation.{u,w} A.G
  op : ∀ r x, x ∈ S.domain r → A.X → ((rep x).Space →L[ℂ] (rep x).Space)
  invertible : ∀ r x h γ, IsUnit (op r x h γ)
  left : ∀ r x h k γ v, op r x h (A.twist.left k γ) v = (rep x).action k (op r x h γ v)
  right : ∀ r x h γ k v, op r x h (A.twist.right γ k) v =
    ω k • op r x h γ ((rep x).action k v)
  eval : S.R → S.X → (A.test →ₗ[ℂ] ℂ)
  trace : ∀ r x h (f : A.test),
    HasTwistedTraceOn (rep x).action (⊤ : Subgroup A.G) (μ.comap Subtype.val)
      (fun k => f.val (A.twist.left k δ)) (op r x h δ) (eval r x f)
  ktype : AddChar S.R ℂ → A.Types

namespace SliceBlock

variable {A : Tests.{u,v}} [MeasurableSpace A.G] [BorelSpace A.G] {δ : A.X} {μ : Measure A.G}
  {ω : A.G →* ℂ} (B : SliceBlock.{u,v,w,a,b} A δ μ ω)

/-- The twisted representation at a point of a parameter slice. -/
def twisted (r : B.S.R) (x : B.S.X) (h : x ∈ B.S.domain r) :
    OmegaRepresentation.{u,v,w} A.twist ω where
  ordinary := B.rep x
  op := B.op r x h
  invertible := B.invertible r x h
  left := B.left r x h
  right := B.right r x h

/-- The ordinary integrated operator from the transformed compact type to
the original type can realize a scalar function times the identity matrix.
The bases are related by the twisted operator with character `β`. -/
def HasMatrixType (β : AddChar B.S.R ℂ) : Prop :=
  ∃ (n : ℕ) (_ : 0 < n)
    (out : ∀ x, EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] (B.rep x).Space)
    (inp : ∀ x, EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (B.rep x).Space),
    (∀ x, typeSum ((B.rep x).toFrechet.linearRepresentation.comp A.K.subtype)
        {B.ktype β} = LinearMap.range (out x).toLinearMap) ∧
    (∀ r x h v, B.op r x h δ (out x v) = β r • inp x v) ∧
    ∀ g, B.S.IsCoefficient β g → ∃ f : A.test,
      f.val ∈ A.leftPart {B.ktype β} ∧
      ∀ x v, (∫ k : (⊤ : Subgroup A.G), f.val (A.twist.left k.val δ) •
        (B.rep x).action k.val (inp x v) ∂μ.comap Subtype.val) = g x • out x v

end SliceBlock

/-- Ordinary matrix realization for individual compact types gives a single
test realizing any compatible twisted trace values on the whole block. -/
def SliceBlockStatement : Prop :=
  ∀ (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G] (δ : A.X)
    (μ : Measure A.G) [μ.IsMulLeftInvariant] (ω : A.G →* ℂ)
    (B : SliceBlock.{u,v,w,a,b} A δ μ ω), (∀ β, B.HasMatrixType β) →
    (∀ β g, B.S.IsCoefficient β g → ∃ f : A.test,
      f.val ∈ A.leftPart {B.ktype β} ∧
      ∀ r x, x ∈ B.S.domain r → B.eval r x f = β r * g x) ∧
    ∀ F, B.S.Compatible F → ∃ f : A.test,
      f.val ∈ A.leftPart (Finset.univ.image B.ktype) ∧
      ∀ r x, x ∈ B.S.domain r → B.eval r x f = F r x

end Langlands.Endoscopy.Archimedean.CompactTransfer
