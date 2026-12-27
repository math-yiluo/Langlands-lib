import Langlands.Endoscopy.Archimedean.SliceBlock
import Langlands.Endoscopy.Archimedean.MatrixExtraction

/-! # Ordinary matrix coefficients on a twisted inducing block -/

noncomputable section
open MeasureTheory Langlands.RealReductive
open scoped Classical

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

universe u v w a b

/-- Stability of the tests under left compact translations and right
translations in the twisted space. -/
def Tests.LeftCompactRightGroupStable (A : Tests.{u,v}) : Prop :=
  (∀ f ∈ A.test, ∀ k, A.left k f ∈ A.test) ∧
  ∀ f ∈ A.test, ∀ g : A.G, (fun γ => f (A.twist.right γ g)) ∈ A.test

namespace SliceBlock
variable {A : Tests.{u,v}} [MeasurableSpace A.G] [BorelSpace A.G]
  {δ : A.X} {μ : Measure A.G} {ω : A.G →* ℂ}
  (B : SliceBlock.{u,v,w,a,b} A δ μ ω)

/-- Fixed compact input and output models for one character. The twisted
operator relates their coordinates on each parameter slice. -/
structure Frames (β : AddChar B.S.R ℂ) where
  n : ℕ
  pos : 0 < n
  out : ∀ x, EuclideanSpace ℂ (Fin n) →ₗᵢ[ℂ] (B.rep x).Space
  inp : ∀ x, EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (B.rep x).Space
  full : ∀ x, typeSum ((B.rep x).toFrechet.linearRepresentation.comp A.K.subtype)
    {B.ktype β} = LinearMap.range (out x).toLinearMap
  twist : ∀ r x h v, B.op r x h δ (out x v) = β r • inp x v
  ρ : Representation ℂ A.K (EuclideanSpace ℂ (Fin n))
  σ : Representation ℂ A.K (EuclideanSpace ℂ (Fin n))
  irred_in : ρ.IsIrreducible
  irred_out : σ.IsIrreducible
  act_in : ∀ x (k : A.K) v, (B.rep x).action k.val (inp x v) = inp x (ρ k v)
  act_out : ∀ x (k : A.K) v, (B.rep x).action k.val (out x v) = out x (σ k v)

namespace Frames
variable {B} {β : AddChar B.S.R ℂ} (P : B.Frames β)

abbrev Space := EuclideanSpace ℂ (Fin P.n)

/-- The ordinary integrated operator, applied on the input model, realizes
this matrix family in output coordinates for a test of the given left type. -/
def Realizes (F : B.S.X → Module.End ℂ P.Space) : Prop :=
  ∃ f : A.test, f.val ∈ A.leftPart {B.ktype β} ∧ ∀ x v,
    let u := fun k : (⊤ : Subgroup A.G) => f.val (A.twist.left k.val δ) •
      (B.rep x).action k.val (P.inp x v)
    Integrable u (μ.comap Subtype.val) ∧ (∫ k, u k ∂μ.comap Subtype.val) = P.out x (F x v)

/-- The complex span of ordinary scalar entries over all tests and vectors. -/
def entries : Submodule ℂ (B.S.X → ℂ) :=
  Submodule.span ℂ {g | ∃ F, P.Realizes F ∧ ∃ (v : P.Space) (l : P.Space →ₗ[ℂ] ℂ),
    g = fun x => l (F x v)}

end Frames
end SliceBlock

/-- Scalar entry coverage suffices for the full ordinary matrix condition
used in twisted trace matching. -/
def OrdinaryMatrixStatement : Prop :=
  ∀ (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G], A.LeftCompactRightGroupStable →
    ∀ (δ : A.X) (μ : Measure A.G) [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
      (ω : A.G →* ℂ) (B : SliceBlock.{u,v,w,a,b} A δ μ ω) (β : AddChar B.S.R ℂ)
      (P : B.Frames β),
      (∀ g ∈ P.entries, ∀ T : Module.End ℂ P.Space, P.Realizes (fun x => g x • T)) ∧
      ((∀ g, B.S.IsCoefficient β g → g ∈ P.entries) → B.HasMatrixType β)

end Langlands.Endoscopy.Archimedean.CompactTransfer
