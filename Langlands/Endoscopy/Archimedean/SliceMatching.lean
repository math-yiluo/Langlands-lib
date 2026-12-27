import Langlands.Endoscopy.Archimedean.SliceBlock
import Langlands.Endoscopy.Archimedean.LeviInterpolation

/-! # Simultaneous trace matching on one level of compact types -/

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.Archimedean

open CompactTransfer PW.Levi PW.Levi.Characters

universe u v w a d l x i b c z k

namespace CompactTransfer

variable {A : Tests.{u,v}} [MeasurableSpace A.G] [BorelSpace A.G]
  {δ : A.X} {μ : Measure A.G} {ω : A.G →* ℂ}

/-- Twisted operators at translated parameters are similar up to the
specified phase. The equivalence need not be unitary. -/
def SliceBlock.HasTransport (B : SliceBlock.{u,v,w,a,d} A δ μ ω) : Prop :=
  ∀ r s x (h : x ∈ B.S.domain r), ∃ U : (B.rep x).Space ≃L[ℂ] (B.rep (s +ᵥ x)).Space,
    ∀ γ v, U (B.op r x h γ v) =
      B.S.phase s • B.op (r + B.S.shift s) (s +ᵥ x) (B.S.move r s x h) γ (U v)

/-- A finite collection of blocks at a given compact type bound. The
chosen types of a block cannot occur in another block in the collection. -/
structure SliceLevel (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G]
    (δ : A.X) (μ : Measure A.G) (ω : A.G →* ℂ) (Ω : Finset A.Types) where
  size : ℕ
  block : Fin size → SliceBlock.{u,v,w,a,d} A δ μ ω
  bound : ∀ i β, (block i).ktype β ∈ Ω
  separate : ∀ i j, i ≠ j → ∀ β r x (h : x ∈ (block j).S.domain r),
    ¬Occurs (A := A) ((block i).ktype β) (compactAction (A := A) ((block j).twisted r x h))
  matrix : ∀ i β, (block i).HasMatrixType β
  transport : ∀ i, (block i).HasTransport
  extend : ∀ i (f : A.test) r, ∃ g ∈ (block i).S.space,
    ∀ x, x ∈ (block i).S.domain r → g x = (block i).eval r x f

/-- Arbitrary finite combinations of the actual trace evaluations on the slices. -/
def SliceLevel.span {Ω : Finset A.Types} (Z : SliceLevel.{u,v,w,a,d} A δ μ ω Ω) :
    Submodule ℂ (A.test → ℂ) :=
  Submodule.span ℂ {t | ∃ i r x, x ∈ (Z.block i).S.domain r ∧ t = (Z.block i).eval r x}

end CompactTransfer

/-- Simultaneous matching on finite collections of separated blocks and
the resulting matching criterion for occurrence levels. -/
def SliceMatchingStatement : Prop :=
  ∀ (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G] (δ : A.X)
    (μ : Measure A.G) [μ.IsMulLeftInvariant] (ω : A.G →* ℂ),
    (∀ (Ω : Finset A.Types) (Z : SliceLevel.{u,v,w,a,d} A δ μ ω Ω) (f : A.test),
      ∃ g : A.test, g.val ∈ A.leftPart Ω ∧ ∀ t ∈ Z.span, t g = t f) ∧
    ∀ (E : TypeExhaustion A) (Z : ∀ n, SliceLevel.{u,v,w,a,d} A δ μ ω (E.types n))
      {L : Type l} {U : Type x} (C : L → Characters.{x,i,b,c,z} U)
      {J : L → Type k} (D : ∀ m, (C m).blocks.Coordinates (J m))
      (s : ∀ m, J m → ℕ) (Φ : A.test →ₗ[ℂ] Families (data C)),
      (∀ m j (t : PW.imaginary (C m).blocks.dim),
        traceAt C Φ m ((D m).basis j) t.val ∈ (Z (s m j)).span) →
      MatchesLevels A E C D s Φ

end Langlands.Endoscopy.Archimedean
