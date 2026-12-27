import Langlands.Endoscopy.Archimedean.SliceEstimates

/-! # Trace matching from regular points on twisted parameter slices -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace Langlands.Endoscopy.Archimedean

open PW PW.Levi PW.Levi.Characters CompactTransfer
universe u v w a b c l x i j k z

namespace CompactTransfer.SliceBlock
variable {A : Tests.{u,v}} [MeasurableSpace A.G] [BorelSpace A.G]
  {δ : A.X} {μ : Measure A.G} {ω : A.G →* ℂ} (B : SliceBlock.{u,v,w,a,b} A δ μ ω)

/-- Transport at a single point by a simultaneous intertwiner, with the phase
of the finite group action. -/
def TransportAt (r s : B.S.R) (x : B.S.X) : Prop :=
  ∃ (h : x ∈ B.S.domain r) (U : (B.rep x).Space ≃L[ℂ] (B.rep (s +ᵥ x)).Space),
    ∀ γ v, U (B.op r x h γ v) =
      B.S.phase s • B.op (r + B.S.shift s) (s +ᵥ x) (B.S.move r s x h) γ (U v)

/-- The chosen samples are points where the trace expansion is known. For
both kinds of symmetry, the pairs of samples admitting intertwiners must
accumulate at every imaginary point of the source slice. -/
structure Samples where
  chart : ∀ r, SliceChart.{a,b,c} B.S r
  points : B.S.R → Set B.S.X
  inside : ∀ r, points r ⊆ B.S.domain r
  holomorphic : ∀ r s : B.S.R, Differentiable ℂ (fun x : (chart r).D =>
    (chart (r + B.S.shift s)).coord (s +ᵥ (chart r).point x))
  similar : ∀ r (h : (chart r).H) (x : (chart r).D), realPart x.val = 0 →
    x ∈ closure {y | (chart r).point y ∈ points r ∧
      (chart r).point ((chart r).move h y) ∈ points r ∧ B.SimilarAt (chart r) h y}
  transport : ∀ r s (x : (chart r).D), realPart x.val = 0 →
    x ∈ closure {y | (chart r).point y ∈ points r ∧
      s +ᵥ (chart r).point y ∈ points (r + B.S.shift s) ∧ B.TransportAt r s ((chart r).point y)}

/-- Only the sampled values have to agree with a restriction of the Levi family. -/
def Samples.Expands {B : SliceBlock.{u,v,w,a,b} A δ μ ω} (Y : B.Samples.{u,v,w,a,b,c})
    {L : Type l} {X : Type x} (C : L → Characters.{x,i,j,k,z} X)
    (F : Families (data C)) (f : A.test) : Prop :=
  ∀ r, ∃ g ∈ restrictions C F (Y.chart r).D, ∀ x : (Y.chart r).D,
    (Y.chart r).point x ∈ Y.points r → g x = B.eval r ((Y.chart r).point x) f

end CompactTransfer.SliceBlock

/-- Regular transport and the sampled expansion suffice for compatibility,
and hence for matching under the ordinary matrix condition. -/
def RegularSlicesStatement : Prop :=
  ∀ {L : Type l} [Finite L] {X : Type x} (C : L → Characters.{x,i,j,k,z} X)
    (F : Families (data C)) (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G]
    (δ : A.X) (μ : Measure A.G) [μ.IsMulLeftInvariant] (ω : A.G →* ℂ)
    (B : SliceBlock.{u,v,w,a,b} A δ μ ω) (Y : B.Samples.{u,v,w,a,b,c})
    (f : A.test), Y.Expands C F f →
      (∃ V, B.S.Compatible V ∧ ∀ r x, x ∈ Y.points r → V r x = B.eval r x f) ∧
      ((∀ β, B.HasMatrixType β) → ∃ g : A.test,
        g.val ∈ A.leftPart (Finset.univ.image B.ktype) ∧
        ∀ r x, x ∈ Y.points r → B.eval r x g = B.eval r x f)

end Langlands.Endoscopy.Archimedean
