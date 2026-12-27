import Langlands.Endoscopy.Archimedean.SliceExtension
import Langlands.Endoscopy.Archimedean.SpectralRows
import Mathlib.Analysis.Normed.Affine.Isometry

/-! # Paley–Wiener control of trace slices in terms of Levi families -/

noncomputable section
open MeasureTheory

namespace Langlands.Endoscopy.Archimedean

open PW PW.Levi PW.Levi.Characters CompactTransfer
universe u v w a b c l x i j k z

/-- Finite linear combinations of restrictions of evaluations against elliptic
Levi distributions. A parameter map may have a purely imaginary shift. -/
def PW.Levi.Characters.restrictions {L : Type l} {X : Type x}
    (C : L → Characters.{x,i,j,k,z} X) (F : Families (data C))
    {n : ℕ} (D : Submodule ℂ (Parameter n)) : Submodule ℂ (D → ℂ) :=
  Submodule.span ℂ {f | ∃ (m : L) (v : (C m).Dist)
    (p : D →ᵃⁱ[ℂ] Parameter (C m).blocks.dim),
    (∀ x : D, ‖PW.realPart (p x)‖ = ‖PW.realPart x.val‖) ∧
    f = fun x => (C m).coord.extend ((data C m).read (F m)) v (p x)}

/-- One radius suffices for all such restrictions of a given family. This
supplies the analytic estimate for extending the twisted trace of a test
on every chart admitting such a character expansion. -/
def SliceEstimatesStatement : Prop :=
  ∀ {L : Type l} [Finite L] {X : Type x} (C : L → Characters.{x,i,j,k,z} X)
    (F : Families (data C)), ∃ t : ℝ, 0 < t ∧
    (∀ {n : ℕ} (D : Submodule ℂ (Parameter n)) (f : D → ℂ),
      f ∈ restrictions C F D → IsSliceOn D t f) ∧
    ∀ (A : Tests.{u,v}) [MeasurableSpace A.G] [BorelSpace A.G] (δ : A.X)
      (μ : Measure A.G) (ω : A.G →* ℂ) (B : SliceBlock.{u,v,w,a,b} A δ μ ω)
      (r : B.S.R) (Y : SliceChart.{a,b,c} B.S r),
      (∀ h : Y.H, ∀ x : Y.D, PW.realPart x.val = 0 → x ∈ closure {y | B.SimilarAt Y h y}) →
      ∀ f : A.test, (fun x => B.eval r (Y.point x) f) ∈ restrictions C F Y.D →
      ∀ s : ℝ, t < s → ∃ g, IsSlice s g ∧ Y.action.Invariant g ∧ g ∘ Y.coord ∈ B.S.space ∧
        ∀ x, x ∈ B.S.domain r → g (Y.coord x) = B.eval r x f

end Langlands.Endoscopy.Archimedean
