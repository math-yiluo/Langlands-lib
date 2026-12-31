import Langlands.Stabilization.Local.WeightedPadic.ParabolicTransport
import Langlands.TraceFormula.Ordinary.WeightedCharacter.LeviWeights

/-! # Transport of relative weights across a wall -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.WeightedPadic
open GMFamily Spectral WeightedReal TraceFormula.Ordinary.WeightedCharacter

universe v r w w'

/-- Changing the base by one wall preserves all relative weights of the traced
chamber germ if the test operators intertwine at zero displacement. -/
def FaceTransportStatement : Prop :=
  ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} {V : Type w} [AddCommGroup V] [Module ℂ V]
    {V' : Type w'} [AddCommGroup V'] [Module ℂ V']
    {D : WeightBlock.{v,w,r,0} Λ V a} {D' : WeightBlock.{v,w',r,0} Λ V' a}
    {s : RealTorus Λ} {α : B} {v : a} {A : StrongDual ℝ a → D.H →L[ℂ] D'.H}
    {U : ℝ → D.H →L[ℂ] D.H}, D.WallTransport D' s R α v A U →
    IsRootSet R → IsLeviSpace R a → α ∈ R → restrictedRoot a α = v →
    RegularWeight.RegularData R a (D.J s) (D.opp s) →
    RegularWeight.RegularData R a (D'.J s) (D'.opp s) →
    ∀ (T : D.H →L[ℂ] D.H) (T' : D'.H →L[ℂ] D'.H), T'.comp (A 0) = (A 0).comp T →
    ∀ Q ∈ faces R a,
      faceWeight R a (fun P ℓ => weightedBlock
        (RegularWeight.chamber a (D'.J s) (D'.opp s) P ℓ) T') Q =
      faceWeight R a (fun P ℓ => weightedBlock
        (RegularWeight.chamber a (D.J s) (D.opp s) P ℓ) T) Q

#check FaceTransportStatement

end Langlands.Stabilization.Local.WeightedPadic
