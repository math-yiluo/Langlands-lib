import Langlands.Endoscopy.Classification.EarlierLocallyDiscrete
import Langlands.Endoscopy.Classification.LateStages

/-! # The earlier input from earlier comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Global GlobalPacket

universe u v w i g r o a e j z b n

/-- At one index, suppose that every parameter in the range of the late global
calculation has an earlier comparison satisfying `Comparison` at its key, and
that the second endoscopic character relation holds at that key. Then the
earlier input holds at that index. -/
def ComparisonEarlierInputStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (L : LocalSystem.{u,v,w,i,g,r,o,a} W)
    (G : Index (Quadratic W)),
    (∀ ψ, L.GlobalCase G ψ → (L.transfer G.extension).ECR2 (G.key ψ)) →
    (∀ ψ, L.GlobalCase G ψ →
      ∃ C : (L.transfer G.extension).EarlierComparison.{u,v,w,i,g,r,o,a,e,j,z,b,n}
        (G.key ψ), C.Comparison) →
    L.EarlierInput.{u,v,w,i,g,r,o,a,e,j,z,b} G

end Langlands.Endoscopy.Classification
