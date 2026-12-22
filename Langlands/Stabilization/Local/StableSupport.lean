import Langlands.Stabilization.Local.StableTheta
import Langlands.Stabilization.Local.CompactWeighted

/-! # Compact support of the stable compact weighted integrals, MW VIII.2.5 -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.StableSystem
open Endoscopy.SimultaneousTransfer CompactSystem

universe u v w r k m s z

/-- MW VIII.2.5: the compactness property VIII.1.9(2) passes from the compact weighted
integrals `cI γ` to the stable ones. For a family of distributions `γ` with supports
`supp γ ⊆ X`, if every row entry `cI γ G` is compactly supported in `γ`, then so is the
recursive stable subtraction `S.stableIntegral (cI γ) G` on ordinary classes, and so is
its value `S.stable (cI γ) G` on stable classes. -/
def StableSupportStatement : Prop :=
  ∀ {ι : Type w} {A B : ι → Tests.{u,v}} {W : Type k} [Group W] [TopologicalSpace W]
    (S : StableSystem.{u,v,w,r,k} A B W)
    (M : Type m) {X : Type s} [Group M] [MulAction M X] [TopologicalSpace X]
    {Γ : Type z} (supp : Γ → Set X) (cI : Γ → Row A ℂ),
    (∀ G, SupportedOnCompact M supp fun γ (x : (A G).Q) => cI γ G x) →
    ∀ G, SupportedOnCompact M supp (fun γ (x : (A G).Q) => S.stableIntegral (cI γ) G x) ∧
      SupportedOnCompact M supp (fun γ (y : (B G).Q) => S.stable (cI γ) G y)

end Langlands.Stabilization.Local.StableSystem
