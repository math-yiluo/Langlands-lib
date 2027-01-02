import Langlands.Stabilization.Local.Weighted.CoverStableDualStatement

/-! # The stable restriction of the covering projection -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

open CentralCoverChart

/-- Lifted conjugation acts trivially on stable test classes. The forward
transpose identifies the stable geometric distributions with those on the image. -/
def CoverStableProjectionLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G S : SourceSpace F} (C : CentralCoverChart G S),
    C.RegularPassage → C.StableChart → (∃ U, C.Representatives U) →
    (∀ r : Regular G.α, r.val ∈ C.downstairs → torus G r = (rationalTwist G.α).centralizer r.val) →
    HasStableCuts G C.downstairs → HasStableCuts S C.upstairs →
    ∀ (R : StableSource G) (A : StableSource S), Nonempty C.Passage ∧
    ∀ T : C.Passage,
      (∀ u φ, toStable A C.upstairs (T.act u φ) = toStable A C.upstairs φ) ∧
      stableIn A C.upstairs ≤ T.isotypic ∧
      ∃ e : stableIn A C.upstairs ≃ₗ[ℂ] stableIn R (C.proj '' C.upstairs),
        (∀ a, (e a).val = T.forward a.val) ∧
        (∀ δ, (e.symm δ).val = T.reverse (C.includeImage δ.val))

#check Langlands.Stabilization.Local.Weighted.CoverStableProjectionLaws
end Langlands.Stabilization.Local.Weighted
