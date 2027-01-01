import Langlands.Stabilization.Local.Weighted.CoverCenterStatement
import Langlands.Stabilization.Local.Weighted.CoverUnipotentStatement

/-! # Central translations and the return map on Shalika germs -/

noncomputable section
open Filter Topology
namespace Langlands.Stabilization.Local.Weighted
open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

namespace CentralCoverChart
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F} (D : CentralCoverChart M N)

/-- Central coordinates in `E` and image coordinates in `X`. -/
def centralBox (E : Set D.Z) (X : Set (rationalPoints M.G)) : Set (rationalPoints M.G) :=
  {y | ∃ z ∈ E, ∃ x ∈ D.upstairs, D.proj x ∈ X ∧ y = z.val * D.proj x}

/-- Small central translations and distributions carried over a small set in the image. -/
def centralNear (r : Filter (rationalPoints M.G)) :
    Filter (D.Z × geomIn M (D.proj '' D.upstairs)) :=
  𝓝 1 ×ˢ r.lift' (fun X => {b : geomIn M (D.proj '' D.upstairs) | b.val ∈ geomIn M X})

end CentralCoverChart
open CentralCoverChart

/-- MW III.3.4 (ii) on central boxes, with expansion, covariance and the
local central invariance of the proper terms as hypotheses. -/
def CoverReturnLaws : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F}
    (D : CentralCoverChart M N), D.RegularPassage → (∃ U, D.Representatives U) →
    HasCuts M D.downstairs → HasCuts N D.upstairs →
    ∃ J : D.Z → geomIn M (D.proj '' D.upstairs) →ₗ[ℂ] geomIn M D.downstairs,
      (∀ z b (f k : SchwartzBruhat (rationalPoints M.G)), (∀ x, k x = f (z.val * x)) →
        (J z b).val (M.tests.classOf f) = b.val (M.tests.classOf k)) ∧
      (∀ E X (δ : geomIn M D.downstairs), δ.val ∈ geomIn M (D.centralBox E X) →
        ∃ (U : Finset D.Z) (b : D.Z → geomIn M (D.proj '' D.upstairs)),
          (∀ z ∈ U, z ∈ E ∧ (b z).val ∈ geomIn M X) ∧ δ = ∑ z ∈ U, J z (b z)) ∧
      ∀ (T : D.Passage), (∀ z b, T.forward (T.reverse (J z b)) = b) ∧
      ∀ {G S : SourceSpace F} (C : CentralCoverChart G S) (L : SourceLevi G M),
        HasCuts G C.downstairs → unip G ≤ geomIn G C.downstairs →
        ∀ [FiniteDimensional ℂ (unip G)] (r : Filter (rationalPoints M.G))
          (R Q : geomIn M D.downstairs →ₗ[ℂ] Distribution (rationalPoints G.G))
          (g : geomIn M D.downstairs →ₗ[ℂ] unip G),
        (∀ z b (f k : SchwartzBruhat (rationalPoints G.G)), (∀ x, k x = f (L.L.chart.i z.val * x)) →
          R (J z b) f = R (D.includeImage b) k) →
        (∀ f : coverTests C.downstairs, ∀ᶠ p in D.centralNear r,
          R (J p.1 p.2) f.val = (g (J p.1 p.2)).val (G.tests.classOf f.val) + Q (J p.1 p.2) f.val) →
        (∀ f : coverTests C.downstairs, ∀ᶠ p in D.centralNear r,
          Q (J p.1 p.2) f.val = Q (D.includeImage p.2) f.val) →
        ∃ E ∈ 𝓝 (1 : D.Z), ∃ X ∈ r,
          (∀ z ∈ E, ∀ b : geomIn M (D.proj '' D.upstairs), b.val ∈ geomIn M X →
            g (J z b) = g (D.includeImage b)) ∧
          ∀ δ : geomIn M D.downstairs, δ.val ∈ geomIn M (D.centralBox E X) →
            g δ = g (D.includeImage (T.forward (T.reverse δ)))

#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.centralBox
#check Langlands.Stabilization.Local.Weighted.CentralCoverChart.centralNear
#check Langlands.Stabilization.Local.Weighted.CoverReturnLaws
end Langlands.Stabilization.Local.Weighted
