import Langlands.Endoscopy.Classification.LocalPacketProjection
import Langlands.Endoscopy.CoTempered.PairedExtension
import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement

/-! # Determination on one component by a bound or a square identity -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical
universe u v w i g r o m a

namespace SupportedPowers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)

/-- A scalar comparison tested only on the component prescribed by `s`. -/
def TraceAt (s : A (B.P x).I) (z : (B.packet x).Support → ℂ) : Prop :=
  ∀ h, B.S.Support (B.P x) s h →
    (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ∑ j, B.sign x j (B.P x).sArthur *
        (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h) =
      B.S.distribution (B.P x) (B.packet x) s h

/-- A family of tests on the inducing group for the actual and reference operators
raised to `n`. The nonzero common factor can depend on the power and component. -/
def Test {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
    {V : (B.packet x).Support → Type a} [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
    (π : ∀ c, Representation ℂ M (V c)) (hd : ∀ c, IsAdmissible (π c)) {θ : M ≃* M}
    (E F : ∀ c, Extension θ (π c)) (s : A (B.P x).I) (n : ℕ) : Prop :=
  ∃ (f : SchwartzBruhat (B.group x).X → SchwartzBruhat M) (b : ℂ), b ≠ 0 ∧
    ∀ h, B.S.Support (B.P x) s h →
      (∀ c, twistedDistribution μ (π c) (hd c) ((F c).toLinearMap ^ n) (f h) =
        b * (B.group x).theta c.val h) ∧
      (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * ∑ j, B.sign x j (B.P x).sArthur *
        twistedDistribution μ (π ((B.packet x).toSupport j)) (hd _)
          ((E ((B.packet x).toSupport j)).toLinearMap ^ n) (f h) =
        b * B.S.distribution (B.P x) (B.packet x) s h

end SupportedPowers
open SupportedPowers

/-- No compatibility between the actual operators at determinant partners is required.
The optional equality of positive powers is an equality of operators on one space. -/
def SupportedPowersStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) (s : A (B.P x).I),
    (B.P x).sArthur = 0 → B.S.ReferenceComponents (B.packet x) →
    (∀ z : (B.packet x).Support → ℂ, TraceAt B x s z →
      (B.C.kind (B.P x).group = .evenO →
        (∀ c, ‖z c‖ ≤ 1) ∨ TraceAt B x 0 (fun c => z c ^ 2)) →
      ∀ k, (∀ j, (B.packet x).toSupport j = (B.packet x).toSupport k →
        B.sign x j s = B.sign x k s) → z ((B.packet x).toSupport k) = B.sign x k s) ∧
    (∀ {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
      [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [μ.IsHaarMeasure]
      {V : (B.packet x).Support → Type a} [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
      (π : ∀ c, Representation ℂ M (V c)) (hd : ∀ c, IsAdmissible (π c)),
      (∀ c, (π c).IsIrreducible) → ∀ {θ : M ≃* M} (E F : ∀ c, Extension θ (π c)),
      Test B x μ π hd E F s 1 → (B.C.kind (B.P x).group = .evenO →
        (∀ c, ∃ n : ℕ, 0 < n ∧ (E c).toLinearMap ^ n = (F c).toLinearMap ^ n) ∨
          Test B x μ π hd E F 0 2) →
      ∀ k, (∀ j, (B.packet x).toSupport j = (B.packet x).toSupport k →
        B.sign x j s = B.sign x k s) →
        (E ((B.packet x).toSupport k)).toLinearMap =
          B.sign x k s • (F ((B.packet x).toSupport k)).toLinearMap)

end Langlands.Endoscopy.Tempered
