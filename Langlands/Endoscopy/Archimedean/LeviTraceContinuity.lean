import Langlands.Endoscopy.Archimedean.LeviTraceTransform
import Langlands.Endoscopy.Archimedean.OmegaTraceContinuity
import Langlands.Endoscopy.Archimedean.PaleyWienerContinuity

/-! # Continuity of the Paley–Wiener trace transform for one Levi -/

noncomputable section
open MeasureTheory Langlands.RealReductive TopologicalSpace
open scoped NNReal Topology

namespace Langlands.Endoscopy.Archimedean

open OmegaRepresentation

universe u v w d k y

/-- Continuity on the inductive limit of group tests, with a continuous
factorization through a single exponential type on each compact support. -/
def PW.Data.ContinuousOnTests {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) {J : Type k} (P : PW.Data J)
    (T : GlobalTestFunction R →ₗ[ℂ] P.Space) : Prop :=
  Continuous[chartTopology R, _] T ∧
  ∀ K : Compacts G, ∃ (r : PW.Radius) (L : chartStage R K →ₗ[ℂ] P.Stage r),
    Continuous[(chartUniform R K).toTopologicalSpace, _] L ∧
    ∀ f : chartStage R K, P.incl r (L f) = T f.val

/-- A linear Paley–Wiener continuation of the induced traces is continuous
in group coordinates at every base point. -/
def LeviTraceContinuityStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (_hB : B.IsTopological)
      (ω : G →* ℂ), UnitaryCharacter ω →
    ∀ {J : Type k} (S : LeviSection.{u,w,d,k,y} R ω J) (ι : S.Y → X),
      IsTwistedParabolic S.P B S.twist ι → S.P.leviGroup.IsInnerType →
    ∀ {n : ℕ} (H : Height S.twist n) [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure]
      (M : ∀ j, EllipticRealization S.P₀ S.θ (S.sectionData.rep j).val)
      (size : EllipticZero.{u,y,w,d} S.P₀ S.twist (ω.comp S.P.leviSubgroup.subtype) → ℝ≥0),
      let P := S.sectionData.data size n
      let V := S.TraceValues B ι μ H M
      ∀ Φ : tests R B →ₗ[ℂ] P.Space, (∀ f, V f (P.read (Φ f))) →
        ∀ δ : X, P.ContinuousOnTests R (Φ.comp (fromChart R B δ).toLinearMap)

end Langlands.Endoscopy.Archimedean
