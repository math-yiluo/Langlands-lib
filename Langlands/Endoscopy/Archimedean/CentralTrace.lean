import Langlands.Endoscopy.Archimedean.CentralTests
import Langlands.Analysis.Local.QuotientMeasure

/-! # Twisted traces on the auxiliary central quotient -/

noncomputable section
open Langlands.RealReductive Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open MeasureTheory

namespace Langlands.Endoscopy.Archimedean

universe p u v w

variable {G : Type u} [Group G] [TopologicalSpace G] {X : Type v}
    {B : TwistedSpace G X} {ω : G →* ℂ} (π : OmegaRepresentation.{u,v,w} B ω)

/-- The central character of the underlying ordinary action on `C`. -/
def OmegaRepresentation.CentralAction (C : Subgroup G) (χ : C →* ℂ) : Prop :=
  ∀ (c : C) x, π.ordinary.action c.val x = χ c • x

/-- Weak integration on `C \ G` against the test in the chart `δ`.
Each matrix coefficient of the integrand must descend to the quotient. -/
def OmegaRepresentation.HasCentralTrace (δ : X) (C : Subgroup G)
    [MeasurableSpace (LeftQuotient C)] (ν : Measure (LeftQuotient C))
    (F : X → ℂ) (z : ℂ) : Prop :=
  ∃ T : π.ordinary.Space →L[ℂ] π.ordinary.Space,
    IsTraceClass T ∧ operatorTrace T = z ∧ ∀ x y : π.ordinary.Space,
      ∃ a : LeftQuotient C → ℂ,
        (∀ g : G, a (Quotient.mk _ g) =
          F (B.left g δ) * inner ℂ y (π.ordinary.action g (π.op δ x))) ∧
        Integrable a ν ∧ inner ℂ y (T x) = ∫ q, a q ∂ν

namespace CompactTransfer

/-- A quotient measure exists. For every compatible choice, central
averaging carries the full trace graph to the auxiliary trace graph,
and nonzero auxiliary traces detect an allowed compact type. -/
def CentralTraceStatement : Prop :=
  ∀ {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (R : RealReductiveGroup 𝔸 G)
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
    (δ : X) (C : Subgroup G) [MeasurableSpace C] [BorelSpace C]
    [MeasurableSpace (LeftQuotient C)] [BorelSpace (LeftQuotient C)]
    (dg : Measure G) [dg.IsHaarMeasure] (dc : Measure C)
    [dc.IsHaarMeasure] [dc.IsMulRightInvariant] (χ : C →* ℂ),
    C ≤ Subgroup.center G → IsClosed (C : Set G) → Continuous χ →
    let A := Tests.smooth R B hB δ
    let D := Tests.central R B δ C χ hB
    CompatibleMeasureExists C dg dc ∧
    ∀ (ν : Measure (LeftQuotient C)), IsCompatible C dg dc ν →
      ∀ (ω : G →* ℂ) (π : OmegaRepresentation.{u,v,w} B ω), π.CentralAction C χ →
      (∀ (f : A.test) (F : D.test),
        (∀ x, F.val x = ∫ c : C, χ c * f.val (B.left c.val x) ∂dc) →
        ∀ z, π.HasTrace δ dg f.val z ↔ π.HasCentralTrace δ C ν F.val z) ∧
      (∀ (Ω : Set D.Types) (F : D.test) (z : ℂ),
        F.val ∈ typeSum D.left Ω → π.HasCentralTrace δ C ν F.val z → z ≠ 0 →
        ∃ τ ∈ Ω, Occurs (A := D) τ (compactAction (A := D) π))

end CompactTransfer
end Langlands.Endoscopy.Archimedean
