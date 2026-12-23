import Langlands.Endoscopy.Archimedean.CentralTrace
import Langlands.Endoscopy.Archimedean.FiniteTypeTransfer

/-! # Spectral projection of auxiliary stable classes -/

noncomputable section
open Langlands.RealReductive Langlands.QuotientIntegration MeasureTheory

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open PW.Levi.Characters
open scoped Classical

universe p u v w x l i b c z r a e j k

/-- Stable coordinates given by central quotient traces inherit type control
from the full group. A finite cut has a uniform compact bound even when the
original class has unrestricted support. -/
def StableCentralTypesStatement : Prop :=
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
    ∀ (ν : Measure (LeftQuotient C)), IsCompatible C dg dc ν →
    ∀ (ω : G →* ℂ),
    let A := Tests.smooth R B hB δ
    let D := Tests.central R B δ C χ hB
    (∀ (π : OmegaRepresentation.{u,v,w} B ω), π.CentralAction C χ →
      ∀ t : A.test →ₗ[ℂ] ℂ, (∀ f, π.HasTrace δ dg f.val (t f)) →
      ∃! L : D.test →ₗ[ℂ] ℂ, ∀ F, π.HasCentralTrace δ C ν F.val (L F)) ∧
    ∀ {J : Type x} (M : TraceModel.{u,v,x,l,i,b,c,z,r,a,e} A J)
      (N : Submodule ℂ D.test),
      let E : Target := { toTests := D, ker := N }
      ∀ (S : Spectrum.{j,k} E.Stable) (q : S.Label → J),
        (∀ m, {n | q n = m}.Finite) →
        (∀ y, (fun F : D.test => S.transform (N.mkQ F) y) ∈
          Submodule.span ℂ {L : D.test → ℂ | ∃ (π : OmegaRepresentation.{u,v,w} B ω)
            (t : A.test → ℂ), π.CentralAction C χ ∧ t ∈ eigenSpan M.C M.Φ (q (S.label y)) ∧
            (∀ f, π.HasTrace δ dg f.val (t f)) ∧ (∀ F, π.HasCentralTrace δ C ν F.val (L F))}) →
        S.TypeComparison E.Image ∧
        ∀ s : Finset J, ∃ Ω : Finset D.Types, ∀ u : E.Stable, ∃ F : D.test,
          D.bounded Ω F ∧ ∀ y, S.transform (N.mkQ F) y =
            if q (S.label y) ∈ s then S.transform u y else 0

end Langlands.Endoscopy.Archimedean.CompactTransfer
