import Langlands.Endoscopy.Archimedean.EllipticCompact
import Langlands.Endoscopy.Archimedean.LiftInduction
import Langlands.Endoscopy.Archimedean.TraceOccurrence

/-! # Spectral support of twisted traces in elliptic coordinates -/

noncomputable section
open MeasureTheory Langlands.RealReductive
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean

open CompactTransfer

universe u v w d k r

/-- The compact model of a lifted parameter at a specified induction exponent. -/
def NormalizerLift.inducedCompact {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {R : RealReductiveGroup 𝔸 G} {X : Type v} [TopologicalSpace X]
    {B : TwistedSpace G X} {ω : G →* ℂ} (p : NormalizerLift.{u,v,w} B ω)
    (hB : B.IsTopological) (δ : X) (P : ParabolicPair R) (h : P.leviSubgroup = p.levi)
    (ν : P.ComplexDual) : CompactModel (Tests.smooth R B hB δ) where
  space := (p.inducedRep P h ν).Space
  action := (p.inducedRep P h ν).toFrechet.linearRepresentation.comp R.maximalCompact.subtype

/-- A finite bound on left compact types imposes a uniform finite bound on
elliptic support. Only the trace expansion on imaginary parameters is needed. -/
def EllipticTraceSupportStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
    (δ : X) (θ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra),
    R.IsInnerType → (∀ Y, B.ad δ (R.exp Y) = R.exp (θ Y)) →
    (∀ Z ∈ R.lieSplitComponent, θ Z ∈ R.lieSplitComponent) →
    (∃ n : ℕ, 0 < n ∧ ∀ z ∈ Subgroup.center G, (B.ad δ)^[n] z = z) →
    ∀ (ω : G →* ℂ), (∀ g, ‖ω g‖ = 1) →
    ∀ {I : Type k} (s : EllipticSection.{u,v,w,d,k} P₀ B ω I),
    let A := Tests.smooth R B hB δ
    ∀ Ω : Finset A.Types, ∃ F : Finset I,
      (∀ i ∉ F, ∀ (P : ParabolicPair R) (h : P.leviSubgroup = (s.rep i).val.levi)
        (ν : P.ComplexDual), ∀ τ ∈ Ω,
          ¬ Occurs (A := A) τ ((s.rep i).val.inducedCompact hB δ P h ν).action) ∧
      ∀ [m : MeasurableSpace G] [b : BorelSpace G] (μ : Measure G) [μ.IsMulLeftInvariant]
        (size : EllipticZero.{u,v,w,d} P₀ B ω → ℝ≥0) (n : ℕ) (Φ : A.test → (s.data size n).Space),
        (∀ i (z : PW.imaginary n), (fun f => (s.data size n).read (Φ f) i z.val) ∈
          Submodule.span ℂ {t | ∃ (P : ParabolicPair R) (h : P.leviSubgroup = (s.rep i).val.levi)
            (ν : P.ComplexDual), @IsTraceOf.{u,v,r,max u w} A m b δ μ ω
              ((s.rep i).val.inducedCompact hB δ P h ν) t}) →
        ∀ f : A.test, f.val ∈ typeSum A.left ↑Ω → ∀ i ∉ F, (s.data size n).read (Φ f) i = 0

end Langlands.Endoscopy.Archimedean
