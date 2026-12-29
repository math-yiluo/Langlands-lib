import Langlands.Endoscopy.Archimedean.EllipticParabolicInduction
import Langlands.Endoscopy.Archimedean.LeviHeightInduction
import Langlands.Endoscopy.Archimedean.LeviSectionTrace

/-! # Distribution characters induced from imaginary translates of elliptic Levi models -/

noncomputable section
open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

open CompactTransfer

universe u v w d k y

/-- Trace of the twisted induction in all charts, with its simultaneous phase law. -/
def IsInducedTrace {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G}
    {X : Type v} {Y : Type y} (P : ParabolicPair R) (B : TwistedSpace G X)
    {C : TwistedSpace P.leviSubgroup Y} (ι : Y → X) (ω : G →* ℂ) (μ : Measure G)
    (σ : OmegaRepresentation.{u,y,w} C (ω.comp P.leviSubgroup.subtype)) (η : P.ComplexDual)
    (D : OmegaRepresentation.tests R B →ₗ[ℂ] ℂ) : Prop :=
  let π := P.normalizedInduction (σ.ordinary.restrictToZeroLevi P) η
  ∀ δ : X, ∃ T : TwistedIntertwiner B ω π δ, IsTwistedInduction P B ι ω σ η T ∧
    ∀ a : Circle, IsTwistedInduction P B ι ω (σ.phase a) η (T.phase a) ∧
      ∀ γ (f : OmegaRepresentation.tests R B), (T.phase a).extend.HasTrace γ μ f.val ((a : ℂ) * D f)

/-- Specialize the trace to an imaginary translate of the elliptic model. -/
def LeviSection.IsInducedCharacter {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {R : RealReductiveGroup 𝔸 G} {ω : G →* ℂ} {J : Type k}
    (S : LeviSection.{u,w,d,k,y} R ω J) {X : Type v} (B : TwistedSpace G X) (ι : S.Y → X)
    (μ : Measure G) {n : ℕ} (H : Height S.twist n) {j : J}
    (M : EllipticRealization S.P₀ S.θ (S.sectionData.rep j).val) (t : PW.imaginary n)
    (D : OmegaRepresentation.tests R B →ₗ[ℂ] ℂ) : Prop :=
  let σ := M.T.extend.modify (H.twist (ω.comp S.P.leviSubgroup.subtype) t)
  let η := M.outerExponent + H.leviShift S.P t
  IsInducedTrace S.P B ι ω μ σ η D

/-- Each row on the imaginary axis is uniquely determined by the induced
traces. Only finitely many rows can contribute on finitely many left types,
uniformly in the elliptic models and the imaginary parameter. -/
def LeviInducedCharacterStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
      (δ : X) (ω : G →* ℂ), UnitaryCharacter ω →
    ∀ {J : Type k} (S : LeviSection.{u,w,d,k,y} R ω J) (ι : S.Y → X),
      IsTwistedParabolic S.P B S.twist ι → S.P.leviGroup.IsInnerType →
    ∀ {n : ℕ} (H : Height S.twist n) [m : MeasurableSpace G] [b : BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure],
      let A := Tests.smooth R B hB δ
      ∀ Ω : Finset A.Types, ∃ F : Finset J, ∀ (j : J)
        (M : EllipticRealization S.P₀ S.θ (S.sectionData.rep j).val) (t : PW.imaginary n),
        ∃ D : OmegaRepresentation.tests R B →ₗ[ℂ] ℂ,
          S.IsInducedCharacter B ι μ H M t D ∧
          (∀ D', S.IsInducedCharacter B ι μ H M t D' → D' = D) ∧
          OmegaRepresentation.IsTestDistribution R B D ∧
          (∃ N ∈ S.models hB δ j, @IsTraceOf.{u,v,max u w,max u w} A m b δ μ ω N D) ∧
          ∀ f : OmegaRepresentation.tests R B, f.val ∈ typeSum A.left ↑Ω → j ∉ F → D f = 0

end Langlands.Endoscopy.Archimedean
