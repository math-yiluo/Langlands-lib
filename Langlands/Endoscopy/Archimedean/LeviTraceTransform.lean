import Langlands.Endoscopy.Archimedean.LeviInducedCharacter

/-! # Entire continuation of the trace transform for one twisted Levi -/

noncomputable section
open MeasureTheory Langlands.RealReductive
open scoped NNReal

namespace Langlands.Endoscopy.Archimedean

open CompactTransfer

universe u v w d k y

/-- Values of the parabolically induced traces at all imaginary translates
of the chosen elliptic models, in the normalization of the given measure. -/
def LeviSection.TraceValues {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    {R : RealReductiveGroup 𝔸 G} {ω : G →* ℂ} {J : Type k}
    (S : LeviSection.{u,w,d,k,y} R ω J) {X : Type v} (B : TwistedSpace G X) (ι : S.Y → X)
    (μ : Measure G) {n : ℕ} (H : Height S.twist n)
    (M : ∀ j, EllipticRealization S.P₀ S.θ (S.sectionData.rep j).val)
    (f : OmegaRepresentation.tests R B) (F : J → PW.Parameter n → ℂ) : Prop :=
  ∀ j (t : PW.imaginary n) D, S.IsInducedCharacter B ι μ H (M j) t D → F j t = D f

/-- The axis criterion gives precisely existence of the unique linear transform
on this Levi. The finite support bound holds for any entire continuations. -/
def LeviTraceTransformStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
      (δ : X) (ω : G →* ℂ), UnitaryCharacter ω →
    ∀ {J : Type k} (S : LeviSection.{u,w,d,k,y} R ω J) (ι : S.Y → X),
      IsTwistedParabolic S.P B S.twist ι → S.P.leviGroup.IsInnerType →
    ∀ {n : ℕ} (H : Height S.twist n) [m : MeasurableSpace G] [b : BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure]
      (M : ∀ j, EllipticRealization S.P₀ S.θ (S.sectionData.rep j).val)
      (size : EllipticZero.{u,y,w,d} S.P₀ S.twist (ω.comp S.P.leviSubgroup.subtype) → ℝ≥0),
      let P := S.sectionData.data size n
      let V := S.TraceValues B ι μ H M
      let A := Tests.smooth R B hB δ
      ((∀ f, ∃ (r : PW.Radius) (F : P.Family), P.OnAxis r F ∧ V f F) ↔
        ∃! Φ : OmegaRepresentation.tests R B →ₗ[ℂ] P.Space, ∀ f, V f (P.read (Φ f))) ∧
      ∀ Ω : Finset A.Types, ∃ U : Finset J, ∀ f : OmegaRepresentation.tests R B,
        f.val ∈ typeSum A.left ↑Ω → ∀ F : P.Family, (∀ j, Differentiable ℂ (F j)) → V f F →
          ∀ j, j ∉ U → F j = 0

end Langlands.Endoscopy.Archimedean
