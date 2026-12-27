import Langlands.Endoscopy.Archimedean.LeviLevels

/-! # From matching one level on the left to two-sided compact type control -/

noncomputable section
open MeasureTheory Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean

open CompactTransfer PW.Levi PW.Levi.Characters

universe u v w d k y l x i b c z r

/-- On a fixed level, match the imaginary evaluations in the inducing basis
by one smooth test with the prescribed bound on its left types. -/
def MatchesLevels (A : Tests.{u,v}) (E : TypeExhaustion A)
    {L : Type l} {U : Type x} (C : L → Characters.{x,i,b,c,z} U)
    {J : L → Type k} (D : ∀ a, (C a).blocks.Coordinates (J a)) (s : ∀ a, J a → ℕ)
    (Φ : A.test →ₗ[ℂ] Families (data C)) : Prop :=
  ∀ (n : ℕ) (f : A.test), ∃ g : A.test, g.val ∈ A.leftPart (E.types n) ∧
    ∀ a j, s a j = n → ∀ t : PW.imaginary (C a).blocks.dim,
      traceAt C Φ a ((D a).basis j) t.val g = traceAt C Φ a ((D a).basis j) t.val f

/-- Compact type comparison for the ambient spectral labels of finitely many
Levi sections, assuming one-sided matching on each new occurrence level. -/
def LeviInterpolationStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [m : MeasurableSpace G] [bG : BorelSpace G] (R : RealReductiveGroup 𝔸 G), R.IsInnerType →
    ∀ {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X) (hB : B.IsTopological)
      (δ : X) (ω : G →* ℂ), UnitaryCharacter ω →
    ∀ {L : Type l} [Finite L] {U : Type x} (C : L → Characters.{x,i,b,c,z} U)
      {J : L → Type k} (D : ∀ a, (C a).blocks.Coordinates (J a))
      (S : ∀ a, LeviSection.{u,w,d,k,y} R ω (J a)),
    let A := Tests.smooth R B hB δ
    ∀ (E : TypeExhaustion A) (s : ∀ a, J a → ℕ), (∀ a, (S a).HasLevels hB δ E (s a)) →
    (∀ a x, {ξ | (C a).ambient ξ = x}.Finite) →
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (Φ : A.test →ₗ[ℂ] Families (data C)),
      (∀ a j (t : PW.imaginary (C a).blocks.dim), traceAt C Φ a ((D a).basis j) t.val ∈
        Submodule.span ℂ {f | ∃ M ∈ (S a).models hB δ j,
          @IsTraceOf.{u,v,r,max u w} A m bG δ μ ω M f}) →
      MatchesLevels A E C D s Φ →
      let I := inducing C D s Φ
      letI : PartialOrder I.Label := (inferInstance : PartialOrder ℕ)
      let T := spectrum (data C) (types C) Φ
      (∃ P : Interpolation A I, P.lowest = E.types) ∧
      Nonempty (SupportLink I T) ∧ T.TypeComparison A.bounded

end Langlands.Endoscopy.Archimedean
