import Langlands.Stabilization.Local.WeightedPadic.TwistedInduction

/-! # A common central level for imaginary twists of parabolic induction -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

universe u v

/-- The compact picture action is independent of the twist on any compact
open overgroup of the chart subgroup. A single compact open subgroup of the
centre acts trivially on the entire family. -/
def InductionLevelStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
    (R : ∀ t, sections L e τ 0 ≃ₗ[ℂ] sections L e τ t)
    (P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0)),
    SameRestriction L e τ R → Induces L e τ R P →
    (∀ C : OpenSubgroup (rationalPoints X.G), IsCompact (C : Set (rationalPoints X.G)) →
      L.L.chart.K ≤ C.toSubgroup → ∀ x ∈ C, ∀ t, P.ρ t x = P.ρ 0 x) ∧
    ∃ Z : OpenSubgroup (Subgroup.center (rationalPoints X.G)),
      IsCompact (Z : Set (Subgroup.center (rationalPoints X.G))) ∧
      ∀ z ∈ Z, ∀ t v, P.ρ t z.val v = v

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InductionLevelStatement
