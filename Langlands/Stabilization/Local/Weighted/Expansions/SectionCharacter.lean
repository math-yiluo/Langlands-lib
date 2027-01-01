import Langlands.Stabilization.Local.WeightedPadic.StandardIntertwining
import Langlands.Stabilization.Local.WeightedPadic.TemperedOmegaTwist

/-! # Smooth characters and compact pictures of rational twisted induction -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral WeightedPadic
open scoped CategoryTheory.MonObj Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

set_option maxHeartbeats 1800000 in
/-- Transport of sections, fixed blocks, translations and twisted origins by
multiplication by an ambient character, as in MW III.2.6. -/
def SectionCharacterStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} (L : SourceLevi X M)
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ) (τ : TemperedOmega.{u} M)
    (χ : rationalPoints X.G →* ℂˣ) (ψ : rationalPoints M.G →* ℂˣ)
    (ho : IsOpen (ψ.ker : Set (rationalPoints M.G))) (hu : ∀ m, ‖(ψ m : ℂ)‖ = 1)
    (ha : ∀ m, ψ (rationalPoints.mapEquiv M.α m) = ψ m),
    IsOpen (χ.ker : Set (rationalPoints X.G)) → (∀ m, χ (L.L.chart.i m) = ψ m) →
    (∀ a ∈ L.L.chart.U, χ a = 1) →
    let σ := τ.unitaryTwist ψ ho hu ha
    ∃ U : sections L e τ 0 ≃ₗ[ℂ] sections L e σ 0,
      (∀ f x, (U f).val x = (χ x : ℂ) • f.val x) ∧
      (∀ {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
        (N : OpenSubgroup (rationalPoints X.G)) (i : H →ₗ[ℂ] sections L e τ 0),
        N.toSubgroup ≤ χ.ker → FixedBlock L e τ N i →
        FixedBlock L e σ N (U.toLinearMap.comp i)) ∧
      ∀ (R : ∀ t, sections L e τ 0 ≃ₗ[ℂ] sections L e τ t)
        (S : ∀ t, sections L e σ 0 ≃ₗ[ℂ] sections L e σ t),
      SameRestriction L e τ R → SameRestriction L e σ S →
      (∀ t f x, (S t (U f)).val x = (χ x : ℂ) • (R t f).val x) ∧
      ∀ (P : InducedAction Λ (rationalPoints X.G) (sections L e τ 0))
        (Q : InducedAction Λ (rationalPoints X.G) (sections L e σ 0)),
      Induces L e τ R P → Induces L e σ S Q →
      (∀ t g f, Q.ρ t g (U f) = (χ g : ℂ) • U (P.ρ t g f)) ∧
      (χ (L.L.chart.j 1) = 1 → (∀ x, χ (rationalPoints.mapEquiv X.α x) = χ x) →
        ∀ t f, Q.origin t (U f) = U (P.origin t f))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.SectionCharacterStatement
