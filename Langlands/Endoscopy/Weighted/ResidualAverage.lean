import Langlands.Endoscopy.Weighted.CentralProjection.LieFactors

/-! # Compact averaging of a finite grade test in a weighted Lie integral -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open MeasureTheory QuotientIntegration MulAction ActionOrbital
open scoped Classical

universe s l g a b i v

/-- Passing from the finite average on a grade to the integral with shifted
Arthur weights. The subgroup `K₀` fixing the vertices on the right need
not be the subgroup `K` acting on the grade. -/
def ResidualAverageStatement : Prop :=
  ∀ {F : Type s} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {L : Type l} [LieRing L] [LieAlgebra F L] [TopologicalSpace L] [T2Space L]
    [LocallyCompactSpace L] {G : Type g} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [SigmaCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    [MulAction G L] [ContinuousSMul G L]
    (x : L), IsClosed (orbit G x) →
    ∀ [MeasurableSpace (LeftQuotient (stabilizer G x))]
      [BorelSpace (LeftQuotient (stabilizer G x))]
      (ν : Measure (LeftQuotient (stabilizer G x))) [IsLocallyFiniteMeasure ν],
      (∀ k : G, MeasurePreserving (rightTranslate (stabilizer G x) k) ν ν) →
    ∀ {I : Type i} [Finite I] {V : Type v} [NormedAddCommGroup V] [NormedSpace ℝ V]
      [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
      (μ : Measure V) [μ.IsAddHaarMeasure] (Y : LeftQuotient (stabilizer G x) → I → V)
      (K₀ : OpenSubgroup G),
      (∀ g, ∀ k ∈ K₀, Y (Quotient.mk _ (g * k)) = Y (Quotient.mk _ g)) →
    ∀ (dg : Measure G) [dg.IsHaarMeasure] (K : OpenSubgroup G), IsCompact (K : Set G) →
    ∀ {A : Type a} [AddCommGroup A] [Finite A] {B : Type b} [Group B] [Fintype B]
      [MulAction B A] (π : K →* B), Function.Surjective π → IsOpen (π.ker : Set K) →
    ∀ (T : AddSubgroup L) (p : T →+ A),
      (∀ z : A, let S := {y : L | ∃ h : y ∈ T, p ⟨y, h⟩ = z}
                IsOpen S ∧ IsCompact S) →
    ∀ (ht : ∀ (k : K) (y : T), k.val • y.val ∈ T),
      (∀ (k : K) (y : T), p ⟨k.val • y.val, ht k y⟩ = π k • p y) →
    ∀ (φ : A → ℂ),
      let rea := fun (ψ : A → ℂ) (y : L) => if h : y ∈ T then ψ (p ⟨y, h⟩) else 0
      let avg := fun z => (Fintype.card B : ℂ)⁻¹ * ∑ b : B, φ (b • z)
      let J := weightedLieIntegral F G x ν μ Y
      let moved := fun k : G => J (fun y => rea φ (k⁻¹ • y))
      let shifted := fun k : G => weightedLieIntegral F G x ν μ
        (Y ∘ rightTranslate (stabilizer G x) k) (rea φ)
      let mass := (dg.real (K : Set G) : ℂ)
      (∀ ψ, Integrable (arthurIntegrand μ Y (orbitFunction G x (rea ψ))) ν) ∧
      (∀ k : G, moved k⁻¹ = shifted k) ∧
      IntegrableOn moved (K : Set G) dg ∧ IntegrableOn shifted (K : Set G) dg ∧
      mass⁻¹ * (∫ k in (K : Set G), moved k ∂dg) = J (rea avg) ∧
      mass⁻¹ * (∫ k in (K : Set G), shifted k ∂dg) = J (rea avg)

end Langlands.Endoscopy.Weighted
