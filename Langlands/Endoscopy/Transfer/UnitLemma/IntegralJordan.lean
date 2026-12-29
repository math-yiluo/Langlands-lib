import Langlands.Endoscopy.Transfer.UnitLemma.Datum
import Langlands.Endoscopy.Weighted.FinitePinnedChart
import Langlands.Endoscopy.Weighted.PinnedModel
import Langlands.Endoscopy.Weighted.JordanLogarithm

/-! # Integral representatives and Jordan factors in a corrected source chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory ValuativeRel
open scoped CategoryTheory.MonObj SemidirectProduct
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
open Langlands.AlgebraicGeometry.PointTopology SimultaneousTransfer Spherical Weighted
open scoped SimultaneousTransfer.PointInstances
universe u

/-- Produce the topological realization and geometric inputs of twisted
descent for the unit, using a finite field of definition of the correction. -/
def IntegralJordanStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} (D : Source α) (U : SourceLevel D) (M : SourceHyperspecial U),
    WaldspurgerGroupBound F G →
    ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
      [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [(valuation F).HasExtension (valuation E)] [IsModuleTopology F E]
      (τ : Aut G) (t : rationalPoints (baseChanged F E G)),
      Nonempty (M.model.Iso M.model τ.asIso) →
      t ∈ (M.model.baseChange ↥𝒪[E] E).integralPoints →
      (GroupScheme.baseChange (Spec.algebraMap F E)).mapIso τ.asIso =
        (GroupScheme.baseChange (Spec.algebraMap F E)).mapIso α ≪≫
          (baseChanged F E G).innerIso t →
      ∀ a b : ℕ, 0 < a → (residueChar F).Coprime a → τ ^ a = 1 →
      0 < b → (residueChar F).Coprime b →
      (∀ σ : E ≃ₐ[F] E, (rationalConjugate F E G σ t * t⁻¹) ^ b = 1) →
      letI : IsAffine (baseChanged F E G).X.left := isAffine_of_isAffineHom (baseChanged F E G).X.hom
      letI : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
        rationalPointTopology E (baseChanged F E G).X
      letI : TopologicalSpace (Subgroup.zpowers τ) := ⊥
      let φ := chartAction E τ
      let A := rationalPoints (baseChanged F E G) ⋊[φ] Subgroup.zpowers τ
      let B := rationalTwist α
      let i := chartInclusion E G φ
      let j := twistedChart E G φ B 1 t (chartGenerator τ)
      let R := IsTwistedJordan (residueChar F) B j
      IsTopologicalGroup A ∧ T2Space A ∧ TwistedRealization B i j ∧
      (∀ p : Regular α, sourceOrbital D p (U.test 1) ≠ 0 →
        B.centralizer p.val ≤ D.ω.ker ∧ ∃ x, B.conj x p.val ∈ U.K) ∧
      ∀ δ ∈ U.K, IsCompactElement (j δ) ∧
        ∃ ξ g, R δ ξ g ∧ ξ ∈ U.K ∧ g ∈ U.K ∧
          (∀ ξ' g', R δ ξ' g' → ξ = ξ' ∧ g = g') ∧
          (∀ x, R (B.conj x δ) (B.conj x ξ) (x⁻¹ * g * x)) ∧
          (∀ x, x ∈ B.centralizer δ ↔ x ∈ B.centralizer ξ ∧ Commute x g) ∧
          (∀ m : ℕ, j ξ ^ m = 1 → (Aut.of (adjointAt α ξ)) ^ m = 1) ∧
          (∃ e : M.model.Hom M.model (adjointAt α ξ).hom, IsIso e.hom) ∧
          ∃ (C : GroupScheme (Spec (CommRingCat.of F))) (k : C ⟶ G),
            IsConnectedFixed (Aut.of (adjointAt α ξ)) k

end Langlands.Endoscopy.Transfer.UnitLemma
