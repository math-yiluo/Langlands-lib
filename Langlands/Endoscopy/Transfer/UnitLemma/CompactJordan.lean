import Langlands.Endoscopy.Weighted.ChartTopology

/-! # Jordan factors over finite extensions and on central translates -/

noncomputable section
open CategoryTheory AlgebraicGeometry ValuativeRel
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme GroupScheme.GaloisPointComparison CharZeroLocalField
open Langlands.AlgebraicGeometry.PointTopology KazhdanPatterson Weighted
universe u

/-- Uniqueness here compares with all decompositions, without a closure condition
on the competing pair. -/
def CompactJordanFactors {H : Type*} [Group H] [TopologicalSpace H] (p : ℕ) (x s v : H) : Prop :=
  IsTopologicalJordanDecomposition p x s v ∧
  s ∈ closure (Subgroup.zpowers x : Set H) ∧ v ∈ closure (Subgroup.zpowers x : Set H) ∧
  ∀ s' v', IsTopologicalJordanDecomposition p x s' v' → s = s' ∧ v = v'

/-- Ordinary Jordan decomposition, scalar extension, geometric conjugation
over a finite extension, and descent for a central prime-to-`p` translate. -/
def CompactJordanStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom],
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    let p := residueChar F
    (∀ x : rationalPoints G, Weighted.IsCompactElement x → ∃ s v, CompactJordanFactors p x s v) ∧
    ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
      [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
      [(valuation F).HasExtension (valuation E)] [IsModuleTopology F E],
      letI : IsAffine (baseChanged F E G).X.left :=
        isAffine_of_isAffineHom (baseChanged F E G).X.hom
      letI : TopologicalSpace (rationalPoints (baseChanged F E G)) :=
        rationalPointTopology E (baseChanged F E G).X
      let i := rationalExtend F E G
      (∀ x, Weighted.IsCompactElement (i x) ↔ Weighted.IsCompactElement x) ∧
      (∀ x s v, IsTopologicalJordanDecomposition p x s v →
        CompactJordanFactors (residueChar E) (i x) (i s) (i v)) ∧
      (∀ x x' y, Weighted.IsCompactElement x → i x' = y * i x * y⁻¹ →
        Weighted.IsCompactElement x' ∧ ∀ s v s' v', IsTopologicalJordanDecomposition p x s v →
          IsTopologicalJordanDecomposition p x' s' v' →
          i s' = y * i s * y⁻¹ ∧ i v' = y * i v * y⁻¹) ∧
      ∀ [IsGalois F E] (z : (E ≃ₐ[F] E) → rationalPoints (baseChanged F E G)),
        (∀ σ, z σ ∈ Subgroup.center _ ∧ ∃ m : ℕ, 0 < m ∧ p.Coprime m ∧ z σ ^ m = 1) →
        ∀ x, Weighted.IsCompactElement x → (∀ σ, rationalConjugate F E G σ x = z σ * x) →
          ∃ s v, CompactJordanFactors p x s (i v) ∧
            (∀ σ, rationalConjugate F E G σ s = z σ * s) ∧ IsTopUnipotent p v

end Langlands.Endoscopy.Transfer.UnitLemma
