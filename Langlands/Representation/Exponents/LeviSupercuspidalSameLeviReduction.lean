import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationStatement
import Langlands.Representation.Exponents.LeviSupercuspidalInductionSameLeviStatement

/-! # Same-Levi comparison from the represented association theorem

This is the implication to points (i) and (ii) of Renard VI.5.4 Corollary.
The full association theorem remains an explicit hypothesis.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- The represented association theorem implies Jordan–Hölder comparison
and a nonzero intertwiner for every two parabolics with the same Levi
embedding and the same irreducible supercuspidal inducing representation. -/
def LeviSupercuspidalSameLeviComparisonFromAssociationStatement : Prop :=
  LeviSupercuspidalInductionAssociationStatement.{u, v} →
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r)),
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      ∀ ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M),
        ρ.IsIrreducible →
        (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
          (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
        ∀ (Q U : GroupScheme (Spec (CommRingCat.of k)))
          (q : Q ⟶ G) (lQ : M ⟶ Q) (rQ : U ⟶ Q)
          (hq : IsParabolicSubgroup q) (hlQ : IsRationalLeviSubgroup lQ)
          (hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ)
          (hmulQ : IsIso (subgroupMultiplication lQ rQ)),
          lQ ≫ q = l ≫ p →
            HaveSameJordanHolderFactors
              (SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ))
              (SmoothRep.toRep.obj ((leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ)) ∧
            ∃ (f : (leviInductionFunctor p l r hp hr hl hmul).obj ρ ⟶
                (leviInductionFunctor q lQ rQ hq hrQ hlQ hmulQ).obj ρ)
              (x : (leviInductionFunctor p l r hp hr hl hmul).obj ρ),
              SmoothRep.hom f x ≠ 0

/-- The trivial association, with identity ambient point, identity Levi
isomorphism and identity linear equivalence, proves the stated implication. -/
theorem leviSupercuspidalSameLeviComparisonFromAssociation :
    LeviSupercuspidalSameLeviComparisonFromAssociationStatement.{u, v} := by
  intro hAssociation k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N p l r hp hl hr hmul
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
  have : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
  intro ρ hρ hcusp Q U q lQ rQ hq hlQ hrQ hmulQ heq
  have h := hAssociation k G hG P M N Q M U p l r hp hl hr hmul
    q lQ rQ hq hlQ hrQ hmulQ ρ ρ hρ hcusp hρ hcusp
  have hAssociated :
      ∃ (g : rationalPoints G) (φ : M ≅ M),
        φ.hom ≫ lQ ≫ q = l ≫ p ≫ (G.innerIso g).hom ∧
        ∃ T : ρ ≃ₗ[ℂ] ρ, ∀ (m : rationalPoints M) (x : ρ),
          T (ρ.representation m x) =
            ρ.representation (rationalPoints.map φ.hom m) (T x) := by
    refine ⟨1, Iso.refl M, ?_, LinearEquiv.refl ℂ ρ, ?_⟩
    · simpa only [Iso.refl_hom, Category.id_comp, innerIso_one_hom,
        Category.comp_id] using heq
    · intro m x
      simp [rationalPoints.map]
  exact ⟨(h.2.out 1 3).mp hAssociated, (h.2.out 1 2).mp hAssociated⟩

end Langlands.Aubert.General.RepresentedParabolic
