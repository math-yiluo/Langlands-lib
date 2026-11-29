import Langlands.Representation.Exponents.LeviSupercuspidalInductionFiniteLengthReduction
import Langlands.Representation.Exponents.LeviAssociationElementary
import Langlands.Representation.Exponents.LeviCommonConstituentAssociationReduction
import Langlands.Representation.Exponents.MaximalLeviReducibilityInductionInputs

/-! # The represented VI.5.4 Theorem from its two association implications -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Renard VI.5.4, Theorem, implication (i) ⇒ (ii) for actual represented
parabolics: associated irreducible supercuspidal cuspidal data give a nonzero
intertwiner `i_P^G ρ → i_{P'}^G ρ'`. The binders and the association condition
are those of `LeviSupercuspidalInductionAssociationStatement`. -/
def LeviSupercuspidalAssociationHomStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N P' M' N' : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r))
      (p' : P' ⟶ G) (l' : M' ⟶ P') (r' : N' ⟶ P')
      (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
      (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
      (hmul' : IsIso (subgroupMultiplication l' r')),
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      haveI := hl'.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M') := leviPointTopology l' hl'
      haveI : LocallyCompactSpace (rationalPoints M') :=
        leviPoints_locallyCompactSpace p' l' hp' hl'
      haveI : NonarchimedeanGroup (rationalPoints M') :=
        leviPoints_nonarchimedeanGroup p' l' hp' hl'
      ∀ (ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M))
        (ρ' : SmoothRep.{0, u, v} ℂ (rationalPoints M')),
        ρ.IsIrreducible →
        (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
          (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
        ρ'.IsIrreducible →
        (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (p₁ : P₁ ⟶ M') (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
          (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ')) →
        (∃ (g : rationalPoints G) (φ : M ≅ M'),
          φ.hom ≫ l' ≫ p' = l ≫ p ≫ (G.innerIso g).hom ∧
          ∃ T : ρ ≃ₗ[ℂ] ρ', ∀ (m : rationalPoints M) (x : ρ),
            T (ρ.representation m x) =
              ρ'.representation (rationalPoints.map φ.hom m) (T x)) →
        ∃ (f : (leviInductionFunctor p l r hp hr hl hmul).obj ρ ⟶
            (leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ')
          (x : (leviInductionFunctor p l r hp hr hl hmul).obj ρ),
          SmoothRep.hom f x ≠ 0

/-- Renard VI.5.4, Theorem, implication (i) ⇒ (iii) for actual represented
parabolics: associated irreducible supercuspidal cuspidal data give inductions with
the same Jordan–Hölder factors with multiplicities. -/
def LeviSupercuspidalAssociationFactorsStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N P' M' N' : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r))
      (p' : P' ⟶ G) (l' : M' ⟶ P') (r' : N' ⟶ P')
      (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
      (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
      (hmul' : IsIso (subgroupMultiplication l' r')),
      haveI := hl.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
      haveI : LocallyCompactSpace (rationalPoints M) := leviPoints_locallyCompactSpace p l hp hl
      haveI : NonarchimedeanGroup (rationalPoints M) := leviPoints_nonarchimedeanGroup p l hp hl
      haveI := hl'.isConnectedReductive.isAffineHom
      letI : TopologicalSpace (rationalPoints M') := leviPointTopology l' hl'
      haveI : LocallyCompactSpace (rationalPoints M') :=
        leviPoints_locallyCompactSpace p' l' hp' hl'
      haveI : NonarchimedeanGroup (rationalPoints M') :=
        leviPoints_nonarchimedeanGroup p' l' hp' hl'
      ∀ (ρ : SmoothRep.{0, u, v} ℂ (rationalPoints M))
        (ρ' : SmoothRep.{0, u, v} ℂ (rationalPoints M')),
        ρ.IsIrreducible →
        (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (p₁ : P₁ ⟶ M) (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
          (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ)) →
        ρ'.IsIrreducible →
        (∀ (P₁ M₁ U₁ : GroupScheme (Spec (CommRingCat.of k)))
          (p₁ : P₁ ⟶ M') (l₁ : M₁ ⟶ P₁) (r₁ : U₁ ⟶ P₁)
          (hp₁ : IsParabolicSubgroup p₁) (hl₁ : IsRationalLeviSubgroup l₁)
          (hr₁ : LeviSubgroup.IsGeometricUnipotentRadical r₁)
          (hmul₁ : IsIso (subgroupMultiplication l₁ r₁)),
          ¬ IsIso p₁ → Subsingleton ((jacquetFunctor p₁ l₁ r₁ hp₁ hr₁ hl₁ hmul₁).obj ρ')) →
        (∃ (g : rationalPoints G) (φ : M ≅ M'),
          φ.hom ≫ l' ≫ p' = l ≫ p ≫ (G.innerIso g).hom ∧
          ∃ T : ρ ≃ₗ[ℂ] ρ', ∀ (m : rationalPoints M) (x : ρ),
            T (ρ.representation m x) =
              ρ'.representation (rationalPoints.map φ.hom m) (T x)) →
        HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ))
          (SmoothRep.toRep.obj ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ'))

/-- An irreducible smooth representation has a nonzero carrier. -/
theorem nontrivial_of_isIrreducible' {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {A : SmoothRep.{0, _, v} ℂ Γ} (hA : A.IsIrreducible) : Nontrivial A :=
  IsSimpleModule.nontrivial (MonoidAlgebra ℂ Γ) A.representation.asModule

/-- The exact represented VI.5.4 Theorem (without its numerical bounds) from the
represented geometric lemma, VI.5.2, VI.2.1 at the induced carrier universe, and the
two implications (i) ⇒ (ii) and (i) ⇒ (iii). Finite length comes from
`leviSupercuspidalInductionFiniteLength_of_geometricLemma`, (iv) ⇒ (i) from
`leviCommonConstituentAssociation_of_geometricLemma`, and the remaining arrows
from `association_tfae_of_implications`. -/
theorem leviSupercuspidalInductionAssociation_of_inputs
    (hgeo : RepresentedGeometricLemmaStatement.{u, v})
    (hind : LeviInductionNoSupercuspidalSubquotientStatement.{u, v})
    (hemb : LeviCuspidalEmbeddingStatement.{u, max u v})
    (hHom : LeviSupercuspidalAssociationHomStatement.{u, v})
    (hFac : LeviSupercuspidalAssociationFactorsStatement.{u, v}) :
    LeviSupercuspidalInductionAssociationStatement.{u, v} := by
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N P' M' N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul'
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  have := hl'.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M') := leviPointTopology l' hl'
  have := leviPoints_locallyCompactSpace p' l' hp' hl'
  have := leviPoints_nonarchimedeanGroup p' l' hp' hl'
  intro ρ ρ' hρ hρsc hρ' hρ'sc
  refine ⟨leviSupercuspidalInductionFiniteLength_of_geometricLemma hgeo hind hemb
    k G hG P M N p l r hp hl hr hmul ρ hρ hρsc, ?_⟩
  have : Nontrivial ρ := nontrivial_of_isIrreducible' hρ
  have : Nontrivial ((leviInductionFunctor p l r hp hr hl hmul).obj ρ) :=
    leviInductionNontrivial k G hG P M N p l r hp hl hr hmul ρ this
  exact association_tfae_of_implications _
    (hHom k G hG P M N P' M' N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul'
      ρ ρ' hρ hρsc hρ' hρ'sc)
    (hFac k G hG P M N P' M' N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul'
      ρ ρ' hρ hρsc hρ' hρ'sc)
    (leviCommonConstituentAssociation_of_geometricLemma hgeo hind hemb
      k G hG P M N P' M' N' p l r hp hl hr hmul p' l' r' hp' hl' hr' hmul'
      ρ ρ' hρ hρsc hρ' hρ'sc)

end Langlands.Aubert.General.RepresentedParabolic
