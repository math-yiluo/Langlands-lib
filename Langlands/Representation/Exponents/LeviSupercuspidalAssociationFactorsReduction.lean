import Langlands.Representation.Exponents.LeviInductionConjugation
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationReduction
import Langlands.Representation.Filtration.JordanHolderTransportProof
import Langlands.Representation.LanglandsClassification.RegularOppositeLanglandsHead

/-! # Associated cuspidal data: reduction of equal Jordan–Hölder factors to one Levi -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- Two actual rational parabolics `P = MN` and `P' = MN'` with the same Levi embedding
`M → G` induce, from an irreducible supercuspidal representation of `M(k)`,
representations with the same Jordan–Hölder factors with multiplicities. This is the
case `M' = M`, `ρ' = ρ` of Renard VI.5.4, (i) ⇒ (iii). -/
def LeviSupercuspidalSameLeviFactorsStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [T2Space k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G),
    haveI := hG.isAffineHom
    letI : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
    ∀ [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
      (P M N P' N' : GroupScheme (Spec (CommRingCat.of k)))
      (p : P ⟶ G) (l : M ⟶ P) (r : N ⟶ P)
      (hp : IsParabolicSubgroup p) (hl : IsRationalLeviSubgroup l)
      (hr : LeviSubgroup.IsGeometricUnipotentRadical r)
      (hmul : IsIso (subgroupMultiplication l r))
      (p' : P' ⟶ G) (l' : M ⟶ P') (r' : N' ⟶ P')
      (hp' : IsParabolicSubgroup p') (hl' : IsRationalLeviSubgroup l')
      (hr' : LeviSubgroup.IsGeometricUnipotentRadical r')
      (hmul' : IsIso (subgroupMultiplication l' r')),
      l' ≫ p' = l ≫ p →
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
        HaveSameJordanHolderFactors
          (SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ))
          (SmoothRep.toRep.obj ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ))

/-- The implication (i) ⇒ (iii) of Renard VI.5.4 follows from its same-Levi case.
Conjugating `P'` by `g⁻¹` and changing its Levi source by the association isomorphism
`φ` gives a parabolic with the Levi embedding of `P`; induction is unchanged up to
isomorphism (`leviInductionConjugateIso`), and the association equivalence identifies
the inducing representations. -/
theorem leviSupercuspidalAssociationFactors_of_sameLevi
    (h : LeviSupercuspidalSameLeviFactorsStatement.{u, v}) :
    LeviSupercuspidalAssociationFactorsStatement.{u, v} := by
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
  intro ρ ρ' hρ hρsc _ _ ⟨g, φ, hφ, T, hT⟩
  have hp'' := hp'.comp_iso (G.innerIso g⁻¹)
  have hl'' := hl'.iso_comp φ
  have hmul'' := isIso_subgroupMultiplication_iso_comp φ (l := l') (r := r') hmul'
  have hlev : (φ.hom ≫ l') ≫ (p' ≫ (G.innerIso g⁻¹).hom) = l ≫ p := by
    calc (φ.hom ≫ l') ≫ (p' ≫ (G.innerIso g⁻¹).hom)
        = (φ.hom ≫ l' ≫ p') ≫ (G.innerIso g⁻¹).hom := by simp only [Category.assoc]
      _ = (l ≫ p ≫ (G.innerIso g).hom) ≫ (G.innerIso g⁻¹).hom := by rw [hφ]
      _ = l ≫ p := by
        simp only [Category.assoc, ← innerIso_mul_hom, inv_mul_cancel, innerIso_one_hom,
          Category.comp_id]
  have hJH := h k G hG P M N P' N' p l r hp hl hr hmul (p' ≫ (G.innerIso g⁻¹).hom)
    (φ.hom ≫ l') r' hp'' hl'' hr' hmul'' hlev ρ hρ hρsc
  let E1 := leviInductionConjugateIso p' l' r' hp' hl' hr' hmul' g⁻¹ φ ρ'
  let E2 : Representation.Equiv ρ.representation
      (SmoothRep.pullback (ambientIsoPointsEquiv φ) ρ').representation :=
    Representation.Equiv.mk T (fun m => by
      ext x
      exact hT m x)
  let E3 := leviInductionEquivOfEquiv (p' ≫ (G.innerIso g⁻¹).hom) (φ.hom ≫ l') r' hp'' hl''
    hr' hmul'' ρ (SmoothRep.pullback (ambientIsoPointsEquiv φ) ρ') E2
  exact haveSameJordanHolderFactors_transport hJH (Representation.Equiv.refl _)
    (E3.trans (SmoothRep.equivOfIso E1.symm))

end Langlands.Aubert.General.RepresentedParabolic
