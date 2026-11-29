import Langlands.Representation.Exponents.LeviJacquetCuspidalConstituentReduction
import Langlands.Representation.Exponents.LeviCuspidalEmbeddingStatement
import Langlands.Representation.Exponents.LeviParabolicFunctorsExactProof
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Filtration.SubquotientAlgebraProof
import Langlands.GroupScheme.ConjugacyComposition

/-! # Common irreducible constituents recover associated cuspidal data -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

/-- The common-constituent to association direction of the exact represented
VI.5.4 theorem, with its original independent universes and actual data. -/
def LeviCommonConstituentAssociationStatement : Prop :=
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
        (∃ π₀ : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
          π₀.IsIrreducible ∧
          SmoothRep.IsSubquotient π₀ ((leviInductionFunctor p l r hp hr hl hmul).obj ρ) ∧
          SmoothRep.IsSubquotient π₀ ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ')) →
        ∃ (g : rationalPoints G) (φ : M ≅ M'),
          φ.hom ≫ l' ≫ p' = l ≫ p ≫ (G.innerIso g).hom ∧
          ∃ T : ρ ≃ₗ[ℂ] ρ', ∀ (m : rationalPoints M) (x : ρ),
            T (ρ.representation m x) =
              ρ'.representation (rationalPoints.map φ.hom m) (T x)

/-- The exact common-constituent implication follows from the full geometric
lemma, VI.5.2 and represented VI.2.1. Jacquet exactness is imported as a proof. -/
theorem leviCommonConstituentAssociation_of_geometricLemma
    (hgeom : RepresentedGeometricLemmaStatement.{u, v})
    (hind : LeviInductionNoSupercuspidalSubquotientStatement.{u, v})
    (hembed : LeviCuspidalEmbeddingStatement.{u, max u v}) :
    LeviCommonConstituentAssociationStatement.{u, v} := by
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
  intro ρ ρ' hρ hρsc hρ' hρ'sc ⟨π₀, hπ₀, hπ₀P, hπ₀P'⟩
  obtain ⟨Q, L, U, q, lQ, rQ, hq, hlQ, hrQ, hmulQ, hJnonzero, hJsc,
      σ, hσ, hσsc, ⟨t, ht⟩, f, hf⟩ := hembed k G hG π₀ hπ₀
  have := hlQ.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints L) := leviPointTopology lQ hlQ
  have := leviPoints_locallyCompactSpace q lQ hq hlQ
  have := leviPoints_nonarchimedeanGroup q lQ hq hlQ
  let J := leviJacquetFunctor.{u, max u v} q lQ rQ hq hrQ hlQ hmulQ
  have hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J := by
    intro A B C a b ha hb hab
    have hx := (leviParabolicFunctorsExact.{u, max u v}
      k G hG Q L U q lQ rQ hq hlQ hrQ hmulQ).2 a b ⟨ha, hb, hab⟩
    exact ⟨hx.1, hx.2.2, hx.2.1⟩
  have hσJ : SmoothRep.IsSubquotient σ (J.obj π₀) :=
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom t, ht⟩
  have hσP : SmoothRep.IsSubquotient σ
      (J.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)) :=
    smoothSubquotientTransitivity ℂ (rationalPoints L) _ _ _ hσJ
      (ExactSmoothTransport.map_isSubquotient J hJ hπ₀P)
  have hσP' : SmoothRep.IsSubquotient σ
      (J.obj ((leviInductionFunctor p' l' r' hp' hr' hl' hmul').obj ρ')) :=
    smoothSubquotientTransitivity ℂ (rationalPoints L) _ _ _ hσJ
      (ExactSmoothTransport.map_isSubquotient J hJ hπ₀P')
  have hExtract := leviJacquetCuspidalConstituentAssociation_of_geometricLemma hgeom hind
  obtain ⟨g, φ, hφ, T, hT⟩ := hExtract k G hG P M N Q L U
    p l r hp hl hr hmul q lQ rQ hq hlQ hrQ hmulQ ρ σ hρ hρsc hσ hσsc hσP
  obtain ⟨g', ψ, hψ, S, hS⟩ := hExtract k G hG P' M' N' Q L U
    p' l' r' hp' hl' hr' hmul' q lQ rQ hq hlQ hrQ hmulQ ρ' σ hρ' hρ'sc hσ hσsc hσP'
  refine ⟨g'⁻¹ * g, φ ≪≫ ψ.symm, ?_, T.trans S.symm, ?_⟩
  · simpa only [Category.assoc] using
      (comp_innerIso_hom_of_common_target
        (i := l ≫ p) (i' := l' ≫ p') (j := lQ ≫ q)
        (g := g) (h := g') (φ := φ) (ψ := ψ) hφ.symm hψ.symm).symm
  · intro a x
    have hpoints : rationalPoints.map ψ.hom
        (rationalPoints.map (φ ≪≫ ψ.symm).hom a) = rationalPoints.map φ.hom a := by
      rw [Iso.trans_hom, Iso.symm_hom, ← pointMap_comp_apply,
        Category.assoc, Iso.inv_hom_id, Category.comp_id]
    apply S.injective
    change S (S.symm (T (ρ.representation a x))) =
      S (ρ'.representation (rationalPoints.map (φ ≪≫ ψ.symm).hom a) (S.symm (T x)))
    rw [S.apply_symm_apply, hT, hS, S.apply_symm_apply, hpoints]

end Langlands.Aubert.General.RepresentedParabolic
