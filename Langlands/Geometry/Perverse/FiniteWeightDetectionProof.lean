import Langlands.Geometry.Perverse.FiniteWeightDetection
import WeilConjectures.WeilSheaf.FiniteLowerStar

/-! # Upper bounds reflected by finite direct image -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

section

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {ι : PadicAlgCl ℓ →+* ℂ}

/-- Exact pullback transports the filtration and preserves punctual purity of its quotients. -/
private lemma pullWeilBound {w : ℝ} {F : WeilSheaf k ℓ Y} (h : F.IsMixedOfWeightsAtMost ι w) :
    ((WeilSheaf.upperStar f).obj F).IsMixedOfWeightsAtMost ι w :=
  h.map (WeilSheaf.upperStar f) fun _ _ hG ↦ hG.upperStar f

private lemma pullComplexBound (K : WeilComplex k ℓ Y) (w : ℝ)
    (h : K.IsMixedOfWeightsAtMost ι w) :
    ((WeilComplex.upperStar f).obj K).IsMixedOfWeightsAtMost ι w :=
  WeilComplex.IsMixedOfWeightsAtMost.map_of_forall_toComplex (WeilComplex.upperStar f)
    (fun _ G hG ↦ ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).2
      (pullWeilBound f hG)).of_iso (WeilComplex.upperStarToComplexIso f G).symm) h

variable [QuasiCompact (Y ↘ Spec (.of k))] [QuasiSeparated (Y ↘ Spec (.of k))] [IsFinite f]
  [hc : QuasiCompact f] [hs : QuasiSeparated f] [ht : LocallyOfFiniteType f]

/-- A zero finite direct image would force every local Frobenius polynomial
on the source to have no roots. -/
private lemma zeroOfFinitePush (F : WeilSheaf k ℓ X) (h : IsZero ((WeilSheaf.lowerStar f).obj F)) :
    IsZero F := by
  by_contra hF
  obtain ⟨x, hx⟩ := F.exists_nontrivial_stalk_of_not_isZero hF
  let y : Y.finitePoints := ⟨f.base x.1, Scheme.Hom.map_mem_finitePoints f x.2⟩
  obtain ⟨s, hs, hp⟩ := F.exists_charpolyRev_stalk_higherLowerShriek_zero f y
  have he : 0 < (X ↘ Spec (.of k)).degreeOver x.1 / (Y ↘ Spec (.of k)).degreeOver y.1 :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Scheme.Hom.degreeOver_ne_zero _ x.2))
      (Scheme.Hom.degreeOver_dvd_of_isOver (k₀ := k) f x.2))
      (Nat.pos_of_ne_zero (Scheme.Hom.degreeOver_ne_zero _ y.2))
  -- The factor indexed by x substitutes T^(deg x / deg y) in the local polynomial.
  obtain ⟨γ, hγ⟩ := Module.End.exists_eigenvalue (F.stalk x).frobeniusEnd
  obtain ⟨β, hβ⟩ := IsAlgClosed.exists_pow_nat_eq γ he
  have hr := LinearMap.eval_inv_charpolyRev_eq_zero_of_hasEigenvalue _ hγ
    (FrobeniusModule.ne_zero_of_hasEigenvalue hγ)
  have hroot : Polynomial.eval β⁻¹
      (((WeilSheaf.higherLowerShriek k ℓ f 0).obj F).stalk y).frobeniusEnd.charpolyRev = 0 := by
    rw [hp, Polynomial.eval_prod]
    refine Finset.prod_eq_zero ((hs x).2 rfl) ?_
    rw [Polynomial.expand_eval, inv_pow, hβ, hr]
  obtain ⟨v, hv⟩ :=
    (LinearMap.hasEigenvalue_inv_of_eval_charpolyRev_eq_zero _ hroot).exists_hasEigenvector
  have := WeilSheaf.subsingleton_stalk_of_isZero
    (h.of_iso (WeilSheaf.lowerStarIsoHigherLowerShriekZero f F).symm) y
  exact hv.2 (Subsingleton.elim _ _)

/-- The counit becomes split epic after direct image. Apply zero detection to its cokernel. -/
private lemma finiteCounitEpi (G : WeilSheaf k ℓ X) :
    Epi ((WeilSheaf.upperStarLowerStarAdjunction f).counit.app G) := by
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have := ProEtaleWeilSheaf.preservesFiniteColimits_lowerStar_of_isFinite k ℓ f
  let P := WeilSheaf.lowerStar (k₀ := k) (l := ℓ) f
  have : PreservesFiniteColimits P := WeilSheaf.preservesFiniteColimits_of_comp_ι P
    (ProEtaleWeilSheaf.lowerStar k ℓ f) (Iso.refl _)
  let adj := WeilSheaf.upperStarLowerStarAdjunction (k₀ := k) (l := ℓ) f
  let ε := adj.counit.app G
  have : Epi (P.map ε) := epi_of_epi_fac (adj.right_triangle_components G)
  exact Preadditive.epi_of_isZero_cokernel ε (zeroOfFinitePush f _
    ((isZero_cokernel_of_epi (P.map ε)).of_iso (PreservesCokernel.iso P ε)))

local instance (priority := 20000) detectionDerived :
    HasDerivedCategory.{u + 1} (ProEtaleWeilSheaf k ℓ X) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1} _

private lemma detectFiniteBound (K : WeilComplex k ℓ X) (w : ℝ) :
    ((WeilComplex.derivedLowerStar f).obj K).IsMixedOfWeightsAtMost ι w ↔
      K.IsMixedOfWeightsAtMost ι w := by
  refine ⟨?_, fun h ↦ h.derivedLowerStar_of_isFinite f⟩
  intro h b
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (Y ↘ Spec (.of k))
  have := ProEtaleWeilSheaf.preservesFiniteColimits_lowerStar_of_isFinite k ℓ f
  let G := (WeilComplex.homologySheaf b).obj K
  -- Exactness identifies the cohomology sheaf carrying the bound with the direct image of G.
  let e : (WeilComplex.homologySheaf b).obj ((WeilComplex.derivedLowerStar f).obj K) ≅
      (WeilSheaf.lowerStar f).obj G := by
    exact ObjectProperty.isoMk _ ((_root_.DerivedCategory.homologyFunctor _ b).mapIso
      ((ProEtaleWeilSheaf.lowerStar k ℓ f).rightDerivedFunctorIsoMapDerivedCategory.app K.obj) ≪≫
      (((ProEtaleWeilSheaf.lowerStar k ℓ f).mapDerivedCategoryHomologyFunctorIso b).app K.obj).symm)
  have := finiteCounitEpi f G
  exact (pullWeilBound f ((h b).of_iso e)).of_epi
    ((WeilSheaf.upperStarLowerStarAdjunction f).counit.app G)

private lemma detectMixedFinite (K : WeilComplex k ℓ X) :
    WeilMixed ι ((WeilComplex.derivedLowerStar f).obj K) ↔ WeilMixed ι K := by
  unfold WeilMixed
  exact exists_congr (detectFiniteBound f K)

end

/-- Pullback preserves upper weight bounds. For a finite map the sheaf counit is epic,
and derived direct image preserves and reflects each bound and mixedness. -/
theorem finiteWeightDetection : FiniteWeightDetectionStatement.{u} := by
  intro k _ _ ℓ _ _ ι X Y _ _ _ _ _ _ f _
  refine ⟨pullComplexBound f, ?_⟩
  intro _
  exact ⟨finiteCounitEpi (hc := _) (hs := _) (ht := _) f,
    detectFiniteBound (hc := _) (hs := _) (ht := _) f,
    detectMixedFinite (hc := _) (hs := _) (ht := _) f⟩

end Langlands.Geometry.Perverse
