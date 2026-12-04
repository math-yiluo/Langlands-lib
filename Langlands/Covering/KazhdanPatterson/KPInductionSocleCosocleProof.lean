import Langlands.Covering.KazhdanPatterson.KPInductionSocleCosocleStatement
import Langlands.Covering.KazhdanPatterson.KPLeviSocleDetection
import Langlands.Covering.KazhdanPatterson.KPReversedInductionQuotient
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Covering.KazhdanPatterson.CoverParabolicFunctorComparison
import Langlands.Covering.KazhdanPatterson.CoverCuspidalTheoryProof
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Representation.Category.FiniteLengthHelpers
import Langlands.Representation.Classification.FiniteLengthProof
import Langlands.Representation.Smooth.FiniteLengthGrothendieckIso
import Langlands.Representation.Filtration.ExactSmoothTransport

/-! # Socle of induction and cosocle of opposite induction from Jacquet multiplicity one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory CategoryTheory.Limits
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General

attribute [local instance] trivialCoefficientAction

universe u uG uH uV

/-- If an irreducible test object occurs in the image of `A` under an exact functor, then `A`
is nonzero. -/
theorem nontrivial_of_exactImage_multiplicity_one
    {G : Type uG} [Group G] [TopologicalSpace G] {H : Type uH} [Group H] [TopologicalSpace H]
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J) (A : SmoothRep.{0, uG, uV} ℂ G)
    {T : SmoothRep.{0, uH, uV} ℂ H} (hT : T.IsIrreducible)
    (hJT : HasJordanHolderMultiplicity (J.obj A).obj T.obj 1) : Nontrivial A := by
  have hf : (J.obj A).HasFiniteLength := by
    obtain ⟨r, s, hs, _⟩ := hJT
    exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength ⟨s, hs⟩
  let M : SmoothRep.FiniteLengthObject ℂ H := ⟨J.obj A, hf⟩
  have hcount := HasJordanHolderMultiplicity.unique
    (SmoothRep.IrreducibleGrothendieckProof.compositionMultiplicity_witness M T) hJT
  have hocc := (SmoothRep.compositionMultiplicity_pos_iff_isSubquotient M T hT).mp
    (by rw [hcount]; exact Nat.zero_lt_one)
  let : T.representation.IsIrreducible := hT
  let : Nontrivial T := CuspidalSupport.nontrivial_of_isIrreducible T.representation
  have hnonzero := RepresentedParabolic.nontrivial_of_isSubquotient hocc
  by_contra hAzero
  let : Subsingleton A := not_nontrivial_iff_subsingleton.mp hAzero
  exact (not_nontrivial_iff_subsingleton.mpr
    (RepresentedParabolic.subsingleton_obj_of_subsingleton hJ A)) hnonzero

/-- First adjointness detects the inducing representation as a quotient of the Jacquet module
of every irreducible subrepresentation of a normalized induction. -/
theorem isSubquotient_jacquetFunctor_of_injective_induction
    {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    (S : ClosedSemidirect.Triple G) (hδ : IsUnimodularModulus S.U S.closed_U)
    (A : SmoothRep.{0, uG, uG} ℂ S.M) (hA : A.IsIrreducible)
    (W : SmoothRep.{0, uG, uG} ℂ G) (hW : W.IsIrreducible)
    (j : W ⟶ (normalizedInductionFunctor.{uG, uG} S.isSemidirectDecomposition S.closed_U).obj A)
    (hj : Function.Injective (SmoothRep.hom j)) :
    SmoothRep.IsSubquotient A
      ((jacquetFunctor.{uG, uG} S.isSemidirectDecomposition S.closed_U).obj W) := by
  let Ind := normalizedInductionFunctor.{uG, uG} S.isSemidirectDecomposition S.closed_U
  let adj := firstAdjointnessAdjunction.{uG, uG} S.isSemidirectDecomposition S.closed_U hδ
  let : Ind.IsRightAdjoint := adj.isRightAdjoint
  let : W.representation.IsIrreducible := hW
  let : Nontrivial W := CuspidalSupport.nontrivial_of_isIrreducible W.representation
  have hj0 : j ≠ 0 := by
    intro h
    exact LinearMap.ne_zero_of_injective hj
      (congrArg (fun f => (SmoothRep.hom f).toLinearMap) h)
  let q := (adj.homEquiv W A).symm j
  have hq0 : SmoothRep.hom q ≠ 0 := by
    intro hq
    have hq' : q = 0 := congrArg (fun f => SmoothRep.ofHom f) hq
    have h := (adj.homEquiv W A).apply_symm_apply j
    change (adj.homEquiv W A) q = j at h
    rw [hq', Adjunction.homEquiv_unit] at h
    exact hj0 (by simpa only [Functor.map_zero, comp_zero] using h.symm)
  let : A.representation.IsIrreducible := hA
  have hqs := (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom q)).resolve_right
    hq0
  exact SmoothRep.isSubquotient_iff_exists.mpr ⟨_, 𝟙 _, q, Function.injective_id, hqs⟩

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Normalized induction from a covered standard Levi to the whole cover takes irreducible
representations to representations of finite length. -/
theorem kpLeviInduction_univ_hasFiniteLength (I : Finset (Fin (r - 1))) :
    letI := D.topology
    ∀ ρ : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I), ρ.IsIrreducible →
      ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj ρ).HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  intro ρ hρ
  obtain ⟨I', hI'I, ρ', hρ', hcusp, j, hj⟩ := (kpLeviCuspidalTheory F r n σ D hn I).1 ρ hρ
  have hfin := (kpLeviCuspidalTheory F r n σ D hn Finset.univ).2.1 I' (Finset.subset_univ I')
    ρ' hρ' hcusp
  obtain ⟨e⟩ := (kpLeviParabolicStages F r n σ D hn).2 I' I Finset.univ hI'I
    (Finset.subset_univ I)
  let Ind := kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)
  have hInd := kpLeviInduction_mapsShortExactIntertwiners σ D hn (Finset.subset_univ I)
    ((kpLeviParabolicGeometry F r n σ D hn).2.2.1 I Finset.univ (Finset.subset_univ I))
  have hfin' : (Ind.obj ((kpLeviInduction.{u, u} σ D hn hI'I).obj ρ')).HasFiniteLength :=
    SmoothRep.hasFiniteLength_of_iso (e.app ρ').symm hfin
  exact Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective (Ind.map j)
    (ExactSmoothTransport.map_injective Ind hInd j hj) hfin'

/-- Normalized induction from the covered standard parabolic of a block shape takes irreducible
representations of the covered Levi to representations of finite length. -/
theorem kpParabolic_normalizedInduction_hasFiniteLength (C : BlockShape r) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    letI := LocalFieldTopology.generalLinear_nonarchimedean F r
    letI := D.locallyCompactSpace
    letI := D.nonarchimedeanGroup
    ∀ A : SmoothRep.{0, u, u} ℂ (kpParabolicTriple σ D hn C).M, A.IsIrreducible →
      ((normalizedInductionFunctor.{u, u} (kpParabolicTriple σ D hn C).isSemidirectDecomposition
        (kpParabolicTriple σ D hn C).closed_U).obj A).HasFiniteLength := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  obtain ⟨I, rfl⟩ := (BlockShape.leviRootSubsetEquiv r).symm.surjective C
  intro A hA
  let : LocallyCompactSpace (kpStandardLevi σ Finset.univ) :=
    (kpStandardLevi_isClosed σ D hn Finset.univ).locallyCompactSpace
  let T := kpParabolicTriple σ D hn (kpRootShape r I)
  let h := kpStandard_isSemidirectDecomposition σ D hn I
  let h' := kpStandard_isSemidirectDecomposition_of_subset σ D hn (Finset.subset_univ I)
  let e := kpWholeLeviEquiv σ D
  let iso : SmoothRep.pullback e ((normalizedInductionFunctor.{u, u} T.isSemidirectDecomposition
      T.closed_U).obj A) ≅ (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A :=
    GroupTransport.inductionIsoApp h h' e (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ => Iff.rfl) T.closed_U (T.closed_U.preimage continuous_subtype_val) A
  have h1 := SmoothRep.hasFiniteLength_of_iso iso.symm
    (kpLeviInduction_univ_hasFiniteLength σ D hn I A hA)
  exact (FiniteLengthAssembly.finiteLength_comp_surjective_iff _ e.toMonoidHom
    e.surjective).mpr h1

variable (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (B : BlockShape r)

/-- Part 1: multiplicity one of the inducing representation in the Jacquet module of the
normalized induction gives a unique irreducible subrepresentation, of multiplicity one. -/
theorem kpNormalizedInduction_socle_of_jacquetMultiplicityOne
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    τ.obj.IsIrreducible →
      HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj
        ((kpNormalizedInduction σ D hn ε B).obj τ)).obj.obj τ.obj.obj 1 →
      ∃ X : SmoothRep.{0, u, u} ℂ σ.Extension,
        X.IsIrreducible ∧ X.IsSubrepresentation ((kpNormalizedInduction σ D hn ε B).obj τ).obj ∧
          (∀ Y : SmoothRep.{0, u, u} ℂ σ.Extension, Y.IsIrreducible →
            Y.IsSubrepresentation ((kpNormalizedInduction σ D hn ε B).obj τ).obj →
              Nonempty (Y ≅ X)) ∧
          HasJordanHolderMultiplicity ((kpNormalizedInduction σ D hn ε B).obj τ).obj.obj
            X.obj 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro hτ hm
  let S := kpParabolicTriple σ D hn B
  let P := (kpNormalizedInduction σ D hn ε B).obj τ
  have hUc := kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B
  have hδ := isUnimodularModulus_of_isLimitOfCompactSubgroups S.U S.closed_U hUc
  let Ind := normalizedInductionFunctor.{u, u} S.isSemidirectDecomposition S.closed_U
  let eS : P.obj ≅ Ind.obj τ.obj := S.trivialRadicalNormalizedInductionIso hδ τ.obj
  have hP : P.obj.HasFiniteLength := SmoothRep.hasFiniteLength_of_iso eS.symm
    (kpParabolic_normalizedInduction_hasFiniteLength σ D hn B τ.obj hτ)
  let J := jacquetFunctor.{u, u} S.isSemidirectDecomposition S.closed_U
  have hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J :=
    jacquetFunctor_mapsShortExactIntertwiners S.isSemidirectDecomposition S.closed_U hUc
  have hJT : HasJordanHolderMultiplicity (J.obj P.obj).obj τ.obj.obj 1 := hm
  have hsub : ∀ W : SmoothRep.{0, u, u} ℂ σ.Extension, W.IsIrreducible →
      ∀ j : W ⟶ P.obj, Function.Injective (SmoothRep.hom j) →
        SmoothRep.IsSubquotient τ.obj (J.obj W) := by
    intro W hW j hj
    have hj' : Function.Injective (SmoothRep.hom (j ≫ eS.hom)) := by
      intro x y hxy
      apply hj
      have h := congrArg (SmoothRep.hom eS.inv) hxy
      change SmoothRep.hom ((j ≫ eS.hom) ≫ eS.inv) x =
        SmoothRep.hom ((j ≫ eS.hom) ≫ eS.inv) y at h
      simpa using h
    exact isSubquotient_jacquetFunctor_of_injective_induction S hδ τ.obj hτ W hW (j ≫ eS.hom) hj'
  let : Nontrivial P.obj := nontrivial_of_exactImage_multiplicity_one J hJ P.obj hτ hJT
  obtain ⟨X, hX, j, hj⟩ :=
    SmoothRep.RenardIrreducibleExistence.exists_irreducible_subrepresentation_of_finiteLength P.obj
      ((SmoothRep.renardFiniteLength_iff P.obj).mpr hP)
  have hsq (E : SmoothRep.{0, u, u} ℂ σ.Extension) (i : E ⟶ P.obj)
      (hi : Function.Injective (SmoothRep.hom i)) : SmoothRep.IsSubquotient E P.obj :=
    SmoothRep.isSubquotient_iff_exists.mpr ⟨E, i, 𝟙 E, hi, Function.surjective_id⟩
  obtain ⟨hmult, hdet⟩ := SmoothRep.multiplicity_one_of_exactImage J hJ hP hX (hsq X j hj) hτ
    (hsub X hX j hj) hJT
  refine ⟨X, hX, ⟨j, hj⟩, fun Y hY hYP => ?_, hmult⟩
  obtain ⟨i, hi⟩ := hYP
  exact (hdet Y hY (hsq Y i hi) (hsub Y hY i hi)).map Iso.symm

/-- Part 2: multiplicity one of the inducing representation in the Jacquet module of the
normalized induction from the opposite parabolic gives a unique irreducible quotient, of
multiplicity one. -/
theorem kpOppositeNormalizedInduction_cosocle_of_jacquetMultiplicityOne
    (τ : KPGenuineLeviSmoothRep.{u, u} σ D.topology ε B) :
    letI := D.topology
    τ.obj.IsIrreducible →
      HasJordanHolderMultiplicity ((kpNormalizedJacquet σ D hn ε B).obj
        ((kpOppositeNormalizedInduction σ D hn ε B).obj τ)).obj.obj τ.obj.obj 1 →
      ∃ X : SmoothRep.{0, u, u} ℂ σ.Extension,
        X.IsIrreducible ∧ X.IsQuotient ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj ∧
          (∀ Y : SmoothRep.{0, u, u} ℂ σ.Extension, Y.IsIrreducible →
            Y.IsQuotient ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj →
              Nonempty (Y ≅ X)) ∧
          HasJordanHolderMultiplicity ((kpOppositeNormalizedInduction σ D hn ε B).obj τ).obj.obj
            X.obj 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro hτ hm
  let S := kpParabolicTriple σ D hn B
  let T := kpOppositeParabolicTriple σ D hn B
  let R := kpParabolicTriple σ D hn B.reverse
  let Q := (kpOppositeNormalizedInduction σ D hn ε B).obj τ
  obtain ⟨w, hw⟩ := projection_surjective σ (B.reverseMatrix F)
  have hδT := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (kpOppositeParabolic_radical_isLimitOfCompactSubgroups σ D hn B w hw)
  let IndT := normalizedInductionFunctor.{u, u} T.isSemidirectDecomposition T.closed_U
  let eT : Q.obj ≅ IndT.obj τ.obj := T.trivialRadicalNormalizedInductionIso hδT τ.obj
  let eR := inductionConjugationIsoApp T.isSemidirectDecomposition R.isSemidirectDecomposition
    w⁻¹ (kpParabolic_reversal_conjugation σ D hn B w hw) (kpLevi_reversal_conjugation B σ w hw)
    (kpRadical_reversal_conjugation σ D hn B w hw) T.closed_U R.closed_U τ.obj
  have hconj : ((conjugationFunctor w⁻¹ (kpLevi_reversal_conjugation B σ w hw)).obj
      τ.obj).IsIrreducible :=
    (isIrreducible_conjugationFunctor_obj_iff w⁻¹ (kpLevi_reversal_conjugation B σ w hw)
      τ.obj).mpr hτ
  have hQ : Q.obj.HasFiniteLength := SmoothRep.hasFiniteLength_of_iso (eT ≪≫ eR).symm
    (kpParabolic_normalizedInduction_hasFiniteLength σ D hn B.reverse _ hconj)
  have hUc := kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B
  let J := jacquetFunctor.{u, u} S.isSemidirectDecomposition S.closed_U
  have hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J :=
    jacquetFunctor_mapsShortExactIntertwiners S.isSemidirectDecomposition S.closed_U hUc
  have hJT : HasJordanHolderMultiplicity (J.obj Q.obj).obj τ.obj.obj 1 := hm
  have hquot : ∀ W : SmoothRep.{0, u, u} ℂ σ.Extension, W.IsIrreducible →
      ∀ q : Q.obj ⟶ W, Function.Surjective (SmoothRep.hom q) →
        SmoothRep.IsSubquotient τ.obj (J.obj W) := by
    intro W hW q hq
    let : W.representation.IsIrreducible := hW
    let : Nontrivial W := CuspidalSupport.nontrivial_of_isIrreducible W.representation
    have hq0 : eT.inv ≫ q ≠ 0 := by
      intro h0
      have hq' : q = 0 := by
        calc
          q = eT.hom ≫ (eT.inv ≫ q) := by simp
          _ = 0 := by simp [h0]
      obtain ⟨x, hx⟩ := exists_ne (0 : W)
      obtain ⟨y, rfl⟩ := hq x
      apply hx
      rw [hq']
      rfl
    exact kpUpperJacquet_hasOppositeInducingSubobject σ D hn B τ.obj hτ W (eT.inv ≫ q) hq0
  let : Nontrivial Q.obj := nontrivial_of_exactImage_multiplicity_one J hJ Q.obj hτ hJT
  obtain ⟨X, hX, q, hq⟩ := Classification.SegmentHeadSupport.exists_irreducible_quotient hQ
  have hsq (E : SmoothRep.{0, u, u} ℂ σ.Extension) (p : Q.obj ⟶ E)
      (hp : Function.Surjective (SmoothRep.hom p)) : SmoothRep.IsSubquotient E Q.obj :=
    SmoothRep.isSubquotient_iff_exists.mpr ⟨Q.obj, 𝟙 Q.obj, p, Function.injective_id, hp⟩
  obtain ⟨hmult, hdet⟩ := SmoothRep.multiplicity_one_of_exactImage J hJ hQ hX (hsq X q hq) hτ
    (hquot X hX q hq) hJT
  refine ⟨X, hX, ⟨q, hq⟩, fun Y hY hYQ => ?_, hmult⟩
  obtain ⟨p, hp⟩ := hYQ
  exact (hdet Y hY (hsq Y p hp) (hquot Y hY p hp)).map Iso.symm

/-- The analogue of Mínguez, Lemme 2.3, for central covers of `GL_r(F)` by `μ_n(F)`: its
submodule case, and its quotient case with the standard and opposite parabolics exchanged. -/
theorem kpInductionSocleCosocleOfJacquetMultiplicityOne :
    KPInductionSocleCosocleOfJacquetMultiplicityOneStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε B τ
  exact fun hτ => ⟨kpNormalizedInduction_socle_of_jacquetMultiplicityOne σ D hn ε B τ hτ,
    kpOppositeNormalizedInduction_cosocle_of_jacquetMultiplicityOne σ D hn ε B τ hτ⟩

end Langlands.KazhdanPatterson
