import Langlands.Representation.Geometric.RepresentedCuspidalLengthBudget
import Langlands.Representation.Geometric.RepresentedGeometricLemmaStatement
import Langlands.Representation.Exponents.LeviCuspidalEmbeddingStatement
import Langlands.Representation.Exponents.LeviJacquetInductionNoSupercuspidalStatement
import Langlands.Representation.Exponents.LeviSupercuspidalInductionAssociationStatement
import Langlands.Representation.Exponents.LeviParabolicFunctorsExactProof
import Langlands.Representation.Exponents.ArbitraryParabolicConjugation
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Filtration.SubquotientAlgebraProof
import Langlands.Automorphic.GroupSchemeParabolicRadicals
import Langlands.GroupScheme.Rational.StandardParabolicClassificationProof
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.Representation.Aubert.General.StandardFamilyStructure
import Langlands.Representation.Exponents.LeviJacquetNonSupercuspidalReduction
import Langlands.Representation.Exponents.LeviSupercuspidalInductionDetection

/-! # Finite length of supercuspidal induction from the geometric lemma -/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

section Transport

variable {k : Type u} [Field k] [TopologicalSpace k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance finiteLengthAmbientPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- An actual Jacquet-family witness supplies an actual finite composition series. -/
theorem exists_hasCompositionSeriesLength_of_hasRepresentedJacquetLengthWitness
    (A : SmoothRep.{0, u, w} ℂ (rationalPoints G)) {bound : ℕ}
    (hA : HasRepresentedJacquetLengthWitness A bound) :
    ∃ n, n ≤ bound ∧ HasCompositionSeriesLength (SmoothRep.toRep.obj A) n := by
  classical
  obtain ⟨n, P, M, U, p, l, r, hp, hl, hr, hmul, hUc, b, hbudget, hb, hdet⟩ := hA
  let : ∀ i : Fin n, TopologicalSpace (rationalPoints (M i)) :=
    fun i => leviPointTopology (l i) (hl i)
  let F (i : Fin n) : SmoothRep.{0, u, w} ℂ (rationalPoints G) ⥤
      SmoothRep.{0, u, w} ℂ (rationalPoints (M i)) :=
    leviJacquetFunctor (p i) (l i) (r i) (hp i) (hr i) (hl i) (hmul i)
  have hF : ∀ i, Derivative.Mirabolic.MapsShortExactIntertwiners (F i) :=
    fun i => leviJacquetFunctor_mapsShortExactIntertwiners
      (p i) (l i) (r i) (hp i) (hl i) (hr i) (hmul i) (hUc i)
  obtain ⟨m, hm, hs⟩ := exactFamilyLengthBound
    (Fin n) (rationalPoints G) (fun i => rationalPoints (M i)) F hF A b hb hdet
  exact ⟨m, hm.trans hbudget, hs⟩

end Transport

section Classes

variable {k : Type u} [Field k]

/-- The data of one actual represented parabolic of `G`: the parabolic, a rational
Levi, a matching geometric unipotent radical and the multiplication isomorphism. -/
structure RepresentedParabolicDatum (G : GroupScheme (Spec (CommRingCat.of k))) where
  /-- The parabolic subgroup scheme. -/
  Q : GroupScheme (Spec (CommRingCat.of k))
  /-- The Levi subgroup scheme. -/
  L : GroupScheme (Spec (CommRingCat.of k))
  /-- The unipotent radical scheme. -/
  U : GroupScheme (Spec (CommRingCat.of k))
  /-- The parabolic inclusion. -/
  q : Q ⟶ G
  /-- The Levi inclusion. -/
  lQ : L ⟶ Q
  /-- The radical inclusion. -/
  rQ : U ⟶ Q
  hq : IsParabolicSubgroup q
  hlQ : IsRationalLeviSubgroup lQ
  hrQ : LeviSubgroup.IsGeometricUnipotentRadical rQ
  hmulQ : IsIso (subgroupMultiplication lQ rQ)

variable {G : GroupScheme (Spec (CommRingCat.of k))}

end Classes

/-- The finite-length assertion of Renard VI.5.4, Theorem, for actual represented
parabolics: induction of an irreducible supercuspidal representation has an actual
finite composition series. This is the first conjunct of
`LeviSupercuspidalInductionAssociationStatement`, with the same binders. -/
def LeviSupercuspidalInductionFiniteLengthStatement : Prop :=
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
        ∃ n : ℕ, HasCompositionSeriesLength
          (SmoothRep.toRep.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)) n

/-- Finite length of supercuspidal induction from the represented geometric lemma,
VI.5.3 (ii) and VI.2.1. The parabolics along which irreducible subquotients are
detected are chosen once for each `G(k)`-conjugacy class of parabolic subgroup
functors, using the proved classification of parabolics up to conjugacy. -/
theorem leviSupercuspidalInductionFiniteLength_of_inputs
    (hgeo : RepresentedGeometricLemmaStatement.{u, v})
    (hns : LeviJacquetInductionNoSupercuspidalStatement.{u, v})
    (hemb : LeviCuspidalEmbeddingStatement.{u, max u v}) :
    LeviSupercuspidalInductionFiniteLengthStatement.{u, v} := by
  classical
  intro k _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ P M N p l r hp hl hr hmul
  have := hl.isConnectedReductive.isAffineHom
  let : TopologicalSpace (rationalPoints M) := leviPointTopology l hl
  have := leviPoints_locallyCompactSpace p l hp hl
  have := leviPoints_nonarchimedeanGroup p l hp hl
  intro ρ hρ hρsc
  obtain ⟨T, i, ν, hi, hν⟩ := RationalPointFamily.exists_maximalSplitTorus_genericCocharacter hG
  have hcls := standardParabolicClassification k G hG T i hi ν hν
  have := hG.smooth
  -- One class predicate for each standard index.
  let C : Set (characterLattice T) → Prop := fun J =>
    ∃ D : RepresentedParabolicDatum G,
      (∃ g : rationalPoints G,
        SubgroupFunctor.range D.q = (standardParabolic i ν J).comap (G.innerIso g).hom) ∧
      Nonempty (M ≅ D.L)
  let s : Set (Set (characterLattice T)) := {J | J ⊆ simpleRelativeRoots i ν ∧ C J}
  have hs : s.Finite :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).finite_subsets.subset
      (fun J hJ => hJ.1)
  have := hs.to_subtype
  let e : s ≃ Fin (Nat.card s) := Finite.equivFin s
  let Dat : Fin (Nat.card s) → RepresentedParabolicDatum G :=
    fun a => Classical.choose (e.symm a).2.2
  have hDat : ∀ a, (∃ g : rationalPoints G,
      SubgroupFunctor.range (Dat a).q =
        (standardParabolic i ν (e.symm a).1).comap (G.innerIso g).hom) ∧
      Nonempty (M ≅ (Dat a).L) :=
    fun a => Classical.choose_spec (e.symm a).2.2
  let E : ∀ a, M ≅ (Dat a).L := fun a => Classical.choice (hDat a).2
  have hgeoDat := fun a => hgeo k G hG P M N (Dat a).Q (Dat a).L (Dat a).U p l r hp hl hr hmul
    (Dat a).q (Dat a).lQ (Dat a).rQ (Dat a).hq (Dat a).hlQ (Dat a).hrQ (Dat a).hmulQ
  choose m c z hz D hglue using hgeoDat
  have hdetect : ∀ A : SmoothRep.{0, u, max u v} ℂ (rationalPoints G),
      A.IsIrreducible →
      SmoothRep.IsSubquotient A ((leviInductionFunctor p l r hp hr hl hmul).obj ρ) →
      ∃ a, letI := leviPointTopology (Dat a).lQ (Dat a).hlQ
        Nontrivial ((leviJacquetFunctor (Dat a).q (Dat a).lQ (Dat a).rQ
          (Dat a).hq (Dat a).hrQ (Dat a).hlQ (Dat a).hmulQ).obj A) := by
    intro A hA hsub
    obtain ⟨Q', L', U', q', l', r', hq', hl', hr', hmul', hJ, -,
        σ, hσ, hσsc, ⟨t, ht⟩, -⟩ := hemb k G hG A hA
    have := hl'.isConnectedReductive.isAffineHom
    let : TopologicalSpace (rationalPoints L') := leviPointTopology l' hl'
    have := leviPoints_locallyCompactSpace q' l' hq' hl'
    have := leviPoints_nonarchimedeanGroup q' l' hq' hl'
    let J := leviJacquetFunctor.{u, max u v} q' l' r' hq' hr' hl' hmul'
    have hJex : Derivative.Mirabolic.MapsShortExactIntertwiners J := by
      intro X Y Z a b ha hb hab
      have hx := (leviParabolicFunctorsExact.{u, max u v}
        k G hG Q' L' U' q' l' r' hq' hl' hr' hmul').2 a b ⟨ha, hb, hab⟩
      exact ⟨hx.1, hx.2.2, hx.2.1⟩
    have hσJ : SmoothRep.IsSubquotient σ (J.obj A) :=
      SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom t, ht⟩
    have hσP : SmoothRep.IsSubquotient σ
        (J.obj ((leviInductionFunctor p l r hp hr hl hmul).obj ρ)) :=
      smoothSubquotientTransitivity ℂ (rationalPoints L') _ _ _ hσJ
        (ExactSmoothTransport.map_isSubquotient J hJex hsub)
    have hconj : ∃ (g : rationalPoints G) (φ : M ≅ L'),
        φ.hom ≫ l' ≫ q' = l ≫ p ≫ (G.innerIso g).hom := by
      by_contra hno
      exact hns k G hG P M N Q' L' U' p l r hp hl hr hmul q' l' r' hq' hl' hr' hmul'
        hno ρ hρsc σ hσ hσP hσsc
    obtain ⟨-, φ, -⟩ := hconj
    obtain ⟨χ, hχ⟩ := (parabolicDynamic k G hG Q' q' hq'.isClosedSubgroup).mp hq'
    obtain ⟨⟨K, hKS⟩, ⟨g', hg'⟩, -⟩ := hcls.2 χ
    have hC : C K :=
      ⟨⟨Q', L', U', q', l', r', hq', hl', hr', hmul'⟩, ⟨g', hχ.trans hg'⟩, ⟨φ⟩⟩
    let x : s := ⟨K, hKS, hC⟩
    refine ⟨e x, ?_⟩
    obtain ⟨⟨ga, hga⟩, -⟩ := hDat (e x)
    rw [Equiv.symm_apply_apply] at hga
    exact nontrivial_leviJacquet_of_range_eq_comp_innerIso q' l' r' hq' hl' hr' hmul'
      (Dat (e x)).q (Dat (e x)).lQ (Dat (e x)).rQ (Dat (e x)).hq (Dat (e x)).hlQ
      (Dat (e x)).hrQ (Dat (e x)).hmulQ (ga⁻¹ * g')
      (range_eq_range_comp_innerIso_of_comap q' (Dat (e x)).q _ g' ga (hχ.trans hg') hga)
      A hJ
  have hW := hasRepresentedJacquetLengthWitness_of_geometricBudget ρ hρ hρsc E D hglue
    le_rfl hdetect
  obtain ⟨n, -, hn⟩ := exists_hasCompositionSeriesLength_of_hasRepresentedJacquetLengthWitness _ hW
  exact ⟨n, hn⟩

/-- The same finite length from the geometric lemma, VI.5.2 and VI.2.1, with
VI.5.3 (ii) supplied by `leviJacquetInductionNoSupercuspidal_of_geometricLemma`. -/
theorem leviSupercuspidalInductionFiniteLength_of_geometricLemma
    (hgeo : RepresentedGeometricLemmaStatement.{u, v})
    (hind : LeviInductionNoSupercuspidalSubquotientStatement.{u, v})
    (hemb : LeviCuspidalEmbeddingStatement.{u, max u v}) :
    LeviSupercuspidalInductionFiniteLengthStatement.{u, v} :=
  leviSupercuspidalInductionFiniteLength_of_inputs hgeo
    (leviJacquetInductionNoSupercuspidal_of_geometricLemma hgeo hind) hemb

end Langlands.Aubert.General.RepresentedParabolic
