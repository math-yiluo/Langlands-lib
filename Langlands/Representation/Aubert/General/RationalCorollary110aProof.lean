import Langlands.Representation.Aubert.General.RationalCuspidalInducedWeylConjugacy
import Langlands.Representation.Aubert.General.RationalCorollary110aAssembly
import Langlands.Representation.Aubert.General.GeometricFullLeviTerm
import Langlands.Representation.Aubert.General.ConjugationComposition
import Langlands.Representation.Aubert.General.CorollaryExchangeAssembly
import Langlands.Representation.Aubert.General.RankOneJacquetAssembly
import Langlands.Representation.Aubert.General.RationalLeviCuspidalJacquet

/-! # Aubert Corollary 1.10(a) on the actual rational-point family -/

noncomputable section

universe uI uG uV u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General

open SmoothRep
open Langlands.Group

section PointwiseTerm

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
  {Idx : Type uI}
  (P M U : Finset Idx → Subgroup G)
  (h : ∀ K, IsSemidirectDecomposition (P K) (M K) (U K))
  (hU : ∀ K, IsClosed (U K : Set G))
  (hfl : ∀ K, ParabolicFiniteLength.{uG, max uG uV} (h K) (hU K))
  (hM : ∀ K, IsClosed (M K : Set G))
  (I J : Finset Idx) (Ks : Finset J) (Kt : Finset I) (n : G)
  (hKsJ : M (leviIndex J Ks) ≤ M J)
  (hKtI : M (leviIndex I Kt) ≤ M I)
  (hJ : ∀ K : Finset J, IsSemidirectDecomposition
    ((P (leviIndex J K)).subgroupOf (M J))
    ((M (leviIndex J K)).subgroupOf (M J))
    ((U (leviIndex J K)).subgroupOf (M J)))
  (hKt : IsSemidirectDecomposition
    ((P (leviIndex I Kt)).subgroupOf (M I))
    ((M (leviIndex I Kt)).subgroupOf (M I))
    ((U (leviIndex I Kt)).subgroupOf (M I)))
  (hMem : ∀ x : G, x ∈ M (leviIndex I Kt) ↔
    n⁻¹ * x * n ∈ M (leviIndex J Ks))
  (hLfl : letI := (hM J).locallyCompactSpace
    ∀ K : Finset J, ParabolicFiniteLength.{uG, max uG uV} (hJ K)
      ((hU (leviIndex J K)).preimage continuous_subtype_val))
  (htfl : letI := (hM I).locallyCompactSpace
    PreservesFiniteLength (normalizedInductionFunctor.{uG, max uG uV}
      hKt ((hU (leviIndex I Kt)).preimage continuous_subtype_val)) ∧
    PreservesFiniteLengthShortExact (normalizedInductionFunctor.{uG, max uG uV}
      hKt ((hU (leviIndex I Kt)).preimage continuous_subtype_val)))
  (hSourceStages : leviNormalizedInductionFunctor.{uG, max uG uV}
      (hM J) hKsJ (hJ Ks) (hU (leviIndex J Ks)) ⋙
        normalizedInductionFunctor (h J) (hU J) ≅
      normalizedInductionFunctor (h (leviIndex J Ks)) (hU (leviIndex J Ks)))
  (hTargetStages : leviNormalizedInductionFunctor.{uG, max uG uV}
      (hM I) hKtI hKt (hU (leviIndex I Kt)) ⋙
        normalizedInductionFunctor (h I) (hU I) ≅
      normalizedInductionFunctor (h (leviIndex I Kt)) (hU (leviIndex I Kt)))

include hSourceStages hTargetStages in
/-- Pointwise form of `inducedStandardIntersectionTermK0_eq`: actual stages on
both sides reduce the induced standard intersection term at one class `x` to
its source alternating term, assuming the fine-Levi induced Weyl equality only
at the transported Jacquet class of `x`. -/
theorem inducedStandardIntersectionTermK0_apply_eq
    (x : FiniteLengthGrothendieckGroup.{0, uG, max uG uV} ℂ (M J))
    (hWeyl : letI := (hM J).locallyCompactSpace
      inductionK0.{uG, uV} (h (leviIndex I Kt)) (hU (leviIndex I Kt))
          (hfl (leviIndex I Kt)).1 (hfl (leviIndex I Kt)).2.1
        (conjugationK0.{uG, max uG uV} n hMem
          (FiniteLengthGrothendieckGroup.pullback (subgroupOfContinuousEquiv hKsJ).symm
            (jacquetK0 (hJ Ks) ((hU (leviIndex J Ks)).preimage continuous_subtype_val)
              (hLfl Ks).2.2.1 (hLfl Ks).2.2.2 x))) =
      inductionK0.{uG, uV} (h (leviIndex J Ks)) (hU (leviIndex J Ks))
          (hfl (leviIndex J Ks)).1 (hfl (leviIndex J Ks)).2.1
        (FiniteLengthGrothendieckGroup.pullback (subgroupOfContinuousEquiv hKsJ).symm
          (jacquetK0 (hJ Ks) ((hU (leviIndex J Ks)).preimage continuous_subtype_val)
            (hLfl Ks).2.2.1 (hLfl Ks).2.2.2 x))) :
    inducedStandardIntersectionTermK0.{uI, uG, uV}
      P M U h hU hfl hM I J Ks Kt n hKsJ hKtI hJ hKt hMem hLfl htfl x =
    inducedLeviAlternatingTerm.{uI, uG, uV}
      P M U h hU hfl hM J hJ hLfl Ks x := by
  let _ := (hM J).locallyCompactSpace
  let _ := (hM I).locallyCompactSpace
  have hT := LinearMap.congr_fun (inductionK0_comp_leviInductionK0.{uG, uV}
    (h (leviIndex I Kt)) (h I) (hM I) hKtI hKt
    (hU (leviIndex I Kt)) (hU I) htfl
    ⟨(hfl (leviIndex I Kt)).1, (hfl (leviIndex I Kt)).2.1⟩
    ⟨(hfl I).1, (hfl I).2.1⟩ hTargetStages)
  have hS := LinearMap.congr_fun (inductionK0_comp_restrictedInductionK0.{uG, uV}
    (h (leviIndex J Ks)) (h J) (hM J) hKsJ (hJ Ks)
    (hU (leviIndex J Ks)) (hU J)
    ⟨(hLfl Ks).1, (hLfl Ks).2.1⟩
    ⟨(hfl (leviIndex J Ks)).1, (hfl (leviIndex J Ks)).2.1⟩
    ⟨(hfl J).1, (hfl J).2.1⟩ hSourceStages)
  change inductionK0 (h I) (hU I) (hfl I).1 (hfl I).2.1
      (leviInductionK0.{uG, uV} (hM I) hKtI hKt (hU (leviIndex I Kt)) htfl
        (conjugationK0 n hMem
          (FiniteLengthGrothendieckGroup.pullback (subgroupOfContinuousEquiv hKsJ).symm
            (jacquetK0 (hJ Ks) ((hU (leviIndex J Ks)).preimage continuous_subtype_val)
              (hLfl Ks).2.2.1 (hLfl Ks).2.2.2 x)))) =
    inductionK0 (h J) (hU J) (hfl J).1 (hfl J).2.1
      (inductionK0 (hJ Ks) ((hU (leviIndex J Ks)).preimage continuous_subtype_val)
        (hLfl Ks).1 (hLfl Ks).2.1
        (jacquetK0 (hJ Ks) ((hU (leviIndex J Ks)).preimage continuous_subtype_val)
          (hLfl Ks).2.2.1 (hLfl Ks).2.2.2 x))
  exact (hT _).trans (hWeyl.trans (hS _).symm)

end PointwiseTerm

section PointwiseAssembly

open Classical

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable {Idx : Type uI} [Fintype Idx]
variable (P M U : Finset Idx → Subgroup G)
  (h : ∀ I, IsSemidirectDecomposition (P I) (M I) (U I))
  (hU : ∀ I, IsClosed (U I : Set G))
  (hfl : ∀ I, ParabolicFiniteLength.{uG, max uG uV} (h I) (hU I))
  (hM : ∀ I, IsClosed (M I : Set G))
  (T : Subgroup G) [Fintype (RelativeWeyl.Weyl T)]
  {CM : CoxeterMatrix Idx} (actual : RelativeWeylIndexing.ActualCoxeterSystem T CM)
  (hInter : GeometricIntersectionDecompositions P M U T actual)
  (hTermFl : ∀ (I J : Finset Idx) (w : RelativeWeyl.Weyl T)
    (hw : RelativeWeylIndexing.IsMinimal actual I J w)
    (n : RelativeWeyl.normalizer T) (hn : QuotientGroup.mk n = w),
    GeometricTermFiniteLength.{uI, uG, uV} P M U hM hU I J (n : G)
      (hInter I J w hw n hn).1 (hInter I J w hw n hn).2)
  (hExpansion : GeometricK0ExpansionStatement.{uI, uG, uV}
    P M U h hU hfl hM T actual hInter hTermFl)
  (J : Finset Idx)
  (lift : RelativeWeyl.Weyl T → RelativeWeyl.normalizer T)
  (hlift : ∀ w, QuotientGroup.mk (lift w) = w)
  (hJ : ∀ K : Finset J,
    IsSemidirectDecomposition ((P (leviIndex J K)).subgroupOf (M J))
      ((M (leviIndex J K)).subgroupOf (M J))
      ((U (leviIndex J K)).subgroupOf (M J)))
  (hLfl : letI := (hM J).locallyCompactSpace
    ∀ K : Finset J, ParabolicFiniteLength.{uG, max uG uV} (hJ K)
      ((hU (leviIndex J K)).preimage continuous_subtype_val))

include hExpansion in
/-- Pointwise form of `inductionCompatibility_of_geometricExpansion`: if every
induced geometric term agrees with its source alternating term at one class
`x`, then `D_G (i_J x) = i_J (D_{M_J} x)`. -/
theorem inductionCompatibility_apply_of_geometricExpansion
    (x : FiniteLengthGrothendieckGroup.{0, uG, max uG uV} ℂ (M J))
    (hReduction : ∀ (I : Finset Idx)
      (w : {w : RelativeWeyl.Weyl T //
        w ∈ RelativeWeylIndexing.minimalReps actual I J}),
      inducedGeometricTerm P M U h hU hfl hM T actual hInter hTermFl I J w
          ((RelativeWeylIndexing.mem_minimalReps actual I J w).mp w.property)
          (lift w) (hlift w) x =
        inducedLeviAlternatingTerm P M U h hU hfl hM J hJ hLfl
          ((RelativeWeylIndexing.intersectionSubset actual I J w).subtype (· ∈ J)) x) :
    alternatingOperator P M U h hU hfl (inductionK0 (h J) (hU J) (hfl J).1 (hfl J).2.1 x) =
      inductionK0 (h J) (hU J) (hfl J).1 (hfl J).2.1
        (leviAlternatingOperator P M U J (hM J) hJ hU hLfl x) := by
  have hE := LinearMap.congr_fun (alternatingOperator_comp_induction_eq_geometricSum
    P M U h hU hfl hM T actual hInter hTermFl hExpansion J lift hlift) x
  have hC := LinearMap.congr_fun
    (sum_inducedLeviAlternatingTerm P M U h hU hfl hM J hJ hLfl) x
  rw [LinearMap.comp_apply] at hE hC
  rw [hE, ← hC]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  have hsum (I : Finset Idx) :
      (∑ w : {w : RelativeWeyl.Weyl T //
          w ∈ RelativeWeylIndexing.minimalReps actual I J},
        inducedGeometricTerm P M U h hU hfl hM T actual hInter hTermFl I J w
          ((RelativeWeylIndexing.mem_minimalReps actual I J w).mp w.property)
          (lift w) (hlift w) x) =
        ∑ w ∈ RelativeWeylIndexing.minimalReps actual I J,
          inducedLeviAlternatingTerm P M U h hU hfl hM J hJ hLfl
            ((RelativeWeylIndexing.intersectionSubset actual I J w).subtype (· ∈ J)) x := by
    calc
      _ = ∑ w : {w : RelativeWeyl.Weyl T //
          w ∈ RelativeWeylIndexing.minimalReps actual I J},
        inducedLeviAlternatingTerm P M U h hU hfl hM J hJ hLfl
          ((RelativeWeylIndexing.intersectionSubset actual I J w).subtype (· ∈ J)) x :=
        Finset.sum_congr rfl fun w _ => hReduction I w
      _ = _ := Finset.sum_coe_sort (RelativeWeylIndexing.minimalReps actual I J)
        (fun w => inducedLeviAlternatingTerm P M U h hU hfl hM J hJ hLfl
          ((RelativeWeylIndexing.intersectionSubset actual I J w).subtype (· ∈ J)) x)
  calc
    _ = ∑ I : Finset Idx, ((-1 : ℤ) ^ I.card) •
        ∑ w ∈ RelativeWeylIndexing.minimalReps actual I J,
          inducedLeviAlternatingTerm P M U h hU hfl hM J hJ hLfl
            ((RelativeWeylIndexing.intersectionSubset actual I J w).subtype (· ∈ J)) x :=
      Finset.sum_congr rfl fun I _ => congrArg (fun z => ((-1 : ℤ) ^ I.card) • z) (hsum I)
    _ = _ := ?_
  change RelativeWeylIndexing.signedIntersectionSum actual J
    (fun K => inducedLeviAlternatingTerm P M U h hU hfl hM J hJ hLfl
      (K.subtype (· ∈ J)) x) = _
  rw [RelativeWeylIndexing.signedIntersectionSum_eq_sum_subtype]
  have hindex (K : Finset J) :
      (K.map (Function.Embedding.subtype (· ∈ J))).subtype (· ∈ J) = K := by
    ext b
    simp
  simp_rw [hindex]

end PointwiseAssembly

namespace RationalPointFamily

open GroupScheme Group.RelativeWeylIndexing
open Langlands.AlgebraicGeometry.PointTopology

section CuspidalClass

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) [Fintype (SimpleRoot i ν)]

local instance rationalCorollary110aProofPointTopology :
    TopologicalSpace (RationalPoint k G.X) := pointTopology

variable [LocallyCompactSpace (RationalPoint k G.X)]
  [NonarchimedeanGroup (RationalPoint k G.X)]
  (hInter : StandardLeviIntersectionStatement.{u})
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (hStandard : StandardCocharacterStatement.{u})
  (hU : ∀ A, IsClosed (unipotent i ν A : Set (RationalPoint k G.X)))
  (hM : ∀ A, IsClosed (levi i ν A : Set (RationalPoint k G.X)))

local notation "dec" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν hStandard hG hi hν

variable
  (hfl : ∀ A, ParabolicFiniteLength.{u, max (u + 1) v}
    (isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν A)
    (hU A))
  (hLfl : ∀ J, letI := (hM J).locallyCompactSpace
    ∀ K : Finset J, ParabolicFiniteLength.{u, max (u + 1) v}
      (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J K)
      ((hU (leviIndex J K)).preimage continuous_subtype_val))

omit [Fintype (SimpleRoot i ν)] [ValuativeRel k] [IsNonarchimedeanLocalField k] in
/-- The full Jacquet restriction inside `M_J`, transported to the Levi
indexed by all of `J`, has the class of the identity transport. -/
private theorem fullJacquetClass_eq (J : Finset (SimpleRoot i ν))
    (hKsJ : levi i ν (leviIndex J Finset.univ) ≤ levi i ν J)
    (hL : levi i ν (leviIndex J Finset.univ) = levi i ν J)
    (σ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν J)) (hσfl : σ.HasFiniteLength) :
    letI := (hM J).locallyCompactSpace
    FiniteLengthGrothendieckGroup.pullback (subgroupOfContinuousEquiv hKsJ).symm
        (jacquetK0.{u, max (u + 1) v} (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J Finset.univ)
          ((hU (leviIndex J Finset.univ)).preimage continuous_subtype_val)
          (hLfl J Finset.univ).2.2.1 (hLfl J Finset.univ).2.2.2
          (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl)) =
      conjugationK0 (1 : RationalPoint k G.X) (identityConjugationMembership hL.symm)
        (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl) := by
  let _ := (hM J).locallyCompactSpace
  let d := isSemidirectDecomposition_in_levi i ν hInter hG hi hν J Finset.univ
  have hN : IsClosed ((unipotent i ν (leviIndex J Finset.univ)).subgroupOf (levi i ν J) :
      Set (levi i ν J)) := (hU (leviIndex J Finset.univ)).preimage continuous_subtype_val
  let e := leviFullJacquetIso (hM J) hKsJ d (hU (leviIndex J Finset.univ)) hL σ
  let pull := (subgroupOfContinuousEquiv hKsJ).symm
  let R := (jacquetFunctor.{u, max (u + 1) v} d hN).obj σ
  have hR : R.HasFiniteLength := (hLfl J Finset.univ).2.2.1 σ hσfl
  have hP := pullbackFunctor_preservesFiniteLength pull R hR
  have hC := hasFiniteLength_of_iso e hP
  calc
    _ = FiniteLengthGrothendieckGroup.pullback pull
        (FiniteLengthGrothendieckGroup.ofRepresentation R hR) :=
      congrArg (fun x => FiniteLengthGrothendieckGroup.pullback pull x)
        (jacquetK0_ofRepresentation.{u, max (u + 1) v} d hN
          (hLfl J Finset.univ).2.2.1 (hLfl J Finset.univ).2.2.2 σ hσfl)
    _ = FiniteLengthGrothendieckGroup.ofRepresentation (SmoothRep.pullback pull R) hP :=
      FiniteLengthGrothendieckGroup.pullback_ofRepresentation pull R hR hP
    _ = FiniteLengthGrothendieckGroup.ofRepresentation _ hC :=
      FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_equiv hP hC (equivOfIso e)
    _ = _ := (conjugationK0_ofRepresentation _ _ σ hσfl hC).symm

/-- The induced Weyl identity at the full Jacquet class of an irreducible
cuspidal representation: both sides are the induced class of `σ`, by the
cuspidal induced Weyl identity applied to the elements `n * 1` and `1`. -/
private theorem inductionK0_fullJacquetClass_conjugation
    (I J : Finset (SimpleRoot i ν)) (Kt : Finset I) (n : RationalPoint k G.X)
    (hKsJ : levi i ν (leviIndex J Finset.univ) ≤ levi i ν J)
    (hMem : ∀ x : RationalPoint k G.X, x ∈ levi i ν (leviIndex I Kt) ↔
      n⁻¹ * x * n ∈ levi i ν (leviIndex J Finset.univ))
    (σ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν J)) (hσ : σ.IsIrreducible)
    (hσfl : σ.HasFiniteLength)
    (hc : IsCorollaryLeviCuspidal.{u, u, max (u + 1) v}
      (parabolic i ν) (levi i ν) (unipotent i ν) J (hM J)
      (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J) hU σ) :
    letI := (hM J).locallyCompactSpace
    inductionK0.{u, max (u + 1) v} (dec (leviIndex I Kt)) (hU (leviIndex I Kt))
        (hfl (leviIndex I Kt)).1 (hfl (leviIndex I Kt)).2.1
      (conjugationK0.{u, max (u + 1) v} n hMem
        (FiniteLengthGrothendieckGroup.pullback (subgroupOfContinuousEquiv hKsJ).symm
          (jacquetK0.{u, max (u + 1) v} (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J Finset.univ)
            ((hU (leviIndex J Finset.univ)).preimage continuous_subtype_val)
            (hLfl J Finset.univ).2.2.1 (hLfl J Finset.univ).2.2.2
            (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl)))) =
      inductionK0.{u, max (u + 1) v} (dec (leviIndex J Finset.univ))
          (hU (leviIndex J Finset.univ))
          (hfl (leviIndex J Finset.univ)).1 (hfl (leviIndex J Finset.univ)).2.1
        (FiniteLengthGrothendieckGroup.pullback (subgroupOfContinuousEquiv hKsJ).symm
          (jacquetK0.{u, max (u + 1) v} (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J Finset.univ)
            ((hU (leviIndex J Finset.univ)).preimage continuous_subtype_val)
            (hLfl J Finset.univ).2.2.1 (hLfl J Finset.univ).2.2.2
            (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl))) := by
  let _ := (hM J).locallyCompactSpace
  have hL : levi i ν (leviIndex J Finset.univ) = levi i ν J :=
    congrArg (levi i ν) (CuspidalEmbedding.leviIndex_univ J)
  have h₁ := identityConjugationMembership hL.symm
  have hn := conjugationMembership_mul (1 : RationalPoint k G.X) n h₁ hMem
  have family : Langlands.CuspidalSupport.BernsteinStandardFamily i ν :=
    ⟨hG, hi, hν, Finite.of_fintype _, dec, hU, hM,
      isSemidirectDecomposition_in_levi i ν hInter hG hi hν⟩
  have hcL := (isCorollaryLeviCuspidal_iff_isLeviCuspidal.{u, u, max (u + 1) v}
    (P := parabolic i ν) (M := levi i ν) (U := unipotent i ν) (hU := hU)
    J (hM J) (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J) σ).mp hc
  have hfl₁ : ((conjugationFunctor (1 : RationalPoint k G.X) h₁).obj σ).HasFiniteLength :=
    pullbackFunctor_preservesFiniteLength _ σ hσfl
  have hfl₂ : ((conjugationFunctor n hMem).obj
      ((conjugationFunctor (1 : RationalPoint k G.X) h₁).obj σ)).HasFiniteLength :=
    pullbackFunctor_preservesFiniteLength _ _ hfl₁
  have hfl₃ : ((conjugationFunctor (n * 1) hn).obj σ).HasFiniteLength :=
    pullbackFunctor_preservesFiniteLength _ σ hσfl
  have hcomp : conjugationK0 n hMem (conjugationK0 (1 : RationalPoint k G.X) h₁
      (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl)) =
      conjugationK0 (n * 1) hn (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl) := by
    rw [conjugationK0_ofRepresentation _ _ _ _ hfl₁,
      conjugationK0_ofRepresentation _ _ _ _ hfl₂,
      conjugationK0_ofRepresentation _ _ _ _ hfl₃]
    exact FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_equiv _ _
      (equivOfIso (conjugationFunctorCompIsoApp (1 : RationalPoint k G.X) n h₁ hMem σ))
  rw [fullJacquetClass_eq i ν hInter hG hi hν hU hM hLfl J hKsJ hL σ hσfl, hcomp]
  exact (Langlands.CuspidalSupport.inductionK0_conjugationK0_of_isLeviCuspidal.{u, max (u + 1) v}
      i ν family hfl J (leviIndex I Kt) (n * 1) hn σ hσ hσfl hcL).trans
    (Langlands.CuspidalSupport.inductionK0_conjugationK0_of_isLeviCuspidal.{u, max (u + 1) v}
      i ν family hfl J (leviIndex J Finset.univ) 1 h₁ σ hσ hσfl hcL).symm

/-- The fine-Levi induced Weyl identity at the transported Jacquet class of an
irreducible representation `σ` of `M_J` whose proper standard Jacquet modules
inside `M_J` vanish. For a proper fine index the Jacquet class is zero; for the
full index both sides are the induced class of `σ`. -/
theorem inductionK0_jacquetClass_conjugation_of_isCorollaryLeviCuspidal
    (I J : Finset (SimpleRoot i ν)) (Ks : Finset J) (Kt : Finset I)
    (n : RationalPoint k G.X)
    (hKsJ : levi i ν (leviIndex J Ks) ≤ levi i ν J)
    (hMem : ∀ x : RationalPoint k G.X, x ∈ levi i ν (leviIndex I Kt) ↔
      n⁻¹ * x * n ∈ levi i ν (leviIndex J Ks))
    (σ : SmoothRep.{0, u, max (u + 1) v} ℂ (levi i ν J)) (hσ : σ.IsIrreducible)
    (hσfl : σ.HasFiniteLength)
    (hc : IsCorollaryLeviCuspidal.{u, u, max (u + 1) v}
      (parabolic i ν) (levi i ν) (unipotent i ν) J (hM J)
      (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J) hU σ) :
    letI := (hM J).locallyCompactSpace
    inductionK0.{u, max (u + 1) v} (dec (leviIndex I Kt)) (hU (leviIndex I Kt))
        (hfl (leviIndex I Kt)).1 (hfl (leviIndex I Kt)).2.1
      (conjugationK0.{u, max (u + 1) v} n hMem
        (FiniteLengthGrothendieckGroup.pullback (subgroupOfContinuousEquiv hKsJ).symm
          (jacquetK0.{u, max (u + 1) v} (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J Ks)
            ((hU (leviIndex J Ks)).preimage continuous_subtype_val)
            (hLfl J Ks).2.2.1 (hLfl J Ks).2.2.2
            (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl)))) =
      inductionK0.{u, max (u + 1) v} (dec (leviIndex J Ks)) (hU (leviIndex J Ks))
          (hfl (leviIndex J Ks)).1 (hfl (leviIndex J Ks)).2.1
        (FiniteLengthGrothendieckGroup.pullback (subgroupOfContinuousEquiv hKsJ).symm
          (jacquetK0.{u, max (u + 1) v} (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J Ks)
            ((hU (leviIndex J Ks)).preimage continuous_subtype_val)
            (hLfl J Ks).2.2.1 (hLfl J Ks).2.2.2
            (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl))) := by
  let _ := (hM J).locallyCompactSpace
  by_cases hKs : Ks = Finset.univ
  · subst hKs
    exact inductionK0_fullJacquetClass_conjugation i ν hInter hG hi hν hStandard hU hM
      hfl hLfl I J Kt n hKsJ hMem σ hσ hσfl hc
  · have hzero : jacquetK0.{u, max (u + 1) v} (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J Ks)
        ((hU (leviIndex J Ks)).preimage continuous_subtype_val)
        (hLfl J Ks).2.2.1 (hLfl J Ks).2.2.2
        (FiniteLengthGrothendieckGroup.ofRepresentation σ hσfl) = 0 := by
      exact (jacquetK0_ofRepresentation.{u, max (u + 1) v} _ _ _ _ σ hσfl).trans
        (class_eq_zero_of_isZero _ _ (hc Ks hKs))
    simp only [hzero, map_zero]

end CuspidalClass

section InducedTerm

variable {k : Type u} [Field k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T) [Fintype (SimpleRoot i ν)]
  {CM : CoxeterMatrix (SimpleRoot i ν)}
  (cs : ActualCoxeterSystem (torusPoints i) CM)
  (hSource : PointSourceIntersectionIdentities i ν cs)
  [TopologicalSpace k]

local instance rationalCorollary110aInducedTermPointTopology :
    TopologicalSpace (RationalPoint k G.X) := pointTopology

variable [LocallyCompactSpace (RationalPoint k G.X)]
  [NonarchimedeanGroup (RationalPoint k G.X)]
  (hInter : StandardLeviIntersectionStatement.{u})
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν)
  (hU : ∀ A, IsClosed (unipotent i ν A : Set (RationalPoint k G.X)))
  (hM : ∀ A, IsClosed (levi i ν A : Set (RationalPoint k G.X)))
  (hLfl : ∀ J, letI := (hM J).locallyCompactSpace
    ∀ K : Finset J, ParabolicFiniteLength.{u, max (u + 1) v}
      (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J K)
      ((hU (leviIndex J K)).preimage continuous_subtype_val))
  (hStandard : StandardCocharacterStatement.{u})

local notation "dec" => isSemidirectDecomposition_of_standardCocharacterStatement
  i ν hStandard hG hi hν

variable
  (hfl : ∀ A, ParabolicFiniteLength.{u, max (u + 1) v}
    (isSemidirectDecomposition_of_standardCocharacterStatement i ν hStandard hG hi hν A)
    (hU A))
  (I J : Finset (SimpleRoot i ν)) (w : Weyl i) (hw : IsMinimal cs I J w)
  (n : Group.RelativeWeyl.normalizer (torusPoints i)) (hn : QuotientGroup.mk n = w)
  [ValuativeRel k] [IsNonarchimedeanLocalField k]
  (hproj : ∀ A : Finset (SimpleRoot i ν), Continuous
    (isSemidirectDecomposition_of_standardCocharacterStatement
      i ν hStandard hG hi hν A).projection)
  (hUc : ∀ A, Jacquet.Localization.IsLimitOfCompactSubgroups (unipotent i ν A))
  (hLUc : ∀ (A : Finset (SimpleRoot i ν)) (B : Finset A),
    Jacquet.Localization.IsLimitOfCompactSubgroups
      ((unipotent i ν (leviIndex A B)).subgroupOf (levi i ν A)))

include hproj hUc hLUc in
/-- Pointwise form of `pointSourceInducedGeometricTermK0_eq`: actual induction
stages reduce the induced geometric term at one class `x` to its literal source
alternating term, assuming the fine-Levi induced Weyl equation only at the
transported Jacquet class of `x`. -/
theorem pointSourceInducedGeometricTermK0_apply_eq
    (x : FiniteLengthGrothendieckGroup.{0, u, max (u + 1) v} ℂ (levi i ν J))
    (hWeyl : letI := (hM J).locallyCompactSpace
      inductionK0.{u, max (u + 1) v}
          (dec (leviIndex I (intersectionLeviIndex cs J I w⁻¹)))
          (hU (leviIndex I (intersectionLeviIndex cs J I w⁻¹)))
          (hfl (leviIndex I (intersectionLeviIndex cs J I w⁻¹))).1
          (hfl (leviIndex I (intersectionLeviIndex cs J I w⁻¹))).2.1
        (conjugationK0.{u, max (u + 1) v} (n : RationalPoint k G.X)
          (pointSourceIntersectionConjugationMembership i ν cs hSource I J w hw n hn)
          (FiniteLengthGrothendieckGroup.pullback
            (subgroupOfContinuousEquiv (levi_le_of_subset i ν hInter hG hi hν _ J
              (leviIndex_subset J (intersectionLeviIndex cs I J w)))).symm
            (jacquetK0.{u, max (u + 1) v} (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J
                (intersectionLeviIndex cs I J w))
              ((hU (leviIndex J (intersectionLeviIndex cs I J w))).preimage
                continuous_subtype_val)
              (hLfl J (intersectionLeviIndex cs I J w)).2.2.1
              (hLfl J (intersectionLeviIndex cs I J w)).2.2.2 x))) =
      inductionK0.{u, max (u + 1) v}
          (dec (leviIndex J (intersectionLeviIndex cs I J w)))
          (hU (leviIndex J (intersectionLeviIndex cs I J w)))
          (hfl (leviIndex J (intersectionLeviIndex cs I J w))).1
          (hfl (leviIndex J (intersectionLeviIndex cs I J w))).2.1
        (FiniteLengthGrothendieckGroup.pullback
          (subgroupOfContinuousEquiv (levi_le_of_subset i ν hInter hG hi hν _ J
            (leviIndex_subset J (intersectionLeviIndex cs I J w)))).symm
          (jacquetK0.{u, max (u + 1) v} (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J
              (intersectionLeviIndex cs I J w))
            ((hU (leviIndex J (intersectionLeviIndex cs I J w))).preimage
              continuous_subtype_val)
            (hLfl J (intersectionLeviIndex cs I J w)).2.2.1
            (hLfl J (intersectionLeviIndex cs I J w)).2.2.2 x)))
    (hs : GeometricSourceDecomposition (parabolic i ν) (levi i ν) (unipotent i ν) I J n)
    (ht : GeometricTargetDecomposition (parabolic i ν) (levi i ν) (unipotent i ν) I J n) :
    pointSourceInducedGeometricTermK0.{u, v}
        i ν cs hSource hInter hG hi hν hU hM hLfl hStandard hfl
        I J w hw n hn hs ht x =
      inducedLeviAlternatingTerm.{u, u, max (u + 1) v}
        (parabolic i ν) (levi i ν) (unipotent i ν) dec hU hfl hM J
        (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J)
        (hLfl J) (intersectionLeviIndex cs I J w) x := by
  let _ := (hM J).locallyCompactSpace
  let _ := (hM I).locallyCompactSpace
  have hS := standardInductionStagesIso.{u, v}
    i ν hInter hG hi hν hStandard hU hproj hUc
    J (intersectionLeviIndex cs I J w) (hM J)
    (hLUc J (intersectionLeviIndex cs I J w))
  have hT := standardInductionStagesIso.{u, v}
    i ν hInter hG hi hν hStandard hU hproj hUc
    I (intersectionLeviIndex cs J I w⁻¹) (hM I)
    (hLUc I (intersectionLeviIndex cs J I w⁻¹))
  have hterm := inducedStandardIntersectionTermK0_apply_eq.{u, u, max (u + 1) v}
    (parabolic i ν) (levi i ν) (unipotent i ν) dec hU hfl hM
    I J (intersectionLeviIndex cs I J w) (intersectionLeviIndex cs J I w⁻¹)
    (n : RationalPoint k G.X)
    (levi_le_of_subset i ν hInter hG hi hν _ J
      (leviIndex_subset J (intersectionLeviIndex cs I J w)))
    (levi_le_of_subset i ν hInter hG hi hν _ I
      (leviIndex_subset I (intersectionLeviIndex cs J I w⁻¹)))
    (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J)
    (isSemidirectDecomposition_in_levi i ν hInter hG hi hν I
      (intersectionLeviIndex cs J I w⁻¹))
    (pointSourceIntersectionConjugationMembership i ν cs hSource I J w hw n hn)
    (hLfl J)
    ⟨(hLfl I (intersectionLeviIndex cs J I w⁻¹)).1,
      (hLfl I (intersectionLeviIndex cs J I w⁻¹)).2.1⟩ hS hT x hWeyl
  unfold pointSourceInducedGeometricTermK0
  rw [geometricTermK0_eq_standard_of_pointSource.{u, v}
    i ν cs hSource hInter hG hi hν hU hM hLfl I J w hw n hn hs ht
    (geometricTermFiniteLength_of_pointSource.{u, v}
      i ν cs hSource hInter hG hi hν hU hM hLfl I J w hw n hn hs ht)]
  exact hterm

end InducedTerm

section Corollary

open Classical

/-- Aubert's Corollary 1.10(a) on the actual rational-point family: for an
irreducible representation `σ` of a standard Levi `M_J` whose proper standard
Jacquet modules inside `M_J` vanish, `D_G [i_J σ] = (-1)^|J| [i_J σ]`. -/
theorem rationalCorollary110aStatement_proof : RationalCorollary110aStatement.{u, v} := by
  intro k _ _ _ _ G hG T i hi
  let _ := hG.isAffineHom
  let _ := hi.isSplitSubtorus.mono
  let _ : TopologicalSpace (RationalPoint k G.X) := pointTopology
  intro _ _ _ ν hν hStandard hInter hRoots hU hM hP hproj hUc hiFl hrFl J σ hσ hc _
  let _ := simpleRelativeRootFintype i hRoots hi.isSplitSubtorus.1 ν
  obtain ⟨hN, hZ⟩ := rationalWeylComparison k G hG T i hi
  let c := rootSpanPointCoxeterData i ν hN hZ hG hi hRoots hν
  let _ : Finite (Weyl i) := c.finiteWeyl
  let _ : Fintype (Weyl i) := Fintype.ofFinite _
  have hSimple := positiveSimpleReflectionComparison_of_rootLength
    i ν hN hZ c.system hi.isSplitSubtorus.1 hRoots hν c.rootLength
  have hSource := pointSourceIntersectionIdentities
    i ν hN hZ c.system hStandard hG hi hν hInter c.rootLength hSimple
  let dec := isSemidirectDecomposition_of_standardCocharacterStatement
    i ν hStandard hG hi hν
  let fl := standardParabolicFiniteLength.{u, v}
    i ν hStandard hG hi hν hU hP hproj hUc hiFl hrFl
  have hLproj := continuous_standardLeviProjection i ν hStandard hInter hG hi hν hproj
  have hLUc : ∀ (A : Finset (SimpleRoot i ν)) (B : Finset A),
      Jacquet.Localization.IsLimitOfCompactSubgroups
        ((unipotent i ν (leviIndex A B)).subgroupOf (levi i ν A)) :=
    fun A B => isLimitOfCompactSubgroups_subgroupOf _ _ (hM A) (hUc (leviIndex A B))
  have hiLFl := fun A B => (rationalLeviFiniteLengthStatement k G hG T i hi ν hν hStandard
    hInter hU hP hproj hUc hiFl hrFl hM A B).1
  have hrLFl := fun A => standardLeviJacquet_preservesFiniteLength.{u, v}
    i ν hInter hG hi hν hStandard hU hproj hUc hiFl hrFl A (hM A)
  let flL := fun A => standardLeviParabolicFiniteLength.{u, v}
    i ν hInter hG hi hν hU hP A (hM A) (hLproj A) (hLUc A) (hiLFl A) (hrLFl A)
  let geom := geometricIntersectionDecompositions_of_pointSource
    i ν c.system hSource hInter hG hi hν
  let termFl := fun I J w hw n hn =>
    geometricTermFiniteLength_of_pointSource.{u, v}
      i ν c.system hSource hInter hG hi hν hU hM flL I J w hw n hn
        (geom I J w hw n hn).1 (geom I J w hw n hn).2
  have hE := rationalGeometricK0Expansion.{u, v} k G hG T i hi ν hν hStandard hRoots
    hU hP hproj hUc hiFl hrFl hM hN hZ c.matrix c.system
      c.rootLength hSimple c.leviWeyl geom termFl
  let lift : Weyl i → Group.RelativeWeyl.normalizer (torusPoints i) :=
    fun w => Classical.choose (QuotientGroup.mk_surjective w)
  have hlift : ∀ w, QuotientGroup.mk (lift w) = w :=
    fun w => Classical.choose_spec (QuotientGroup.mk_surjective w)
  refine (inductionCompatibility_apply_of_geometricExpansion.{u, u, max (u + 1) v}
    (parabolic i ν) (levi i ν) (unipotent i ν) dec hU fl hM
    (torusPoints i) c.system geom termFl hE J lift hlift
    (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J) (flL J)
    (FiniteLengthGrothendieckGroup.ofObject σ) (fun I w => ?_)).trans ?_
  · let hw := (mem_minimalReps c.system I J w).mp w.property
    have hFine := inductionK0_jacquetClass_conjugation_of_isCorollaryLeviCuspidal
      i ν hInter hG hi hν hStandard hU hM fl flL I J
      (intersectionLeviIndex c.system I J w) (intersectionLeviIndex c.system J I w⁻¹)
      ((lift w : Group.RelativeWeyl.normalizer (torusPoints i)) : RationalPoint k G.X)
      (levi_le_of_subset i ν hInter hG hi hν _ J
        (leviIndex_subset J (intersectionLeviIndex c.system I J w)))
      (pointSourceIntersectionConjugationMembership i ν c.system hSource I J w hw
        (lift w) (hlift w))
      σ.val hσ σ.property hc
    simpa only [pointSourceInducedGeometricTermK0, inducedGeometricTerm,
      intersectionLeviIndex] using
      pointSourceInducedGeometricTermK0_apply_eq
        i ν c.system hSource hInter hG hi hν hU hM flL hStandard fl
        I J w hw (lift w) (hlift w) hproj hUc hLUc
        (FiniteLengthGrothendieckGroup.ofObject σ) hFine
        (geom I J w hw (lift w) (hlift w)).1 (geom I J w hw (lift w) (hlift w)).2
  · rw [leviAlternatingOperator_ofObject_of_isCorollaryLeviCuspidal
      (parabolic i ν) (levi i ν) (unipotent i ν) J (dec J) (hM J)
      (isSemidirectDecomposition_in_levi i ν hInter hG hi hν J) hU (flL J) σ hc, map_zsmul]

end Corollary

end RationalPointFamily

end Langlands.Aubert.General
