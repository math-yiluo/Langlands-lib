import Langlands.Covering.KazhdanPatterson.KPIrreducibilityCriterionStatement
import Langlands.Covering.KazhdanPatterson.KPReversedInductionQuotient
import Langlands.Covering.KazhdanPatterson.KPCoverParabolicReversal
import Langlands.Representation.Aubert.General.InductionLimits
import Langlands.Representation.Aubert.General.JacquetCokernelTransport
import Langlands.Representation.Category.ExactFunctor
import Langlands.Representation.Category.RenardFinitenessProof
import Langlands.Representation.Filtration.MultiplicityAdditivityProof
import Langlands.Representation.Induction.ClosedSemidirectDecomposition
import Langlands.Representation.Smooth.ConstituentSupport
import Langlands.Representation.Smooth.RenardIrreducibleExistenceProof

/-! # Proof of the irreducibility criterion of Kaplan, Lapid and Zou, Lemma 5.4

The counting argument of Kaplan, Lapid and Zou, Lemma 5.4 (after Mínguez and Sécherre,
Lemme 2.5), is proved first for any exact functor between smooth categories. It is then
applied to the normalized Jacquet functor of the covered standard parabolic of a block shape.
Frobenius reciprocity detects the inducing representation in the Jacquet module of every
nonzero subrepresentation of the standard induction, and the open-cell detection
`kpUpperJacquet_hasOppositeInducingSubobject` detects it in the Jacquet module of every
nonzero quotient of the opposite induction. -/

noncomputable section

namespace Langlands.SmoothRep

open CategoryTheory

universe uG uH uV

variable {G : Type uG} [Group G] [TopologicalSpace G] {H : Type uH} [Group H] [TopologicalSpace H]

/-- An irreducible subquotient has positive multiplicity in every composition series. -/
theorem one_le_of_isSubquotient_of_multiplicity {X T : SmoothRep.{0, uH, uV} ℂ H}
    (hT : T.IsIrreducible) (hTX : IsSubquotient T X) {m : ℕ}
    (hm : HasJordanHolderMultiplicity X.obj T.obj m) : 1 ≤ m := by
  have hfin : X.HasFiniteLength := by
    obtain ⟨r, s, hs, -⟩ := hm
    exact LengthCriterionProof.isFiniteLength_of_hasCompositionSeriesLength ⟨s, hs⟩
  let M : FiniteLengthObject ℂ H := ⟨X, hfin⟩
  have heq := HasJordanHolderMultiplicity.unique
    (IrreducibleGrothendieckProof.compositionMultiplicity_witness M T) hm
  have hpos := (compositionMultiplicity_pos_iff_isSubquotient M T hT).mpr hTX
  omega

/-- The counting argument of Kaplan, Lapid and Zou, Lemma 5.4, for an exact functor `J`. Let
`π` be a nonzero representation of finite length with an injection into `I`, and let the
irreducible `T` occur exactly once in a composition series of `J I`. If `T` is a subquotient of
`J V` for every nonzero subrepresentation `V` of `π`, and of `J W` for every nonzero quotient
`W` of `π`, then `π` is irreducible. -/
theorem isIrreducible_of_exactImage_multiplicity_one
    (J : SmoothRep.{0, uG, uV} ℂ G ⥤ SmoothRep.{0, uH, uV} ℂ H)
    (hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J)
    {π I : SmoothRep.{0, uG, uV} ℂ G} {T : SmoothRep.{0, uH, uV} ℂ H}
    (hT : T.IsIrreducible) [Nontrivial π] (hπ : π.HasFiniteLength)
    (j : π ⟶ I) (hj : Function.Injective (hom j))
    (hI : HasJordanHolderMultiplicity (J.obj I).obj T.obj 1)
    (hsub : ∀ (V : SmoothRep.{0, uG, uV} ℂ G) (i : V ⟶ π), Function.Injective (hom i) →
      Nontrivial V → IsSubquotient T (J.obj V))
    (hquot : ∀ (W : SmoothRep.{0, uG, uV} ℂ G) (q : π ⟶ W), Function.Surjective (hom q) →
      Nontrivial W → IsSubquotient T (J.obj W)) :
    π.IsIrreducible := by
  by_contra hirr
  obtain ⟨V, hV, ⟨i, hi⟩⟩ :=
    RenardIrreducibleExistence.exists_irreducible_subrepresentation_of_finiteLength π
      ((renardFiniteLength_iff π).mpr hπ)
  have hex := isShortExact_cokernelπ i hi
  have hWnt : Nontrivial (cokernel i) := by
    by_contra hW
    have : Subsingleton (cokernel i) := not_nontrivial_iff_subsingleton.mp hW
    have hisurj : Function.Surjective (hom i) := by
      intro x
      have hx : x ∈ LinearMap.ker (hom (cokernelπ i)).toLinearMap := Subsingleton.elim _ _
      rw [← hex.2.2] at hx
      exact hx
    exact hirr (isIrreducible_of_equiv ((hom i).ofBijective ⟨hi, hisurj⟩) hV)
  have hVnt : Nontrivial V := by
    let : V.representation.IsIrreducible := hV
    exact CuspidalSupport.nontrivial_of_isIrreducible V.representation
  have hTV := hsub V i hi hVnt
  have hTW := hquot (cokernel i) (cokernelπ i) hex.2.1 hWnt
  have hexj := isShortExact_cokernelπ j hj
  obtain ⟨h1, h2, h3⟩ := hJ V π (cokernel i) i (cokernelπ i) hi hex.2.1 hex.2.2
  obtain ⟨k1, k2, k3⟩ := hJ π I (cokernel j) j (cokernelπ j) hj hexj.2.1 hexj.2.2
  obtain ⟨a, b, ha, -, hab⟩ := jordanHolderShortExactDecomposition ℂ H
    (J.obj π).obj (J.obj I).obj (J.obj (cokernel j)).obj T.obj
    (hom (J.map j)) (hom (J.map (cokernelπ j))) k1 k3 k2 1 hI
  obtain ⟨c, d, hc, hd, hcd⟩ := jordanHolderShortExactDecomposition ℂ H
    (J.obj V).obj (J.obj π).obj (J.obj (cokernel i)).obj T.obj
    (hom (J.map i)) (hom (J.map (cokernelπ i))) h1 h3 h2 a ha
  have := one_le_of_isSubquotient_of_multiplicity hT hTV hc
  have := one_le_of_isSubquotient_of_multiplicity hT hTW hd
  omega

end Langlands.SmoothRep

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Aubert.General
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Lemma 5.4, for the composition `(r)`: a nonzero genuine
representation of finite length of the cover that is a subrepresentation of the standard
induction of an irreducible `τ` and a quotient of its opposite induction is irreducible when
`τ` occurs once in the Jacquet module of the standard induction. -/
theorem kpIrreducibilityCriterion : KPIrreducibilityCriterionStatement.{u} := by
  intro F _ _ _ _ r n σ D hn ε B τ π I Ī hτ hπnt hπfin hsub hquot hmult
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : LocallyCompactSpace (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_locallyCompactSpace F r
  let : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let S := kpParabolicTriple σ D hn B
  let T := kpOppositeParabolicTriple σ D hn B
  let dS := S.isSemidirectDecomposition
  let dT := T.isSemidirectDecomposition
  let A : SmoothRep.{0, u, u} ℂ S.M := τ.obj
  have hA : A.IsIrreducible := hτ
  let J := jacquetFunctor.{u, u} dS S.closed_U
  have hJ : Derivative.Mirabolic.MapsShortExactIntertwiners J :=
    jacquetFunctor_mapsShortExactIntertwiners dS S.closed_U
      (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B)
  have hδS := isUnimodularModulus_of_isLimitOfCompactSubgroups S.U S.closed_U
    (kpParabolic_radical_isLimitOfCompactSubgroups σ D hn B)
  obtain ⟨w, hw⟩ := projection_surjective σ (B.reverseMatrix F)
  have hδT := isUnimodularModulus_of_isLimitOfCompactSubgroups T.U T.closed_U
    (kpOppositeParabolic_radical_isLimitOfCompactSubgroups σ D hn B w hw)
  let Ind := normalizedInductionFunctor.{u, u} dS S.closed_U
  let eS := (ClosedSemidirect.trivialRadicalCharacter S).normalizedInductionIso dS rfl hδS A
  let eT := (ClosedSemidirect.trivialRadicalCharacter T).normalizedInductionIso dT rfl hδT A
  let adj := firstAdjointnessAdjunction.{u, u} dS S.closed_U hδS
  have : Ind.IsRightAdjoint := ⟨_, ⟨adj⟩⟩
  have : Nontrivial π.obj := hπnt
  let : A.representation.IsIrreducible := hA
  obtain ⟨j, hj⟩ := hsub
  obtain ⟨p, hp⟩ := hquot
  refine SmoothRep.isIrreducible_of_exactImage_multiplicity_one J hJ hA hπfin j hj hmult ?_ ?_
  · intro V i hi hV
    let f : V ⟶ Ind.obj A := i ≫ j ≫ eS.hom
    have heS : Function.Injective (SmoothRep.hom eS.hom) := by
      intro x y hxy
      have hx : SmoothRep.hom eS.inv (SmoothRep.hom eS.hom x) = x :=
        congrArg (fun g => SmoothRep.hom g x) eS.hom_inv_id
      have hy : SmoothRep.hom eS.inv (SmoothRep.hom eS.hom y) = y :=
        congrArg (fun g => SmoothRep.hom g y) eS.hom_inv_id
      rw [← hx, ← hy, hxy]
    have hf : Function.Injective (SmoothRep.hom f) := heS.comp (hj.comp hi)
    have hf0 : f ≠ 0 := by
      intro h
      exact LinearMap.ne_zero_of_injective hf
        (congrArg (fun g => (SmoothRep.hom g).toLinearMap) h)
    let q := (adj.homEquiv V A).symm f
    have hq0 : SmoothRep.hom q ≠ 0 := by
      intro hq
      have hq' : q = 0 := congrArg (fun g => SmoothRep.ofHom g) hq
      have h := (adj.homEquiv V A).apply_symm_apply f
      change (adj.homEquiv V A) q = f at h
      rw [hq', Adjunction.homEquiv_unit] at h
      exact hf0 (by simpa only [Functor.map_zero, Limits.comp_zero] using h.symm)
    exact SmoothRep.isSubquotient_iff_exists.mpr
      ⟨_, 𝟙 _, q, Function.injective_id,
        (Representation.IsIrreducible.surjective_or_eq_zero (SmoothRep.hom q)).resolve_right hq0⟩
  · intro W q hq hW
    let q' := eT.inv ≫ p ≫ q
    have hq'surj : Function.Surjective (SmoothRep.hom q') := by
      intro z
      obtain ⟨b, rfl⟩ := hq z
      obtain ⟨a, rfl⟩ := hp b
      refine ⟨SmoothRep.hom eT.hom a, ?_⟩
      have ha : SmoothRep.hom eT.inv (SmoothRep.hom eT.hom a) = a :=
        congrArg (fun g => SmoothRep.hom g a) eT.hom_inv_id
      change SmoothRep.hom q (SmoothRep.hom p (SmoothRep.hom eT.inv (SmoothRep.hom eT.hom a))) = _
      rw [ha]
    have hq' : q' ≠ 0 := by
      intro h
      have h0 : (SmoothRep.hom q').toLinearMap = 0 :=
        congrArg (fun g => (SmoothRep.hom g).toLinearMap) h
      obtain ⟨x, y, hxy⟩ := exists_pair_ne W
      obtain ⟨a, rfl⟩ := hq'surj x
      obtain ⟨b, rfl⟩ := hq'surj y
      apply hxy
      have ha := LinearMap.congr_fun h0 a
      have hb := LinearMap.congr_fun h0 b
      exact ha.trans hb.symm
    exact kpUpperJacquet_hasOppositeInducingSubobject σ D hn B A hA W q' hq'

end Langlands.KazhdanPatterson
