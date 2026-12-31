import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedStatement
import Langlands.Representation.Exponents.TemperedSufficiency
import Langlands.Representation.Exponents.NormalizedTemperedCentralCharacterProof
import Langlands.Representation.Exponents.NormalizedTemperedSubrepresentation
import Langlands.Representation.Exponents.NormalizedTemperedQuotient
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.Category.Subquotients
import Langlands.Representation.Aubert.General.AlternatingOperator
import Mathlib.LinearAlgebra.DFinsupp

/-! # Analytic temperedness of irreducible subquotients and normalized exponents -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry MeasureTheory

namespace Langlands.SmoothRep

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- In a semisimple representation, a nonzero coinvariant class is detected
by a surjection onto an irreducible smooth summand. -/
theorem exists_irreducible_projection_coinvariants_ne_zero
    {G : Type u} [Group G] [TopologicalSpace G]
    (A : SmoothRep.{0,u,v} ℂ G) (hA : A.representation.IsSemisimpleRepresentation)
    (N : Subgroup G) (v : A) (hne : Jacquet.Localization.mk A.representation N 1 v ≠ 0) :
    ∃ B : SmoothRep.{0,u,v} ℂ G, B.IsIrreducible ∧
      ∃ q : A.representation.IntertwiningMap B.representation, Function.Surjective q ∧
        Jacquet.Localization.mk B.representation N 1 (q v) ≠ 0 := by
  classical
  let R := MonoidAlgebra ℂ G
  let : IsSemisimpleModule R A.representation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule A.representation).mp hA
  obtain ⟨s, e, -, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R A.representation.asModule
  let S (i : s) := Subrepresentation.ofSubmodule' i.val
  let B (i : s) := subrepresentation A (S i)
  let E (i : s) : (B i).representation.asModule ≃ₗ[R] i.val :=
    LinearEquiv.ofBijective
      ((Representation.IntertwiningMap.equivLinearMapAsModule _ _ (hom (subtype A (S i)))).codRestrict
        i.val (fun v => v.property))
      ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h),
        fun v => ⟨⟨v.val, v.property⟩, rfl⟩⟩
  have hB (i : s) : (B i).IsIrreducible :=
    (Representation.irreducible_iff_isSimpleModule_asModule _).mpr ((E i).isSimpleModule_iff.mpr (hs i))
  let q (i : s) : A ⟶ B i := ofHom <|
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
      ((E i).symm.toLinearMap.comp ((DFinsupp.lapply i).comp e.toLinearMap))
  let j (i : s) : B i ⟶ A := ofHom <|
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
      (e.symm.toLinearMap.comp ((DFinsupp.lsingle i).comp (E i).toLinearMap))
  have hqj (i : s) (x : B i) : hom (q i) (hom (j i) x) = x := by
    change (E i).symm (e (e.symm (DFinsupp.single i (E i x))) i) = x
    rw [e.apply_symm_apply, DFinsupp.single_eq_same, (E i).symm_apply_apply]
  have hqsur (i : s) : Function.Surjective (hom (q i)) := fun x => ⟨hom (j i) x, hqj i x⟩
  let l := (e v).support
  have hv : ∑ i ∈ l, hom (j i) (hom (q i) v) = v := by
    change ∑ i ∈ l, e.symm (DFinsupp.single i (E i ((E i).symm (e v i)))) = v
    simp_rw [LinearEquiv.apply_symm_apply]
    rw [← map_sum]
    change e.symm ((e v).sum DFinsupp.single) = v
    rw [DFinsupp.sum_single, e.symm_apply_apply]
  have hex : ∃ i, Jacquet.Localization.mk (B i).representation N 1 (hom (q i) v) ≠ 0 := by
    by_contra! h
    apply hne
    rw [← hv, map_sum]
    apply Finset.sum_eq_zero
    intro i _
    have hn : (⊥ : Subgroup G) ≤ Subgroup.normalizer N := bot_le
    let F := Jacquet.Localization.map N 1 ⊥ hn
      (Jacquet.Localization.isInvariant_one _ _ _) (hom (j i))
    change F (Jacquet.Localization.mk (B i).representation N 1 (hom (q i) v)) = 0
    rw [h i, map_zero]
  obtain ⟨i, hi⟩ := hex
  exact ⟨B i, hB i, hom (q i), hqsur i, hi⟩

end Langlands.SmoothRep

open scoped CategoryTheory.MonObj

namespace Langlands.Aubert.General.RepresentedParabolic

open GroupScheme

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance analyticCriterionPointTopology : TopologicalSpace (rationalPoints G) :=
  RationalPointFamily.pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]

/-- Every generalized exponent of a semisimple representation occurs on
some irreducible quotient, so the cone condition can be checked there. -/
theorem isNormalizedExponentTempered_of_semisimple_quotients (hG : IsConnectedReductive G)
    (π : SmoothRep.{0,u,v} ℂ (rationalPoints G)) (hπ : π.IsAdmissible)
    (hs : π.representation.IsSemisimpleRepresentation)
    (hq : ∀ (τ : SmoothRep.{0,u,v} ℂ (rationalPoints G))
      (q : π.representation.IntertwiningMap τ.representation),
      Function.Surjective q → τ.IsIrreducible → IsNormalizedExponentTempered hG τ) :
    IsNormalizedExponentTempered hG π := by
  have := hG.smooth
  refine ⟨hπ, ?_⟩
  intro P M A p l a hp hl ha
  refine ⟨parabolicRootPresentationExistence k G hG P M A p l a hp hl ha, ?_⟩
  intro pres U r hr hmul χ hχ
  let W := normalizedJacquetWeightSpace p l r hp hl hr hmul ha π χ
  have hw : W.toSubmodule ≠ ⊥ := fun h => hχ.2 (Subrepresentation.toSubmodule_injective h)
  obtain ⟨x, hx, hx0⟩ := W.toSubmodule.ne_bot_iff.mp hw
  let N := pointImage (r ≫ p)
  obtain ⟨v, hv⟩ := Jacquet.Localization.mk_surjective π.representation N 1 x
  have hv0 : Jacquet.Localization.mk π.representation N 1 v ≠ 0 := hv.symm ▸ hx0
  obtain ⟨τ, hirr, q, hsur, hn⟩ :=
    π.exists_irreducible_projection_coinvariants_ne_zero hs N v hv0
  apply ((hq τ q hsur hirr).2 P M A p l a hp hl ha).2 pres U r hr hmul χ
  refine ⟨hχ.1, ?_⟩
  let F := jacquetIntertwining r hp hl hr hmul q
  have hx' := map_mem_generalizedWeightSpace (splitComponentPointsMap (l ≫ p) a)
    χ (splitComponentPointsMap_mem_center (l ≫ p) ha) F hx
  change F x ∈ normalizedJacquetWeightSpace p l r hp hl hr hmul ha τ χ at hx'
  intro hbot
  rw [show normalizedJacquetWeightSpace p l r hp hl hr hmul ha τ χ = ⊥ from hbot] at hx'
  apply hn
  change F (Jacquet.Localization.mk π.representation N 1 v) = 0
  rw [hv]
  exact hx'

/-- The normalized exponent criterion, with analytic temperedness tested
on every irreducible smooth subquotient and Haar measure on the full central quotient. -/
theorem normalizedExponentAnalyticTempered : NormalizedExponentAnalyticTemperedStatement.{v} := by
  intro F _ _ _ _ _ _ G hG
  have := hG.isAffineHom
  let : TopologicalSpace (rationalPoints G) := RationalPointFamily.pointTopology
  intro _ _ π hadm _ hunit
  let : MeasurableSpace (rationalPoints G ⧸ Subgroup.center _) := borel _
  let : BorelSpace (rationalPoints G ⧸ Subgroup.center _) := ⟨rfl⟩
  constructor
  · intro ht B τ i p hi hp hirr
    have hB := ht.of_injective_intertwining i hi
    have hτ := hB.of_surjective_intertwining p hp
    let := hirr
    have : Nontrivial τ := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (rationalPoints G))
      τ.representation.asModule
    obtain ⟨ω, ⟨hlc, hact⟩, -⟩ := admissibleSchur_centralCharacter τ.representation
      hτ.isAdmissible hirr
    have hnorm := normalizedTemperedCentralCharacter F G hG τ ω hτ hact
    exact tempered_of_isNormalizedExponentTempered hG τ hτ
      ⟨ω, hlc.isOpen_fiber 1, hnorm, hact⟩ Measure.haar
  · intro h
    have hs := admissibleUnitarySemisimplicity (rationalPoints G)
      (compactOpenCofinal_of_nonarchimedean _) _ π.representation hadm hunit
    apply isNormalizedExponentTempered_of_semisimple_quotients hG π hadm hs
    intro τ q hq hirr
    exact isNormalizedExponentTempered_of_tempered Measure.haar hG τ
      (h π τ (Representation.IntertwiningMap.id π.representation) q
        Function.injective_id hq hirr)

end Langlands.Aubert.General.RepresentedParabolic
