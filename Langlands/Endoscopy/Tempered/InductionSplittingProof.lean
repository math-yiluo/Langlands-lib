import Langlands.Endoscopy.Tempered.InductionSplittingStatement
import Langlands.Representation.Aubert.General.RationalStandardParabolicTransport
import Langlands.Representation.Aubert.General.RationalStandardInductionNonzero
import Langlands.Representation.Aubert.General.RationalParabolicModulusProof
import Langlands.Representation.Aubert.General.DynamicInductionFiniteLength
import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Unitary.AdmissibleSemisimplicityProof
import Langlands.Representation.Smooth.IrreducibleRealization
import Langlands.BruhatTits.Parabolic.QuotientCompactProof
import Mathlib.LinearAlgebra.DFinsupp

/-! # Splitting the actual normalized induction at a finite place -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.Endoscopy.Tempered

open GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Aubert.General Aubert.General.RationalPointFamily GenericIntertwining

universe u v

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
/-- A finite-length admissible semisimple object has an occurrence splitting. -/
theorem nonempty_splitting_of_semisimple {G : Type u} [Group G] [TopologicalSpace G]
    (A : SmoothRep.{0,u,v} ℂ G) (ha : A.IsAdmissible) (hl : A.HasFiniteLength)
    (hs : A.representation.IsSemisimpleRepresentation) :
    Nonempty (Splitting.{u,v,v,0} A.representation) := by
  classical
  let R := MonoidAlgebra ℂ G
  let : IsSemisimpleModule R A.representation.asModule :=
    (Representation.isSemisimpleRepresentation_iff_isSemisimpleModule_asModule _).mp hs
  let : IsNoetherian R A.representation.asModule :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp hl).1
  obtain ⟨n, S, e, hS⟩ :=
    IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp R A.representation.asModule
  let B (i : Fin n) := SmoothRep.subrepresentation A (Subrepresentation.ofSubmodule' (S i))
  let E (i : Fin n) : (B i).representation.asModule ≃ₗ[R] S i :=
    LinearEquiv.ofBijective
      ((Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (SmoothRep.hom (SmoothRep.subtype A (Subrepresentation.ofSubmodule' (S i))))).codRestrict
          (S i) (fun v => v.property))
      ⟨fun _ _ h => Subtype.ext (congrArg Subtype.val h),
        fun v => ⟨⟨v.val, v.property⟩, rfl⟩⟩
  let p (i : Fin n) : A.representation.IntertwiningMap (B i).representation :=
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
      ((E i).symm.toLinearMap.comp ((DFinsupp.lapply i).comp e.toLinearMap))
  let j (i : Fin n) : (B i).representation.IntertwiningMap A.representation :=
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).symm
      (e.symm.toLinearMap.comp ((DFinsupp.lsingle i).comp (E i).toLinearMap))
  have hj (i : Fin n) (x : B i) : p i (j i x) = x := by
    change (E i).symm (e (e.symm (DFinsupp.single i (E i x))) i) = x
    rw [e.apply_symm_apply, DFinsupp.single_eq_same, (E i).symm_apply_apply]
  refine ⟨{ I := Fin n, V := fun i => B i, rep := fun i => (B i).representation,
            adm := fun i => isAdmissible_of_injective (j i)
              (Function.LeftInverse.injective (f := j i) (g := p i) (hj i)) ha,
            irr := fun i => (Representation.irreducible_iff_isSimpleModule_asModule _).mpr
              ((E i).isSimpleModule_iff.mpr (hS i)),
            inc := j, proj := p, retract := hj, orthogonal := ?_, total := ?_ }⟩
  · intro a b hab y
    change (E a).symm (e (e.symm (DFinsupp.single b (E b y))) a) = 0
    rw [e.apply_symm_apply, DFinsupp.single_eq_of_ne hab, map_zero]
  · intro y
    change ∑ i, e.symm (DFinsupp.single i (E i ((E i).symm (e y i)))) = y
    simp_rw [LinearEquiv.apply_symm_apply]
    rw [← map_sum]
    apply e.injective
    rw [e.apply_symm_apply]
    ext i
    rw [DFinsupp.finsetSum_apply, Finset.sum_eq_single i]
    · rw [DFinsupp.single_eq_same]
    · exact fun b _ h => DFinsupp.single_eq_of_ne h.symm
    · simp

private theorem compactRepresentatives {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] (P : Subgroup G)
    [CompactSpace (Induction.LeftQuotient P)] :
    ∃ C : Set G, IsCompact C ∧ ∀ x, ∃ p : P, ∃ y ∈ C, (p : G) * y = x := by
  obtain ⟨K, hK, -⟩ := compactOpenCofinal_of_nonarchimedean G ⊤
  obtain ⟨s, hs⟩ := Induction.exists_finset_doubleCoset_cover P K
  refine ⟨(s : Set G) * (K : Set G), s.finite_toSet.isCompact.mul hK, fun x => ?_⟩
  obtain ⟨t, ht, p, hp, k, hk, hx⟩ := hs x
  exact ⟨⟨p, hp⟩, t * k, ⟨t, ht, k, hk, rfl⟩, (mul_assoc p t k).symm.trans hx.symm⟩

set_option maxHeartbeats 1200000 in
/-- Apply compactness, modulus comparison and finite length on the same rational group. -/
theorem inductionSplitting : InductionSplittingStatement.{u,v} := by
  intro k _ _ _ _ G hG T i hi
  let := hG.isAffineHom
  let : TopologicalSpace (RationalPoint k G.X) := pointTopology
  intro _ _ _ ν hν I P
  have hP := isClosed_standard_parabolic i ν standardCocharacter hG hi hν I
  have hm := continuous_standard_projection i ν standardCocharacter hG hi hν I
  let : CompactSpace (Induction.LeftQuotient P.P) :=
    compactSpace_leftQuotient_parabolic i ν BruhatTits.dynamicParabolicQuotientCompact
      standardCocharacter hG hi hν I
  let : LocallyCompactSpace P.P := hP.locallyCompactSpace
  refine ⟨hP, compactRepresentatives P.P, ?_⟩
  intro V _ _ π ha hiπ hu
  let σ := SmoothRep.of π ha.1
  let A := (normalizedInductionFunctor P.split P.closed).obj σ
  have hA : A.IsAdmissible := normalizedInductionFunctor_obj_isAdmissible
    P.split P.closed hm σ ha
  refine ⟨isSmooth_comp P.split.projection hm ha.1, hA, ?_⟩
  have hl : A.HasFiniteLength := standard_induction_preservesFiniteLength i ν
    standardCocharacter hG hi hν dynamicInductionFiniteLength I P.closed σ
    (SmoothRep.hasFiniteLength_of_isIrreducible (A := σ) hiπ)
  obtain ⟨hambient, hmod⟩ := rationalParabolicModulus k G hG T i hi ν hν
    standardCocharacter I P.closed hP hm
  borelize (RationalPoint k G.X)
  have hunit : IsUnitarizable A.representation :=
    normalizedInductionFunctor_obj_isUnitarizable_of_compactSpace
      P.split P.closed hP hambient hmod σ hu
  exact nonempty_splitting_of_semisimple A hA hl
    (admissibleUnitarySemisimplicity _ (compactOpenCofinal_of_nonarchimedean _)
      A A.representation hA hunit)

end Langlands.Endoscopy.Tempered
