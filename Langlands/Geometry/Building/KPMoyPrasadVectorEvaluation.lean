import Langlands.BruhatTits.IntegralModels.WeilCongruenceLieEvaluationProof
import Langlands.GroupScheme.IntegralModel.CongruenceLiePrincipalEvaluation
import Langlands.GroupScheme.IntegralModel.SeparableDepthCongruence
import Langlands.GroupScheme.IntegralModel.VectorModelLieLattice

/-! # The congruence comparison in matrix vector coordinates -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {d : ℕ}

local notation "V" => VectorGroup.groupScheme (CommRingCat.of R) d
local notation "W" => VectorGroup.groupScheme (CommRingCat.of K) d

local instance : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of K) d).X.hom :=
  vectorGroup_isAffineHom _ _

omit [IsDomain R] [IsLocalRing R] in
private theorem affineCoordinates_of_section (x : rationalPoints V) (j : Fin d) :
    (Scheme.ΓSpecIso (CommRingCat.of R)).hom
      ((VectorGroup.coordinates (CommRingCat.of R) d _
        (AffineWeil.sectionsCoeffEquiv R V x)).toAdd j) =
      (VectorGroup.sectionCoordinates (CommRingCat.of R) d x).toAdd j := by
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((VectorGroup.coordinates (CommRingCat.of R) d _
      ((Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso R).hom ≫ x)).toAdd j) = _
  rw [VectorGroup.coordinates_comp, VectorGroup.sectionCoordinates_apply]
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((𝟙 (Spec (CommRingCat.of R)) : _ ⟶ _).appTop _) = _
  rw [Scheme.Hom.id_appTop, CommRingCat.id_apply]

omit [IsDomain R] [IsLocalRing R] in
private theorem integralVectorLieCoordinates_fst
    (X : Additive (lieKernel V R)) (j : Fin d) :
    ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber R))).hom
      ((VectorGroup.coordinates (CommRingCat.of R) d _ X.toMul.val).toAdd j)).fst = 0 := by
  have h := coordinates_affineMap R d (TrivSqZeroExt.fstHom (CommRingCat.of R) R R) X.toMul.val j
  change (Scheme.ΓSpecIso (CommRingCat.of R)).hom
    ((VectorGroup.coordinates (CommRingCat.of R) d _ (Lie.reduction V X.toMul.val)).toAdd j) = _ at h
  rw [X.toMul.property, map_one, toAdd_one, Pi.zero_apply, map_zero] at h
  exact h.symm

/-- In a matrix vector model the congruence comparison has a lift whose
generic Lie coordinates are exactly the input point coordinates. -/
theorem matrixVector_congruenceLieHom_eq_mk_of_principal
    (C : (Matrix (Fin d) (Fin d) K)ˣ)
    {n m : ℕ+} (hnm : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (b : R) (hb : IsLocalRing.maximalIdeal R ^ (n : ℕ) = Ideal.span {b})
    (g : (matrixVector R K d C).congruenceSubgroupAt n) :
    ∃ X : (matrixVector R K d C).lieLatticeAt n,
      (matrixVector R K d C).congruenceLieHom (matrixVector_isSmooth R K d C) hnm hm g =
        Multiplicative.ofAdd (Submodule.Quotient.mk X) ∧
      RelativeRoot.vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) d)
        VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K) X.val =
        (VectorGroup.sectionCoordinates (CommRingCat.of K) d g.val).toAdd := by
  let M := matrixVector R K d C
  obtain ⟨x, rfl⟩ := (M.congruenceSubgroupEquiv n).surjective g
  let c := (VectorGroup.sectionCoordinates (CommRingCat.of R) d x.val).toAdd
  have hc : ∀ j, c j ∈ IsLocalRing.maximalIdeal R ^ (n : ℕ) :=
    (matrixVector_mem_congruenceKernelAt R K d C n x.val).mp x.property
  simp only [hb, Ideal.mem_span_singleton'] at hc
  choose a ha using hc
  let b₀ : (IsLocalRing.maximalIdeal R ^ (n : ℕ) : Ideal R) :=
    ⟨b, hb.symm ▸ Ideal.subset_span (by simp)⟩
  obtain ⟨Y, hY⟩ := exists_integralVectorLieCoordinates R d a
  let X : M.lieLatticeAt n :=
    ⟨b • M.lieMap Y, Submodule.smul_mem_smul b₀.property ⟨Y, rfl⟩⟩
  refine ⟨X, ?_, ?_⟩
  · apply congruenceLieHom_of_tangentPoint M (matrixVector_isSmooth R K d C) hnm hm b₀
    rw [congruenceReduction_eq_tangentPoint_iff M hnm hm x b₀ Y]
    let S := congruenceRing R m
    let p := Lie.affineMap V (Algebra.ofId (CommRingCat.of R) S)
      (AffineWeil.sectionsCoeffEquiv R V x.val)
    let q := Lie.affineMap V (congruenceTangentEvaluation hnm hm b₀) Y.toMul.val
    have he : p = q := by
      apply (VectorGroup.coordinates (CommRingCat.of R) d _).injective
      apply Multiplicative.toAdd.injective
      funext j
      apply (Scheme.ΓSpecIso (CommRingCat.of S)).commRingCatIsoToRingEquiv.injective
      change (Scheme.ΓSpecIso (CommRingCat.of S)).hom _ = (Scheme.ΓSpecIso (CommRingCat.of S)).hom _
      rw [show p = _ from rfl, show q = _ from rfl, coordinates_affineMap, coordinates_affineMap,
        affineCoordinates_of_section, congruenceTangentEvaluation_apply,
        integralVectorLieCoordinates_fst, zero_add]
      change congruenceQuotient R m (c j) =
        congruenceQuotient R m (integralVectorLieCoordinates R d Y j * b)
      rw [hY, ha]
    have hl := congrArg (fun z : Lie.AffinePoints V S => z.left) he
    change congruenceBaseMap R m ≫ (AffineWeil.sectionsCoeffEquiv R V x.val).left =
      Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation hnm hm b₀).toRingHom) ≫
        Y.toMul.val.left at hl
    rwa [AffineWeil.sectionsCoeffEquiv_left] at hl
  · change RelativeRoot.vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of K) d)
      VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of K K) (b • M.lieMap Y) =
      (VectorGroup.sectionCoordinates (CommRingCat.of K) d (M.integralPointMap x.val)).toAdd
    rw [← algebraMap_smul K b (M.lieMap Y), map_smul,
      matrixVector_lieMap_vectorLieCoordinates, matrixVector_integralPointMap, hY,
      ← Matrix.mulVec_smul]
    congr 1
    funext j
    change algebraMap R K b * algebraMap R K (a j) = algebraMap R K (c j)
    rw [← ha j, map_mul, mul_comm]

end Langlands.GroupScheme.IntegralModel
