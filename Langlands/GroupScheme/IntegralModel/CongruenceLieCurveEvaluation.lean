import Langlands.BruhatTits.IntegralModels.WeilCongruenceLieEvaluationProof
import Langlands.GroupScheme.IntegralModel.CongruenceLiePrincipalEvaluation
import Langlands.GroupScheme.IntegralModel.LieLatticePointDescent
import Langlands.GroupScheme.Torus.GaloisNormUnit
import Mathlib.Algebra.Polynomial.Roots

/-! # Congruence comparisons along polynomial curves -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.GroupScheme

namespace AffinePointDescent

/-- Two points of an affine group scheme over a field with polynomial coefficients are equal
when their evaluations agree on an infinite set of scalars. -/
theorem polynomial_ext {K : Type u} [Field K] {U : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffine U.X.left] (s : Set K) (hs : s.Infinite) (x y : Lie.AffinePoints U K[X])
    (h : ∀ c ∈ s, Lie.affineMap U (aeval c) x = Lie.affineMap U (aeval c) y) : x = y := by
  apply coord_injective
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro f
  apply Polynomial.eq_of_infinite_eval_eq
  apply hs.mono
  intro c hc
  have hf := congrArg (fun z => (coord z).hom f) (h c hc)
  simp only [coord_affineMap] at hf
  change aeval c ((coord x).hom f) = aeval c ((coord y).hom f) at hf
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using hf

end AffinePointDescent

namespace IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G)

/-- The generic curve of a curve in the model: coefficient extension along `R[X] → K[X]`,
followed by the generic identification. -/
def genericCurve (w : Lie.AffinePoints M.group R[X]) : Lie.AffinePoints G K[X] :=
  (Lie.affineBaseChangeEquiv R K M.group K[X]).symm
      (Lie.affineMap M.group (Polynomial.mapAlgHom (Algebra.ofId R K)) w) ≫
    M.genericIso.hom.hom.hom

omit [IsAffineHom G.X.hom] in
/-- Evaluating the generic curve at an integral scalar gives the generic point of the
evaluated section. -/
theorem genericCurve_eval (w : Lie.AffinePoints M.group R[X]) (c : R)
    (x : M.integralSections)
    (hx : AffineWeil.sectionsCoeffEquiv R M.group x = Lie.affineMap M.group (aeval c) w) :
    AffineWeil.sectionsCoeffEquiv K G (M.integralPointMap x) =
      Lie.affineMap G (aeval (algebraMap R K c)) (M.genericCurve w) := by
  have hb : affinePointsBaseChangeMulEquiv R K K M.group
      (M.group.affinePointMap (CommAlgCat.ofHom (Algebra.ofId R K))
        (Lie.affineMap M.group (aeval c) w)) =
      Lie.affineMap _ (aeval (algebraMap R K c))
        ((Lie.affineBaseChangeEquiv R K M.group K[X]).symm
          (Lie.affineMap M.group (Polynomial.mapAlgHom (Algebra.ofId R K)) w)) := by
    apply (Lie.affineBaseChangeEquiv R K M.group K).injective
    rw [affineBaseChangeEquiv_affinePointsBaseChangeMulEquiv,
      Lie.affineBaseChangeEquiv_naturality, MulEquiv.apply_symm_apply,
      show M.group.affinePointMap (CommAlgCat.ofHom (Algebra.ofId R K)) =
        Lie.affineMap M.group (Algebra.ofId R K) from rfl,
      ← Lie.affineMap_comp, ← Lie.affineMap_comp]
    have hcomp : (Algebra.ofId R K).comp (aeval c) =
        ((aeval (algebraMap R K c)).restrictScalars R).comp
          (Polynomial.mapAlgHom (Algebra.ofId R K)) := by
      apply Polynomial.algHom_ext
      simp
    rw [hcomp]
  change AffineWeil.sectionsCoeffEquiv K G
      (rationalPoints.map M.genericIso.hom
        (baseChangeSectionHom (Spec.algebraMap R K) M.group x)) = _
  rw [AffineWeil.sectionsCoeffEquiv_target, AffineWeil.sectionsCoeffEquiv_baseChangeSectionHom,
    hx, hb]
  simp only [genericCurve, Lie.affineMap_apply, Category.assoc]

/-- The generic image of the tangent of a curve through the identity is the tangent of
the generic curve. -/
theorem lieMap_toMul_val_of_curve (w : Lie.AffinePoints M.group R[X]) (Y : M.LieModule)
    (hY : Y.toMul.val = Lie.affineMap M.group (aeval (TrivSqZeroExt.inr 1 : DualNumber R)) w) :
    (M.lieMap Y).toMul.val =
      Lie.affineMap G (aeval (TrivSqZeroExt.inr 1 : DualNumber K)) (M.genericCurve w) := by
  have hl := M.affineBaseChangeEquiv_lieMap Y
  have hi : M.genericIso.inv.hom.hom ≫ M.genericIso.hom.hom.hom = 𝟙 _ :=
    congrArg (fun f => f.hom.hom) M.genericIso.inv_hom_id
  have hb : (M.lieMap Y).toMul.val ≫ M.genericIso.inv.hom.hom =
      Lie.affineMap _ (aeval (TrivSqZeroExt.inr 1 : DualNumber K))
        ((Lie.affineBaseChangeEquiv R K M.group K[X]).symm
          (Lie.affineMap M.group (Polynomial.mapAlgHom (Algebra.ofId R K)) w)) := by
    apply (Lie.affineBaseChangeEquiv R K M.group (DualNumber K)).injective
    rw [hl, Lie.affineBaseChangeEquiv_naturality, MulEquiv.apply_symm_apply, hY,
      ← Lie.affineMap_comp, ← Lie.affineMap_comp]
    have hcomp : (GeneralLinear.DualNumber.coefficientAlgMap (R := CommRingCat.of R)
        (Algebra.ofId R K)).comp
        (aeval (TrivSqZeroExt.inr 1 : DualNumber R)) =
        ((aeval (TrivSqZeroExt.inr 1 : DualNumber K)).restrictScalars R).comp
          (Polynomial.mapAlgHom (Algebra.ofId R K)) := by
      apply Polynomial.algHom_ext
      simp [GeneralLinear.DualNumber.coefficientAlgMap, GeneralLinear.DualNumber.coefficientMap]
      rfl
    rw [hcomp]
  have h2 := congrArg (fun z => z ≫ M.genericIso.hom.hom.hom) hb
  simp only [Category.assoc, hi, Category.comp_id] at h2
  rw [h2]
  simp only [genericCurve, Lie.affineMap_apply, Category.assoc]

/-- The generic tangent scaled by `b` is the evaluation of the generic curve
at `ε · b`. -/
theorem smul_lieMap_toMul_val_of_curve (w : Lie.AffinePoints M.group R[X]) (Y : M.LieModule)
    (hY : Y.toMul.val = Lie.affineMap M.group (aeval (TrivSqZeroExt.inr 1 : DualNumber R)) w)
    (b : R) :
    ((b • M.lieMap Y : GenericLie R G)).toMul.val =
      Lie.affineMap G (aeval (TrivSqZeroExt.inr (algebraMap R K b) : DualNumber K))
        (M.genericCurve w) := by
  rw [GenericLie.smul_def]
  change (lieKernelScale G (algebraMap R K b) (M.lieMap Y).toMul).val = _
  rw [lieKernelScale_val, M.lieMap_toMul_val_of_curve w Y hY, ← Lie.affineMap_comp]
  have hcomp : (GeneralLinear.DualNumber.epsilonScaleAlg (R := CommRingCat.of K)
      (algebraMap R K b)).comp (aeval (TrivSqZeroExt.inr 1 : DualNumber K)) =
        aeval (TrivSqZeroExt.inr (algebraMap R K b) : DualNumber K) := by
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, aeval_X]
    change GeneralLinear.DualNumber.epsilonScale (algebraMap R K b)
      (TrivSqZeroExt.inr (1 : K)) = _
    apply TrivSqZeroExt.ext <;> simp
  rw [hcomp]

variable [IsLocalRing R]

/-- **Congruence comparison along a curve.** Let `w` be a curve in the model whose tangent
is `Y` and whose value at a scalar `b ∈ 𝔪ⁿ` is the section `x` of the `n`-th congruence
kernel. The comparison sends `x` to the class of `b Y`. -/
theorem congruenceLieHom_of_curve (hM : M.IsSmooth) {n m : ℕ+} (h : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (b : (IsLocalRing.maximalIdeal R ^ (n : ℕ) : Ideal R))
    (w : Lie.AffinePoints M.group R[X]) (x : M.congruenceKernelAt n)
    (hx : AffineWeil.sectionsCoeffEquiv R M.group x.val =
      Lie.affineMap M.group (aeval (b : R)) w)
    (Y : M.LieModule)
    (hY : Y.toMul.val = Lie.affineMap M.group (aeval (TrivSqZeroExt.inr 1 : DualNumber R)) w) :
    M.congruenceLieHom hM h hm (M.congruenceSubgroupEquiv n x) =
      Multiplicative.ofAdd (Submodule.Quotient.mk
        ⟨(b : R) • M.lieMap Y, Submodule.smul_mem_smul b.property ⟨Y, rfl⟩⟩) := by
  apply congruenceLieHom_of_tangentPoint M hM h hm b Y
  rw [congruenceReduction_eq_tangentPoint_iff M h hm x b Y]
  let T := congruenceRing R m
  have hτ : (congruenceTangentEvaluation h hm b).comp
      (aeval (TrivSqZeroExt.inr 1 : DualNumber R)) =
      (Algebra.ofId (CommRingCat.of R) T).comp (aeval (b : R)) := by
    apply Polynomial.algHom_ext
    change congruenceTangentEvaluation h hm b (aeval (TrivSqZeroExt.inr 1 : DualNumber R) X) =
      Algebra.ofId (CommRingCat.of R) T (aeval (b : R) X)
    rw [aeval_X, aeval_X, congruenceTangentEvaluation_apply]
    change congruenceQuotient R m (0 + 1 * (b : R)) = algebraMap R T (b : R)
    rw [zero_add, one_mul]
    rfl
  have he : Lie.affineMap M.group (Algebra.ofId (CommRingCat.of R) T)
      (AffineWeil.sectionsCoeffEquiv R M.group x.val) =
      Lie.affineMap M.group (congruenceTangentEvaluation h hm b) Y.toMul.val := by
    rw [hx, hY, ← Lie.affineMap_comp, ← Lie.affineMap_comp, hτ]
  have hl := congrArg (fun z : Lie.AffinePoints M.group T => z.left) he
  change congruenceBaseMap R m ≫ (AffineWeil.sectionsCoeffEquiv R M.group x.val).left =
    Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation h hm b).toRingHom) ≫
      Y.toMul.val.left at hl
  rwa [AffineWeil.sectionsCoeffEquiv_left] at hl

end IntegralModel

end Langlands.GroupScheme
