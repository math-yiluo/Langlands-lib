import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof

/-! # Evaluating integral tangents at a principal congruence level -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 130000

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G)

local notation "𝔪" => IsLocalRing.maximalIdeal R

omit [IsAffineHom G.X.hom] in
private theorem congruenceTransitionTensor_eq_tmul_of_span {n m : ℕ+} (h : n ≤ m)
    (a : (𝔪 ^ (n : ℕ) : Ideal R)) (ha : (𝔪 ^ (n : ℕ) : Ideal R) = Ideal.span {a.val})
    (z : congruenceTransitionIdeal R h ⊗[R] M.LieModule) :
    ∃ X : M.LieModule, z = congruenceIdealReduction R h a ⊗ₜ[R] X := by
  let : Module R M.LieModule := inferInstanceAs (Module (CommRingCat.of R) M.LieModule)
  induction z using TensorProduct.inductionOn with
  | tmul i X =>
    obtain ⟨b, rfl⟩ := congruenceIdealReduction_surjective R h i
    have hb : b.val ∈ Ideal.span {a.val} := ha ▸ b.property
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hb
    have he : b = c • a := Subtype.ext (by
      change b.val = c * a.val
      rw [hc, mul_comm])
    refine ⟨(c • X : M.LieModule), ?_⟩
    rw [he, map_smul]
    exact TensorProduct.smul_tmul (R := R) c _ X
  | add x y hx hy =>
    obtain ⟨X, rfl⟩ := hx
    obtain ⟨Y, rfl⟩ := hy
    exact ⟨X + Y, (TensorProduct.tmul_add _ _ _).symm⟩

omit [IsAffineHom G.X.hom] in
/-- Every reduced point at a principal congruence level is the evaluation
of an integral tangent at the specified generator. -/
theorem exists_congruenceReduction_eq_tangentPoint_of_span (hM : M.IsSmooth)
    {n m : ℕ+} (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (g : M.congruenceSubgroupAt n)
    (a : (𝔪 ^ (n : ℕ) : Ideal R)) (ha : (𝔪 ^ (n : ℕ) : Ideal R) = Ideal.span {a.val}) :
    ∃ X : M.LieModule,
      M.congruenceReductionToKernel h g = Lie.SquareZero.tangentPoint M.group
        (congruenceTransitionIdeal R h) (congruenceTransitionAlgHom_ker_sq R h (by omega))
        (congruenceIdealReduction R h a)
        (lieKernelMap M.group (Algebra.ofId (CommRingCat.of R) (congruenceRing R m)) X.toMul) := by
  let : Smooth M.group.X.hom := hM
  let hI := congruenceTransitionAlgHom_ker_sq R h (by omega)
  let e := Lie.SquareZero.kernelTensorAddEquiv M.group (congruenceTransitionIdeal R h) hI
  obtain ⟨X, hX⟩ := congruenceTransitionTensor_eq_tmul_of_span M h a ha
    (e (Additive.ofMul (M.congruenceReductionToKernel h g)))
  refine ⟨X, ?_⟩
  have hh := congrArg (fun z => (e.symm z).toMul) hX
  rw [AddEquiv.symm_apply_apply, toMul_ofMul] at hh
  refine hh.trans ?_
  rw [show e = Lie.SquareZero.kernelTensorAddEquiv M.group (congruenceTransitionIdeal R h) hI
      from rfl, Lie.SquareZero.kernelTensorAddEquiv_symm_tmul, toMul_ofMul]

/-- On coefficients, evaluation of an integral dual number modulo
the deeper level at a scalar in the shallower ideal. -/
def congruenceTangentEvaluation {n m : ℕ+} (h : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (a : (𝔪 ^ (n : ℕ) : Ideal R)) :
    DualNumber R →ₐ[CommRingCat.of R] congruenceRing R m :=
  (Lie.SquareZero.tangentEvaluation (congruenceTransitionIdeal R h)
      (congruenceTransitionAlgHom_ker_sq R h (by omega)) (congruenceIdealReduction R h a)).comp
    (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId (CommRingCat.of R) (congruenceRing R m)))

omit [IsDomain R] in
theorem congruenceTangentEvaluation_apply {n m : ℕ+} (h : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (a : (𝔪 ^ (n : ℕ) : Ideal R)) (x : DualNumber R) :
    congruenceTangentEvaluation h hm a x = congruenceQuotient R m (x.fst + x.snd * a.val) := by
  rw [congruenceTangentEvaluation, AlgHom.comp_apply, Lie.SquareZero.tangentEvaluation_apply]
  change congruenceQuotient R m x.fst + congruenceQuotient R m x.snd * congruenceQuotient R m a.val =
    congruenceQuotient R m (x.fst + x.snd * a.val)
  rw [map_add, map_mul]

omit [IsAffineHom G.X.hom] in
/-- Equality of actual reduced tangents can be checked on the integral
model's projections from the quotient and dual-number tests. -/
theorem congruenceReduction_eq_tangentPoint_iff {n m : ℕ+} (h : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) (x : M.congruenceKernelAt n)
    (a : (𝔪 ^ (n : ℕ) : Ideal R)) (X : M.LieModule) :
    M.congruenceReductionToKernel h (M.congruenceSubgroupEquiv n x) =
      Lie.SquareZero.tangentPoint M.group (congruenceTransitionIdeal R h)
        (congruenceTransitionAlgHom_ker_sq R h (by omega)) (congruenceIdealReduction R h a)
        (lieKernelMap M.group (Algebra.ofId (CommRingCat.of R) (congruenceRing R m)) X.toMul) ↔
      congruenceBaseMap R m ≫ x.val.left =
        Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation h hm a).toRingHom) ≫
          X.toMul.val.left := by
  let p := M.congruenceReductionToKernel h (M.congruenceSubgroupEquiv n x)
  let q := Lie.SquareZero.tangentPoint M.group (congruenceTransitionIdeal R h)
    (congruenceTransitionAlgHom_ker_sq R h (by omega)) (congruenceIdealReduction R h a)
    (lieKernelMap M.group (Algebra.ofId (CommRingCat.of R) (congruenceRing R m)) X.toMul)
  have hp : p.val.left = congruenceBaseMap R m ≫ x.val.left := by
    dsimp only [p]
    rw [M.congruenceReductionToKernel_section]
    change (baseChangeBasePointsEquiv (congruenceBaseMap R m) M.group (M.reductionAt m x.val)).left =
      congruenceBaseMap R m ≫ x.val.left
    rw [baseChangeBasePointsEquiv_left]
    exact baseChangeSectionHom_fst (congruenceBaseMap R m) M.group x.val
  have hq : q.val.left =
      Spec.map (CommRingCat.ofHom (congruenceTangentEvaluation h hm a).toRingHom) ≫
        X.toMul.val.left := by
    change (Lie.affineMap M.group (Lie.SquareZero.tangentEvaluation (congruenceTransitionIdeal R h)
        (congruenceTransitionAlgHom_ker_sq R h (by omega)) (congruenceIdealReduction R h a))
      (Lie.affineMap M.group (GeneralLinear.DualNumber.coefficientAlgMap
        (Algebra.ofId (CommRingCat.of R) (congruenceRing R m))) X.toMul.val)).left = _
    rw [← Lie.affineMap_comp]
    rfl
  change p = q ↔ _
  rw [← hp, ← hq]
  exact ⟨congrArg (fun y : Lie.SquareZero.kernel M.group (congruenceTransitionIdeal R h) =>
    y.val.left), fun hy => Subtype.ext (Over.OverMorphism.ext hy)⟩

end Langlands.GroupScheme.IntegralModel
