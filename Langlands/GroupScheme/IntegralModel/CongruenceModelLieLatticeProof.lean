import Langlands.GroupScheme.IntegralModel.CongruenceLieStatements
import Langlands.GroupScheme.Lie.AffineCoordinates
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme

namespace IntegralModel

open Dilatation

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G) {ϖ : R} (hϖ : Irreducible ϖ)

variable (R) in
/-- The dual-number test scheme over the base. -/
abbrev lieDualTest : Over (Spec (CommRingCat.of R)) :=
  (algSpec (CommRingCat.of R)).obj
    (op (CommAlgCat.of (CommRingCat.of R) (DualNumber (CommRingCat.of R))))

instance lieDualTest_isAffine : IsAffine (lieDualTest R).left := by
  change IsAffine (Spec _)
  infer_instance

instance lieDualTest_flat : Flat (lieDualTest R).hom := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of R) (DualNumber R))))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat R (R × R)))

/-- The trivial test scheme over the base is affine. -/
instance baseUnitTest_isAffine :
    IsAffine ((algSpec (CommRingCat.of R)).obj
      (op (CommAlgCat.of (CommRingCat.of R) (CommRingCat.of R)))).left := by
  change IsAffine (Spec _)
  infer_instance

/-- The trivial test scheme over the base is flat. -/
instance baseUnitTest_flat :
    Flat ((algSpec (CommRingCat.of R)).obj
      (op (CommAlgCat.of (CommRingCat.of R) (CommRingCat.of R)))).hom := by
  change Flat (Spec.map (CommRingCat.ofHom (algebraMap (CommRingCat.of R) R)))
  rw [HasRingHomProperty.Spec_iff (P := @Flat)]
  exact RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat R R))

omit [IsAffineHom G.X.hom] in
/-- The structural map of the positive congruence model cancels on flat affine tests. -/
theorem positiveCongruenceModelHom_cancel (n : ℕ+) {T : Over (Spec (CommRingCat.of R))}
    [IsAffine T.left] [Flat T.hom] {y₁ y₂ : T ⟶ (M.positiveCongruenceModel hϖ n).group.X}
    (h : y₁ ≫ (M.positiveCongruenceModelHom hϖ n).hom.hom.hom =
      y₂ ≫ (M.positiveCongruenceModelHom hϖ n).hom.hom.hom) : y₁ = y₂ := by
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  exact affineDilatationHom_injective (kernelUnit (M.congruenceFibre n)).hom.hom
    (pow_ne_zero (n : ℕ) hϖ.ne_zero) h

omit [IsAffineHom G.X.hom] in
/-- The reduction of a test point modulo the `n`th maximal-ideal power is trivial exactly
when the point agrees with the identity after composing with the first pullback projection. -/
theorem congruenceTestReduction_eq_one_iff (n : ℕ+) (T : Over (Spec (CommRingCat.of R)))
    (p : T ⟶ M.group.X) :
    M.congruenceTestReduction n T p = 1 ↔
      pullback.fst T.hom (congruenceBaseMap R n) ≫ p.left =
        pullback.fst T.hom (congruenceBaseMap R n) ≫ (1 : T ⟶ M.group.X).left := by
  rw [← map_one (M.congruenceTestReduction n T)]
  change (Over.pullback (congruenceBaseMap R n)).map p =
    (Over.pullback (congruenceBaseMap R n)).map 1 ↔ _
  constructor
  · intro h
    have h' := congrArg
      (fun f => f.left ≫ pullback.fst M.group.X.hom (congruenceBaseMap R n)) h
    simpa only [Over.pullback_map_left, pullback.lift_fst] using h'
  · intro h
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simpa only [Over.pullback_map_left, pullback.lift_fst] using h
    · simp only [Over.pullback_map_left, pullback.lift_snd]

omit [IsAffineHom G.X.hom] in
/-- On the dual-number test scheme, the first pullback projection to the quotient base is
detected by extending coefficients to `R[ε] ⊗ R/𝔪ⁿ`. -/
theorem lieDualTest_fst_eq_iff (n : ℕ+) (p q : lieDualTest R ⟶ M.group.X) :
    pullback.fst (lieDualTest R).hom (congruenceBaseMap R n) ≫ p.left =
        pullback.fst (lieDualTest R).hom (congruenceBaseMap R n) ≫ q.left ↔
      Lie.affineMap M.group (A := DualNumber R) (B := DualNumber R ⊗[R] congruenceRing R n)
          Algebra.TensorProduct.includeLeft p =
        Lie.affineMap M.group (A := DualNumber R) (B := DualNumber R ⊗[R] congruenceRing R n)
          Algebra.TensorProduct.includeLeft q := by
  let e : pullback (lieDualTest R).hom (congruenceBaseMap R n) ≅
      Spec (CommRingCat.of (DualNumber R ⊗[R] congruenceRing R n)) :=
    pullbackSpecIso R (DualNumber R) (congruenceRing R n)
  have he : e.inv ≫ pullback.fst (lieDualTest R).hom (congruenceBaseMap R n) =
      Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R)
        (A := DualNumber R) (B := congruenceRing R n))) :=
    pullbackSpecIso_inv_fst R (DualNumber R) (congruenceRing R n)
  constructor
  · intro h
    apply Over.OverMorphism.ext
    have h' := e.inv ≫= h
    rw [← Category.assoc, ← Category.assoc, he] at h'
    exact h'
  · intro h
    have h' := congrArg CommaMorphism.left h
    apply (cancel_epi e.inv).mp
    rw [← Category.assoc, ← Category.assoc, he]
    exact h'

omit [IsAffineHom G.X.hom] in
/-- Extending coefficients to `R[ε] ⊗ R/𝔪ⁿ` kills an identity-kernel point exactly when its
identity derivation takes values in `𝔪ⁿ`. -/
theorem dualTensor_affineMap_eq_one_iff (n : ℕ+) (x : lieKernel M.group (CommRingCat.of R)) :
    Lie.affineMap M.group (A := DualNumber R) (B := DualNumber R ⊗[R] congruenceRing R n)
          Algebra.TensorProduct.includeLeft x.val =
        Lie.affineMap M.group (A := DualNumber R) (B := DualNumber R ⊗[R] congruenceRing R n)
          Algebra.TensorProduct.includeLeft (1 : lieDualTest R ⟶ M.group.X) ↔
      ∀ c, Lie.kernelDerivationEquiv M.group x c ∈ IsLocalRing.maximalIdeal R ^ (n : ℕ) := by
  rw [← (Lie.pointCoordinates M.group).injective.eq_iff, Lie.pointCoordinates_naturality,
    Lie.pointCoordinates_naturality, Lie.pointCoordinates_one]
  have hfst : ∀ c, (Lie.pointCoordinates M.group x.val c).fst =
      Lie.coordinateOrigin M.group c := fun c =>
    DFunLike.congr_fun (Lie.pointCoordinates_kernel M.group x) c
  let L : DualNumber R ⊗[R] congruenceRing R n →ₗ[R] congruenceRing R n :=
    (TensorProduct.lid R _).toLinearMap ∘ₗ
      TensorProduct.map (TrivSqZeroExt.sndHom R R) LinearMap.id
  have hL : ∀ z : DualNumber R, L (z ⊗ₜ 1) = Ideal.Quotient.mk _ z.snd := by
    intro z
    simp [L, Algebra.smul_def]
  constructor
  · intro h c
    have h' := congrArg (fun f => L (f c)) h
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply, hL] at h'
    rw [Lie.kernelDerivationEquiv_apply, ← Ideal.Quotient.eq_zero_iff_mem]
    rw [h']
    simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
  · intro h
    apply AlgHom.ext
    intro c
    simp only [AlgHom.comp_apply, Algebra.TensorProduct.includeLeft_apply]
    have hx : Lie.pointCoordinates M.group x.val c =
        (Algebra.ofId (CommRingCat.of R) (DualNumber R)) (Lie.coordinateOrigin M.group c) +
          TrivSqZeroExt.inr (Lie.kernelDerivationEquiv M.group x c) := by
      apply TrivSqZeroExt.ext
      · simp [hfst c, Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
      · simp [Algebra.ofId_apply, TrivSqZeroExt.algebraMap_eq_inl]
    rw [hx, TensorProduct.add_tmul, add_eq_left]
    rw [← mul_one (Lie.kernelDerivationEquiv M.group x c), ← smul_eq_mul,
      TrivSqZeroExt.inr_smul, TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr (h c),
      TensorProduct.tmul_zero]

attribute [local instance] Lie.coordinateOriginAlgebra in
omit [IsAffineHom G.X.hom] in
include hϖ in
/-- An identity-kernel point is divisible by `ϖ ^ n` in the Lie module exactly when its
identity derivation takes values in `𝔪ⁿ`. -/
theorem kernelDerivation_mem_pow_iff (n : ℕ) (x : lieKernel M.group (CommRingCat.of R)) :
    (∀ c, Lie.kernelDerivationEquiv M.group x c ∈ IsLocalRing.maximalIdeal R ^ n) ↔
      ∃ y : M.LieModule, ϖ ^ n • y = Additive.ofMul x := by
  simp_rw [maximalIdeal_pow_eq_span hϖ, Ideal.mem_span_singleton']
  constructor
  · intro h
    choose d hd using h
    have hcancel : ∀ a b : R, a * ϖ ^ n = b * ϖ ^ n → a = b := fun a b hab =>
      mul_right_cancel₀ (pow_ne_zero n hϖ.ne_zero) hab
    let d' : Lie.IdentityDerivation M.group (A := (CommRingCat.of R)) := Derivation.mk'
      { toFun := d
        map_add' := fun a b => hcancel _ _ (by rw [add_mul, hd, hd, hd, map_add])
        map_smul' := fun r a => hcancel _ _ (by
          rw [hd, Derivation.map_smul, RingHom.id_apply, smul_eq_mul, smul_eq_mul, mul_assoc, hd]) }
      (fun a b => hcancel _ _ (by
        change d (a * b) * ϖ ^ n = (a • d b + b • d a) * ϖ ^ n
        rw [hd, Derivation.leibniz, add_mul, smul_mul_assoc, smul_mul_assoc, hd, hd]))
    refine ⟨Additive.ofMul ((Lie.kernelDerivationEquiv M.group).symm d'), ?_⟩
    apply (Lie.kernelDerivationLinearEquiv M.group).injective
    rw [map_smul]
    ext c
    change ϖ ^ n * Lie.kernelDerivationEquiv M.group
      ((Lie.kernelDerivationEquiv M.group).symm d') c = Lie.kernelDerivationEquiv M.group x c
    rw [Equiv.apply_symm_apply]
    change ϖ ^ n * d c = _
    rw [mul_comm, hd]
  · rintro ⟨y, hy⟩ c
    refine ⟨Lie.kernelDerivationEquiv M.group y.toMul c, ?_⟩
    have h' := congrArg (fun z => Lie.kernelDerivationLinearEquiv M.group z c) hy
    simp only [map_smul] at h'
    change ϖ ^ n * Lie.kernelDerivationEquiv M.group y.toMul c =
      Lie.kernelDerivationEquiv M.group x c at h'
    rw [mul_comm]
    exact h'

omit [IsAffineHom G.X.hom] in
include hϖ in
/-- A dual-number point of the original model reduces to the identity modulo the
`n`th maximal-ideal power exactly when it is divisible by `ϖ ^ n` in the Lie module. -/
theorem congruenceTestReduction_dual_eq_one_iff (n : ℕ+) (x : M.LieModule) :
    M.congruenceTestReduction n (lieDualTest R) x.toMul.val = 1 ↔
      ∃ y : M.LieModule, ϖ ^ (n : ℕ) • y = x := by
  rw [congruenceTestReduction_eq_one_iff, lieDualTest_fst_eq_iff,
    dualTensor_affineMap_eq_one_iff, M.kernelDerivation_mem_pow_iff hϖ]
  rfl

omit [IsAffineHom G.X.hom] in
/-- The infinitesimal points of the positive congruence model are exactly the
`ϖ ^ n`-multiples in the Lie module of the original model. -/
theorem mem_range_positiveCongruenceTargetMap (n : ℕ+) (x : M.LieModule) :
    x ∈ LinearMap.range (Lie.targetMapLinear (M.positiveCongruenceModelHom hϖ n).hom
        (CommRingCat.of R)) ↔ ∃ y : M.LieModule, ϖ ^ (n : ℕ) • y = x := by
  rw [LinearMap.mem_range, ← M.congruenceTestReduction_dual_eq_one_iff hϖ n x]
  constructor
  · rintro ⟨X, rfl⟩
    apply (M.positiveCongruenceModel_lift_iff hϖ n _).mp
    exact ⟨X.toMul.val, rfl, fun y hy => M.positiveCongruenceModelHom_cancel hϖ n hy⟩
  · intro hx
    obtain ⟨z, hz, -⟩ := (M.positiveCongruenceModel_lift_iff hϖ n _).mpr hx
    have hker : Lie.reduction _ z = 1 := by
      apply M.positiveCongruenceModelHom_cancel hϖ n
      rw [← Lie.reduction_comp_hom, hz, MonObj.one_comp]
      exact x.toMul.property
    refine ⟨Additive.ofMul ⟨z, hker⟩, ?_⟩
    apply Additive.toMul.injective
    apply Subtype.ext
    exact hz

/-- KP Lemma A.5.13(4) at a positive level. -/
theorem positiveCongruenceModel_lieLattice (n : ℕ+) :
    (M.positiveCongruenceModel hϖ n).lieLattice =
      (IsLocalRing.maximalIdeal R) ^ (n : ℕ) • M.lieLattice := by
  rw [maximalIdeal_pow_eq_span hϖ, Submodule.ideal_span_singleton_smul]
  ext Y
  rw [Submodule.mem_smul_pointwise_iff_exists]
  simp only [lieLattice, LinearMap.mem_range]
  constructor
  · rintro ⟨X, rfl⟩
    obtain ⟨y, hy⟩ := (M.mem_range_positiveCongruenceTargetMap hϖ n _).mp ⟨X, rfl⟩
    refine ⟨M.lieMap y, ⟨y, rfl⟩, ?_⟩
    rw [← map_smul M.lieMap, hy, (M.positiveCongruenceModelHom hϖ n).lieMap_naturality X,
      GenericLie.map_id]
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    obtain ⟨X, hX⟩ := (M.mem_range_positiveCongruenceTargetMap hϖ n (ϖ ^ (n : ℕ) • y)).mpr
      ⟨y, rfl⟩
    refine ⟨X, ?_⟩
    rw [← map_smul M.lieMap, ← hX, (M.positiveCongruenceModelHom hϖ n).lieMap_naturality X,
      GenericLie.map_id]

end IntegralModel

open IntegralModel in
/-- KP Lemma A.5.13(4): the Lie lattice of the level-`n` congruence model is `𝔪 ^ n`
times the Lie lattice of the original model. -/
theorem IntegralModel.congruenceModelLieLattice : CongruenceModelLieLatticeStatement.{u} := by
  intro R K _ _ _ _ _ _ G _ M ϖ hϖ n
  cases n with
  | zero =>
    rw [congruenceModel_zero, pow_zero, Ideal.one_eq_top, Submodule.top_smul]
  | succ k =>
    have h := M.congruenceModel_coe_pnat hϖ ⟨k + 1, k.succ_pos⟩
    change M.congruenceModel hϖ (k + 1) = _ at h
    rw [h]
    exact M.positiveCongruenceModel_lieLattice hϖ ⟨k + 1, k.succ_pos⟩

end Langlands.GroupScheme
