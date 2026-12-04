import Langlands.GroupScheme.IntegralModel.CongruenceLieUnramifiedProof

/-! # Congruence subgroups and Lie-lattice quotients under a ramified coefficient extension -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.IntegralModel

open GaloisPointComparison

section CoefficientQuotients

variable {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]

/-- If a coefficient map sends the maximal ideal into the `e`-th power of the target
maximal ideal, it sends the `n`-th power into the `e * n`-th power. -/
theorem map_maximalIdeal_pow_le_scaled (f : R →+* A) {e : ℕ}
    (he : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal A ^ e) (n : ℕ) :
    ((IsLocalRing.maximalIdeal R) ^ n).map f ≤ IsLocalRing.maximalIdeal A ^ (e * n) := by
  rw [Ideal.map_pow, pow_mul]
  exact pow_le_pow_left' he _

/-- A coefficient map with ramification `e` descends from level `n` to level `e * n`. -/
def scaledCongruenceRingMap (f : R →+* A) (e : ℕ+)
    (he : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal A ^ (e : ℕ)) (n : ℕ+) :
    congruenceRing R n →+* congruenceRing A (e * n) :=
  Ideal.quotientMap _ f (Ideal.map_le_iff_le_comap.mp (by
    rw [PNat.mul_coe]
    exact map_maximalIdeal_pow_le_scaled f he n))

@[simp] theorem scaledCongruenceRingMap_quotient (f : R →+* A) (e : ℕ+)
    (he : (IsLocalRing.maximalIdeal R).map f ≤ IsLocalRing.maximalIdeal A ^ (e : ℕ))
    (n : ℕ+) (r : R) :
    scaledCongruenceRingMap f e he n (congruenceQuotient R n r) =
      congruenceQuotient A (e * n) (f r) := rfl

end CoefficientQuotients

section LatticeQuotients

variable {R K A B : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsLocalRing R]
  [CommRing A] [IsDomain A] [Field B] [Algebra A B] [IsFractionRing A B] [IsLocalRing A]
  {G : GroupScheme (Spec (CommRingCat.of K))} {H : GroupScheme (Spec (CommRingCat.of B))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (M : IntegralModel R K G) (N : IntegralModel A B H)
  {σ : R →+* A} (d : GenericLie R G →ₛₗ[σ] GenericLie A H)
  (hL : M.lieLattice ≤ N.lieLattice.comap d) (e : ℕ+)
  (he : (IsLocalRing.maximalIdeal R).map σ ≤ IsLocalRing.maximalIdeal A ^ (e : ℕ))

include hL he in
theorem lieLatticeAt_le_comap_scaled (n : ℕ+) :
    M.lieLatticeAt n ≤ (N.lieLatticeAt (e * n)).comap d := by
  have hpow : ((IsLocalRing.maximalIdeal R) ^ (n : ℕ)).map σ ≤
      (IsLocalRing.maximalIdeal A) ^ ((e * n : ℕ+) : ℕ) := by
    rw [PNat.mul_coe]
    exact map_maximalIdeal_pow_le_scaled σ he n
  refine Submodule.smul_le.mpr (fun a ha X hX => ?_)
  change d (a • X) ∈ N.lieLatticeAt (e * n)
  rw [LinearMap.map_smulₛₗ]
  exact Submodule.smul_mem_smul (hpow (Ideal.mem_map_of_mem σ ha)) (hL hX)

/-- A semilinear lattice map whose coefficient map has ramification `e` induces the map of
Lie-lattice power quotients from levels `(n, m)` to levels `(e * n, e * m)`. -/
def scaledLieLatticeQuotientMap (n m : ℕ+) :
    M.congruenceLieQuotient n m →ₛₗ[σ] N.congruenceLieQuotient (e * n) (e * m) :=
  ((M.lieLatticeAt m).comap (M.lieLatticeAt n).subtype).mapQ
    ((N.lieLatticeAt (e * m)).comap (N.lieLatticeAt (e * n)).subtype)
    (LinearMap.codRestrict _ (d.comp (M.lieLatticeAt n).subtype)
      (fun x => M.lieLatticeAt_le_comap_scaled N d hL e he n x.property))
    (fun _ hx => M.lieLatticeAt_le_comap_scaled N d hL e he m hx)

end LatticeQuotients

section LocalExtension

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
  (A B : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Field B]
  [Algebra R A] [Algebra A B] [IsFractionRing A B]
  [Algebra K B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R K B]
  (e : ℕ+)
  (he : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A ^ (e : ℕ))

include he in
/-- Extension of an integral section along a coefficient map with ramification `e` carries
congruence to the unit at level `n` to congruence at level `e * n`. -/
theorem baseChange_mem_congruenceKernelAt_scaled (n : ℕ+) {x : M.integralSections}
    (hx : x ∈ M.congruenceKernelAt n) :
    baseChangeSectionHom (Spec.algebraMap R A) M.group x ∈
      (M.baseChange A B).congruenceKernelAt (e * n) := by
  have hs : congruenceBaseMap A (e * n) ≫ Spec.algebraMap R A =
      Spec.map (CommRingCat.ofHom (scaledCongruenceRingMap (algebraMap R A) e he n)) ≫
        congruenceBaseMap R n := by
    simp only [congruenceBaseMap, Spec.algebraMap, ← Spec.map_comp]
    rfl
  have hx' : congruenceBaseMap R n ≫ x.left =
      congruenceBaseMap R n ≫ (1 : M.integralSections).left := by
    apply (baseChangeSectionHom_eq_iff (congruenceBaseMap R n) M.group x 1).mp
    exact hx.trans (map_one (M.reductionAt n)).symm
  change baseChangeSectionHom (congruenceBaseMap A (e * n)) _
    (baseChangeSectionHom (Spec.algebraMap R A) M.group x) = 1
  rw [← map_one (baseChangeSectionHom (congruenceBaseMap A (e * n)) _),
    ← map_one (baseChangeSectionHom (Spec.algebraMap R A) M.group),
    baseChangeSectionHom_eq_iff]
  apply pullback.hom_ext
  · simp only [Category.assoc, baseChangeSectionHom_fst]
    rw [← Category.assoc, hs, Category.assoc, hx', ← Category.assoc, ← hs, Category.assoc]
  · simp only [baseChangeSectionHom_left, Category.assoc, pullback.lift_snd]

/-- The generic field extension from congruence level `n` to level `e * n`. -/
def congruenceSubgroupExtendScaled (n : ℕ+) :
    M.congruenceSubgroupAt n →* (M.baseChange A B).congruenceSubgroupAt (e * n) :=
  ((rationalExtend K B G).comp (M.congruenceSubgroupAt n).subtype).codRestrict _ (fun g => by
    obtain ⟨x, hx, hxg⟩ := g.property
    refine ⟨baseChangeSectionHom (Spec.algebraMap R A) M.group x,
      M.baseChange_mem_congruenceKernelAt_scaled A B e he n hx, ?_⟩
    rw [M.baseChange_integralPointMap A B, ← rationalExtend_hom_eq_baseChangeSectionHom, hxg]
    rfl)

@[simp] theorem congruenceSubgroupExtendScaled_val (n : ℕ+) (g : M.congruenceSubgroupAt n) :
    (M.congruenceSubgroupExtendScaled A B e he n g).val = rationalExtend K B G g.val := rfl

end LocalExtension


section Levels

/-- Scaling both levels by `e` preserves their order. -/
theorem scaled_le (e : ℕ+) {n m : ℕ+} (h : n ≤ m) : e * n ≤ e * m := by
  rw [← PNat.coe_le_coe, PNat.mul_coe, PNat.mul_coe]
  exact Nat.mul_le_mul_left _ h

/-- Scaling both levels by `e` preserves the bound `m ≤ 2 n`. -/
theorem scaled_two_mul_le (e : ℕ+) {n m : ℕ+} (hm : (m : ℕ) ≤ 2 * (n : ℕ)) :
    ((e * m : ℕ+) : ℕ) ≤ 2 * ((e * n : ℕ+) : ℕ) := by
  rw [PNat.mul_coe, PNat.mul_coe, Nat.mul_left_comm]
  exact Nat.mul_le_mul_left _ hm

end Levels

section ScaledKernel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
  (A B : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Field B]
  [Algebra R A] [Algebra A B] [IsFractionRing A B]
  [Algebra K B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R K B]
  (e : ℕ+)
  (he : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A ^ (e : ℕ))

omit [IsDomain R] [IsDomain A] in
/-- The scaled coefficient map on congruence rings, as a map of algebras over the original
base. -/
def scaledCongruenceRingAlgHom (m : ℕ+) :
    congruenceRing R m →ₐ[CommRingCat.of R] congruenceRing A (e * m) :=
  { scaledCongruenceRingMap (algebraMap R A) e he m with
    commutes' := fun _ => rfl }

omit [IsDomain R] [IsDomain A] in
@[simp] theorem scaledCongruenceRingAlgHom_apply (m : ℕ+) (c : congruenceRing R m) :
    scaledCongruenceRingAlgHom A e he m c = scaledCongruenceRingMap (algebraMap R A) e he m c :=
  rfl

omit [IsDomain R] [IsDomain A] in
/-- The scaled coefficient map carries the transition ideal into the scaled transition
ideal. -/
theorem scaledCongruenceRingAlgHom_mem {n m : ℕ+} (h : n ≤ m) {c : congruenceRing R m}
    (hc : c ∈ congruenceTransitionIdeal R h) :
    scaledCongruenceRingAlgHom A e he m c ∈ congruenceTransitionIdeal A (scaled_le e h) := by
  rw [RingHom.mem_ker] at hc ⊢
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
  have hc' : scaledCongruenceRingMap (algebraMap R A) e he n
      (congruenceTransitionAlgHom R h (Ideal.Quotient.mk _ r)) = 0 := by
    rw [hc, map_zero]
  exact hc'

omit [IsDomain R] [IsDomain A] in
include he in
theorem algebraMap_mem_maximalIdeal_pow_scaled (n : ℕ+) {a : R}
    (ha : a ∈ IsLocalRing.maximalIdeal R ^ (n : ℕ)) :
    algebraMap R A a ∈ IsLocalRing.maximalIdeal A ^ ((e * n : ℕ+) : ℕ) := by
  rw [PNat.mul_coe]
  exact map_maximalIdeal_pow_le_scaled (algebraMap R A) he n (Ideal.mem_map_of_mem _ ha)

/-- Extension of square-zero reduction-kernel points along the scaled coefficient map,
landing in the kernel of the base-changed model at the scaled levels. -/
def congruenceKernelExtendScaled {n m : ℕ+} (h : n ≤ m) :
    Lie.SquareZero.kernel M.group (congruenceTransitionIdeal R h) →*
      Lie.SquareZero.kernel (M.baseChange A B).group
        (congruenceTransitionIdeal A (scaled_le e h)) :=
  (((Lie.affineBaseChangeEquiv R A M.group (congruenceRing A (e * m))).symm.toMonoidHom.comp
      (Lie.affineMap M.group (scaledCongruenceRingAlgHom A e he m))).comp
      (Lie.SquareZero.kernel M.group (congruenceTransitionIdeal R h)).subtype).codRestrict _
    (fun p => by
      rw [MonoidHom.mem_ker]
      apply (Lie.affineBaseChangeEquiv R A M.group
        (congruenceRing A (e * m) ⧸ congruenceTransitionIdeal A (scaled_le e h))).injective
      rw [map_one]
      change Lie.affineBaseChangeEquiv R A M.group _ (Lie.affineMap _ _
        ((Lie.affineBaseChangeEquiv R A M.group (congruenceRing A (e * m))).symm
          (Lie.affineMap M.group (scaledCongruenceRingAlgHom A e he m) p.val))) = 1
      rw [Lie.affineBaseChangeEquiv_naturality, MulEquiv.apply_symm_apply,
        ← Lie.affineMap_comp]
      have hf : ((Ideal.Quotient.mkₐ (CommRingCat.of A)
          (congruenceTransitionIdeal A (scaled_le e h))).restrictScalars (CommRingCat.of R)).comp
            (scaledCongruenceRingAlgHom A e he m) =
          (Ideal.quotientMapₐ (congruenceTransitionIdeal A (scaled_le e h))
            (scaledCongruenceRingAlgHom A e he m)
            (fun _ hc => scaledCongruenceRingAlgHom_mem A e he h hc)).comp
            (Ideal.Quotient.mkₐ (CommRingCat.of R) (congruenceTransitionIdeal R h)) := by
        apply AlgHom.ext
        intro c
        rfl
      rw [hf, Lie.affineMap_comp]
      change Lie.affineMap _ _ (Lie.SquareZero.reduction M.group _ p.val) = 1
      rw [MonoidHom.mem_ker.mp p.property, map_one])

@[simp] theorem congruenceKernelExtendScaled_val {n m : ℕ+} (h : n ≤ m)
    (p : Lie.SquareZero.kernel M.group (congruenceTransitionIdeal R h)) :
    (M.congruenceKernelExtendScaled A B e he h p).val =
      (Lie.affineBaseChangeEquiv R A M.group (congruenceRing A (e * m))).symm
        (Lie.affineMap M.group (scaledCongruenceRingAlgHom A e he m) p.val) := rfl

/-- Scaled extension of kernel points carries tangent evaluation at an ideal element to
tangent evaluation at its image, on the extended Lie vector. -/
theorem congruenceKernelExtendScaled_tangentPoint {n m : ℕ+} (h : n ≤ m)
    (hI : congruenceTransitionIdeal R h ^ 2 = ⊥)
    (hJ : congruenceTransitionIdeal A (scaled_le e h) ^ 2 = ⊥)
    (i : congruenceTransitionIdeal R h) (X : M.LieModule) :
    M.congruenceKernelExtendScaled A B e he h (Lie.SquareZero.tangentPoint M.group _ hI i
        (lieKernelMap M.group (Algebra.ofId (CommRingCat.of R) (congruenceRing R m)) X.toMul)) =
      Lie.SquareZero.tangentPoint (M.baseChange A B).group _ hJ
        ⟨scaledCongruenceRingAlgHom (R := R) A e he m i,
          scaledCongruenceRingAlgHom_mem (R := R) A e he h i.property⟩
        (lieKernelMap (M.baseChange A B).group
          (Algebra.ofId (CommRingCat.of A) (congruenceRing A (e * m)))
          (M.lieModuleBaseChange (A := A) (B := B) X).toMul) := by
  apply Subtype.ext
  apply (Lie.affineBaseChangeEquiv R A M.group (congruenceRing A (e * m))).injective
  rw [congruenceKernelExtendScaled_val, MulEquiv.apply_symm_apply, Lie.SquareZero.tangentPoint_val,
    Lie.SquareZero.tangentPoint_val, lieKernelMap_val, lieKernelMap_val,
    affineBaseChangeEquiv_baseChange_naturality, affineBaseChangeEquiv_baseChange_naturality]
  have hX : Lie.affineBaseChangeEquiv R A M.group (DualNumber A)
      (M.lieModuleBaseChange (A := A) (B := B) X).toMul.val =
      Lie.affineMap M.group (GeneralLinear.DualNumber.coefficientAlgMap
        (Algebra.ofId (CommRingCat.of R) A)) X.toMul.val := by
    change Lie.affineBaseChangeEquiv R A M.group (DualNumber A)
      ((Lie.affineBaseChangeEquiv R A M.group (DualNumber A)).symm _) = _
    rw [MulEquiv.apply_symm_apply]
    rfl
  rw [hX, ← Lie.affineMap_comp, ← Lie.affineMap_comp, ← Lie.affineMap_comp,
    ← Lie.affineMap_comp]
  congr 2
  apply AlgHom.ext
  intro z
  change scaledCongruenceRingAlgHom A e he m
      (Lie.SquareZero.tangentEvaluation (R := CommRingCat.of R) _ hI i
        (GeneralLinear.DualNumber.coefficientAlgMap _ z)) =
    Lie.SquareZero.tangentEvaluation (R := CommRingCat.of A) _ hJ _
      (GeneralLinear.DualNumber.coefficientAlgMap _
        (GeneralLinear.DualNumber.coefficientAlgMap _ z))
  rw [Lie.SquareZero.tangentEvaluation_apply, Lie.SquareZero.tangentEvaluation_apply]
  change scaledCongruenceRingAlgHom A e he m (algebraMap R (congruenceRing R m) z.fst +
      algebraMap R (congruenceRing R m) z.snd * (i : congruenceRing R m)) =
    algebraMap A (congruenceRing A (e * m)) (algebraMap R A z.fst) +
      algebraMap A (congruenceRing A (e * m)) (algebraMap R A z.snd) *
        scaledCongruenceRingAlgHom A e he m (i : congruenceRing R m)
  rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes,
    ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

/-- Scaled coefficient extension commutes with the reduction of level-`n` points to the
transition kernel. -/
theorem congruenceReductionToKernel_extendScaled {n m : ℕ+} (h : n ≤ m)
    (g : M.congruenceSubgroupAt n) :
    (M.baseChange A B).congruenceReductionToKernel (scaled_le e h)
        (M.congruenceSubgroupExtendScaled A B e he n g) =
      M.congruenceKernelExtendScaled A B e he h (M.congruenceReductionToKernel h g) := by
  obtain ⟨x, rfl⟩ := (M.congruenceSubgroupEquiv n).surjective g
  have hx : M.congruenceSubgroupExtendScaled A B e he n (M.congruenceSubgroupEquiv n x) =
      (M.baseChange A B).congruenceSubgroupEquiv (e * n)
        ⟨baseChangeSectionHom (Spec.algebraMap R A) M.group x.val,
          M.baseChange_mem_congruenceKernelAt_scaled A B e he n x.property⟩ := by
    apply Subtype.ext
    rw [congruenceSubgroupExtendScaled_val, congruenceSubgroupEquiv_val,
      congruenceSubgroupEquiv_val, M.baseChange_integralPointMap A B,
      ← rationalExtend_hom_eq_baseChangeSectionHom]
  apply Subtype.ext
  rw [hx, congruenceReductionToKernel_section, congruenceKernelExtendScaled_val,
    congruenceReductionToKernel_section]
  apply (Lie.affineBaseChangeEquiv R A M.group (congruenceRing A (e * m))).injective
  rw [MulEquiv.apply_symm_apply]
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, Lie.affineMap_apply, Over.comp_left]
  change ((baseChangeBasePointsEquiv (congruenceBaseMap A (e * m)) _
      ((M.baseChange A B).reductionAt (e * m) _)).left ≫ _) =
    _ ≫ (baseChangeBasePointsEquiv (congruenceBaseMap R m) M.group (M.reductionAt m x.val)).left
  rw [baseChangeBasePointsEquiv_left, baseChangeBasePointsEquiv_left]
  change ((baseChangeSectionHom (congruenceBaseMap A (e * m))
      ((GroupScheme.baseChange (Spec.algebraMap R A)).obj M.group)
      (baseChangeSectionHom (Spec.algebraMap R A) M.group x.val)).left ≫
        pullback.fst ((GroupScheme.baseChange (Spec.algebraMap R A)).obj M.group).X.hom
          (congruenceBaseMap A (e * m))) ≫ pullback.fst M.group.X.hom (Spec.algebraMap R A) =
    _ ≫ ((baseChangeSectionHom (congruenceBaseMap R m) M.group x.val).left ≫
      pullback.fst M.group.X.hom (congruenceBaseMap R m))
  rw [baseChangeSectionHom_fst, baseChangeSectionHom_fst, Category.assoc,
    baseChangeSectionHom_fst, ← Category.assoc, ← Category.assoc]
  congr 1
  change _ = Spec.map (CommRingCat.ofHom (scaledCongruenceRingAlgHom A e he m).toRingHom) ≫ _
  simp only [congruenceBaseMap, Spec.algebraMap, ← Spec.map_comp]
  congr 1

end ScaledKernel


section ScaledLie

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
  (A B : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Field B]
  [Algebra R A] [Algebra A B] [IsFractionRing A B]
  [Algebra K B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R K B]
  (e : ℕ+)
  (he : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤ IsLocalRing.maximalIdeal A ^ (e : ℕ))
  [IsAffineHom G.X.hom]

private instance congruenceLieScaledBaseChangeAffineHom :
    IsAffineHom ((GroupScheme.baseChange (Spec.algebraMap K B)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (Spec.algebraMap K B))
  infer_instance

set_option maxHeartbeats 1000000 in
/-- Under the ideal–Lie tensor comparisons, scaled extension of reduction-kernel points is
the generic tangent extension on Lie-lattice quotients from levels `(n, m)` to
`(e * n, e * m)`. -/
theorem congruenceLieTensorEquiv_extendScaled (hM : M.IsSmooth) {n m : ℕ+} (h : n ≤ m)
    (hI : congruenceTransitionIdeal R h ^ 2 = ⊥)
    (hJ : congruenceTransitionIdeal A (scaled_le e h) ^ 2 = ⊥)
    [Smooth M.group.X.hom] [Smooth (M.baseChange A B).group.X.hom]
    (z : congruenceTransitionIdeal R h ⊗[R] M.LieModule) :
    ((Lie.SquareZero.kernelTensorAddEquiv (M.baseChange A B).group _ hJ).trans
        ((M.baseChange A B).congruenceLieTensorEquiv (M.isSmooth_baseChange A B hM)
          (scaled_le e h)).toAddEquiv)
        (Additive.ofMul (M.congruenceKernelExtendScaled A B e he h
          ((Lie.SquareZero.kernelTensorAddEquiv M.group _ hI).symm z).toMul)) =
      M.scaledLieLatticeQuotientMap (M.baseChange A B) (GenericLie.baseChange R A G)
        (fun _ hX => M.baseChange_mem_lieLattice hX) e he n m
        (M.congruenceLieTensorEquiv hM h z) := by
  induction z using TensorProduct.inductionOn with
  | tmul i X =>
    obtain ⟨a, rfl⟩ := congruenceIdealReduction_surjective R h i
    show (M.baseChange A B).congruenceLieTensorEquiv (M.isSmooth_baseChange A B hM)
      (scaled_le e h) (Lie.SquareZero.kernelTensorAddEquiv (M.baseChange A B).group _ hJ _) = _
    rw [Lie.SquareZero.kernelTensorAddEquiv_symm_tmul, toMul_ofMul,
      congruenceKernelExtendScaled_tangentPoint M A B e he h hI hJ,
      ← toMul_ofMul (Lie.SquareZero.tangentPoint _ _ _ _ _),
      ← Lie.SquareZero.kernelTensorAddEquiv_symm_tmul, ofMul_toMul, AddEquiv.apply_symm_apply]
    have hred : (⟨scaledCongruenceRingAlgHom (R := R) A e he m (congruenceIdealReduction R h a),
        scaledCongruenceRingAlgHom_mem (R := R) A e he h
          (congruenceIdealReduction R h a).property⟩ :
          congruenceTransitionIdeal A (scaled_le e h)) =
        congruenceIdealReduction A (scaled_le e h) ⟨algebraMap R A a,
          algebraMap_mem_maximalIdeal_pow_scaled A e he n a.property⟩ := Subtype.ext rfl
    rw [hred, congruenceLieTensorEquiv_tmul, congruenceLieTensorEquiv_tmul]
    refine congrArg Submodule.Quotient.mk (Subtype.ext ?_)
    change algebraMap R A (a : R) • (M.baseChange A B).lieMap
        (M.lieModuleBaseChange (A := A) (B := B) X) =
      GenericLie.baseChange R A G ((a : R) • M.lieMap X)
    rw [M.lieMap_baseChange, LinearMap.map_smulₛₗ]
  | add z w hz hw =>
    rw [(Lie.SquareZero.kernelTensorAddEquiv M.group _ hI).symm.map_add, toMul_add,
      (M.congruenceKernelExtendScaled A B e he h).map_mul, ofMul_mul, AddEquiv.map_add]
    exact (congrArg₂ (· + ·) hz hw).trans
      (((M.scaledLieLatticeQuotientMap (M.baseChange A B) (GenericLie.baseChange R A G)
        (fun _ hX => M.baseChange_mem_lieLattice hX) e he n m).map_add _ _).symm.trans
        (congrArg _ ((M.congruenceLieTensorEquiv hM h).map_add z w).symm))

/-- **The congruence–Lie homomorphism under a coefficient extension with ramification
`e`.** On congruence subgroups the generic base change goes from level `n` to level `e * n`,
and on Lie-lattice quotients the generic tangent extension goes from levels `(n, m)` to
`(e * n, e * m)`; the two congruence–Lie homomorphisms (KP Proposition A.5.19) commute with
these maps. -/
theorem congruenceLieHom_baseChangeScaled (hM : M.IsSmooth) {n m : ℕ+} (h : n ≤ m)
    (hm : (m : ℕ) ≤ 2 * (n : ℕ)) :
    ((M.baseChange A B).congruenceLieHom (M.isSmooth_baseChange A B hM) (scaled_le e h)
        (scaled_two_mul_le e hm)).comp (M.congruenceSubgroupExtendScaled A B e he n) =
      ((M.scaledLieLatticeQuotientMap (M.baseChange A B) (GenericLie.baseChange R A G)
        (fun _ hX => M.baseChange_mem_lieLattice hX) e he n m).toAddMonoidHom.toMultiplicative).comp
        (M.congruenceLieHom hM h hm) := by
  have : Smooth M.group.X.hom := hM
  have : Smooth (M.baseChange A B).group.X.hom := M.isSmooth_baseChange A B hM
  have hI := congruenceTransitionAlgHom_ker_sq R h (by omega)
  have hJ := congruenceTransitionAlgHom_ker_sq A (scaled_le e h)
    (by have := scaled_two_mul_le e hm; omega)
  refine MonoidHom.ext fun g => ?_
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, congruenceLieHom_apply,
    congruenceLieHom_apply, congruenceReductionToKernel_extendScaled M A B e he h]
  set r := M.congruenceReductionToKernel h g
  obtain ⟨z, hz⟩ := (Lie.SquareZero.kernelTensorAddEquiv M.group
    (congruenceTransitionIdeal R h) hI).symm.surjective (Additive.ofMul r)
  have hr : r = ((Lie.SquareZero.kernelTensorAddEquiv M.group
      (congruenceTransitionIdeal R h) hI).symm z).toMul := by rw [hz]; rfl
  rw [hr, ofMul_toMul, AddEquiv.apply_symm_apply]
  exact congrArg Multiplicative.ofAdd
    (M.congruenceLieTensorEquiv_extendScaled A B e he hM h hI hJ z)

end ScaledLie


/-- **KP Proposition A.5.19(3) under a ramified coefficient extension.** Let `R → A` be a
map of local domains, with fraction fields `K → B` compatible with it, that sends the maximal
ideal of `R` into the `e`-th power of the maximal ideal of `A`. For a smooth integral model
`M` of an affine group `G` over `R` and levels `n ≤ m ≤ 2 n`, the congruence–Lie
homomorphism of `M` at `(n, m)` and that of the base-changed model at `(e * n, e * m)`
commute with the generic field extension on congruence subgroups and the generic tangent
extension on Lie-lattice quotients. -/
def CongruenceLieRamifiedCompatibilityStatement : Prop :=
  ∀ {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [IsLocalRing R] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
    (M : IntegralModel R K G)
    (A B : Type u) [CommRing A] [IsDomain A] [IsLocalRing A] [Field B]
    [Algebra R A] [Algebra A B] [IsFractionRing A B]
    [Algebra K B] [Algebra R B] [IsScalarTower R A B] [IsScalarTower R K B]
    (e : ℕ+)
    (he : (IsLocalRing.maximalIdeal R).map (algebraMap R A) ≤
      IsLocalRing.maximalIdeal A ^ (e : ℕ))
    (hM : M.IsSmooth) {n m : ℕ+} (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ)),
    ((M.baseChange A B).congruenceLieHom (M.isSmooth_baseChange A B hM) (scaled_le e h)
        (scaled_two_mul_le e hm)).comp (M.congruenceSubgroupExtendScaled A B e he n) =
      ((M.scaledLieLatticeQuotientMap (M.baseChange A B) (GenericLie.baseChange R A G)
        (fun _ hX => M.baseChange_mem_lieLattice hX) e he n m).toAddMonoidHom.toMultiplicative).comp
        (M.congruenceLieHom hM h hm)

theorem congruenceLieRamifiedCompatibility :
    CongruenceLieRamifiedCompatibilityStatement.{u} := by
  intro R K _ _ _ _ _ _ G _ M A B _ _ _ _ _ _ _ _ _ _ _ e he hM n m h hm
  exact M.congruenceLieHom_baseChangeScaled A B e he hM h hm

end Langlands.GroupScheme.IntegralModel
