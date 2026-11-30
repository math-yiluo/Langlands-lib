import Langlands.BruhatTits.IntegralModels.WeilCongruenceLieEvaluationStatement
import Langlands.GroupScheme.IntegralModel.CongruenceLieAdjointEquivarianceProof

/-! # Evaluation of the congruence–Lie map in Weil pair coordinates -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open Langlands.GroupScheme
open scoped TensorProduct CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 4096

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G)

/-- If the reduction of a congruence point is the evaluation of an integral tangent
in a single transition scalar, its image is the class of the corresponding scalar
multiple in the Lie lattice. -/
theorem congruenceLieHom_of_tangentPoint (hM : M.IsSmooth) {n m : ℕ+}
    (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (b : (IsLocalRing.maximalIdeal R ^ (n : ℕ) : Ideal R)) (X : M.LieModule)
    (g : M.congruenceSubgroupAt n)
    (hg : M.congruenceReductionToKernel h g =
      Lie.SquareZero.tangentPoint M.group (congruenceTransitionIdeal R h)
        (congruenceTransitionAlgHom_ker_sq R h (by omega)) (congruenceIdealReduction R h b)
        (lieKernelMap M.group (Algebra.ofId (CommRingCat.of R) (congruenceRing R m)) X.toMul)) :
    M.congruenceLieHom hM h hm g = Multiplicative.ofAdd (Submodule.Quotient.mk
      ⟨(b : R) • M.lieMap X, Submodule.smul_mem_smul b.property ⟨X, rfl⟩⟩) := by
  let : Smooth M.group.X.hom := hM
  let e := Lie.SquareZero.kernelTensorAddEquiv M.group (congruenceTransitionIdeal R h)
    (congruenceTransitionAlgHom_ker_sq R h (by omega))
  have ht : e (Additive.ofMul (M.congruenceReductionToKernel h g)) =
      congruenceIdealReduction R h b ⊗ₜ[R] X := by
    apply e.symm.injective
    rw [AddEquiv.symm_apply_apply]
    dsimp only [e]
    rw [Lie.SquareZero.kernelTensorAddEquiv_symm_tmul, hg]
  rw [congruenceLieHom_apply]
  change Multiplicative.ofAdd (M.congruenceLieTensorEquiv hM h (e _)) = _
  rw [ht, M.congruenceLieTensorEquiv_tmul]

end Langlands.GroupScheme.IntegralModel

namespace Langlands.GroupScheme.WeilGm

variable (R D : Type u) [CommRing R] [CommRing D] [Algebra R D]
  [Module.Finite R D] [Module.Projective R D]

local notation "base" => CommRingCat.of R
local notation "W" => groupScheme (CommRingCat.of R) D
local notation "P" => affineUnitsEquiv (CommRingCat.of R) D

/-- Evaluating an integral Weil tangent at a square-zero scalar replaces epsilon
by that scalar in the tensor representing its unit. -/
theorem affineUnitsEquiv_tangentPoint {S : Type u} [CommRing S] [Algebra R S]
    (I : Ideal S) (hI : I ^ 2 = ⊥) (i : I) (X : Additive (lieKernel W R)) :
    (P (CommAlgCat.of R S) (Lie.SquareZero.tangentPoint W I hI i
      (lieKernelMap W (Algebra.ofId base S) X.toMul)).val).val =
      1 + lieCoefficientEquiv R D X ⊗ₜ[R] (i : S) := by
  let z := (P (CommAlgCat.of R (DualNumber R)) X.toMul.val).val
  have hz : z = 1 + lieCoefficientEquiv R D X ⊗ₜ[R] (DualNumber.eps : DualNumber R) := by
    apply (DualNumberBaseChange.tensorEquiv R D).injective
    change DualNumberBaseChange.tensorTo R D z =
      DualNumberBaseChange.tensorTo R D
        (1 + lieCoefficientEquiv R D X ⊗ₜ[R] (DualNumber.eps : DualNumber R))
    have hX := dualUnitsEquiv_lieCoefficientEquiv R D X
    change DualNumberBaseChange.tensorTo R D z = ⟨1, lieCoefficientEquiv R D X⟩ at hX
    rw [hX, map_add, map_one,
      DualNumberBaseChange.tensorTo_tmul, GeneralLinear.DualNumber.coefficientMap_eps]
    apply TrivSqZeroExt.ext <;> simp
  let f := (Lie.SquareZero.tangentEvaluation (R := base) I hI i).comp
    (GeneralLinear.DualNumber.coefficientAlgMap (Algebra.ofId base S))
  rw [Lie.SquareZero.tangentPoint_val, lieKernelMap_val, ← Lie.affineMap_comp,
    Lie.affineMap_apply, affineUnitsEquiv_naturality base D (CommAlgCat.ofHom f)]
  change Algebra.TensorProduct.lTensor (S := D) D f z = _
  have hf : f DualNumber.eps = (i : S) := by
    change Lie.SquareZero.tangentEvaluation I hI i
      (GeneralLinear.DualNumber.coefficientMap (algebraMap R S) DualNumber.eps) = _
    rw [GeneralLinear.DualNumber.coefficientMap_eps, Lie.SquareZero.tangentEvaluation_apply]
    simp
  simp only [hz, map_add, map_one, Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
    AlgHom.id_apply, hf]

private theorem affineUnitsEquiv_section (x : rationalPoints W) :
    (P (CommAlgCat.of R R) (AffineWeil.sectionsCoeffEquiv R W x)).val =
      (sectionUnitsEquiv base D x).val ⊗ₜ[R] (1 : R) := by
  let T := (algSpec base).obj (op (CommAlgCat.of R R))
  let a := (Langlands.AlgebraicGeometry.PointTopology.ringTestSelfIso R).hom
  let c := (Corepresented.affineSectionsIso (R := base) (CommAlgCat.of R R)).hom.hom
  have c_eq (s) : c s = (Scheme.ΓSpecIso base).hom s :=
    DFunLike.congr_fun (Corepresented.affineSectionsIso_hom_ringHom
      (R := base) (CommAlgCat.of R R)) s
  let y := AffineWeil.sectionsCoeffEquiv R W x
  have hy : y = a ≫ x := rfl
  have hc := Corepresented.map_affineSectionsIso_pointsEquiv
    (functor base D) (corepresentableBy base D) (CommAlgCat.of R R) y
  change Units.map (Algebra.TensorProduct.lTensor (S := D) D c).toMonoidHom
    (pointsEquiv base D T y) = P (CommAlgCat.of R R) y at hc
  apply (Algebra.TensorProduct.rid R D D).injective
  change Algebra.TensorProduct.rid R D D (P (CommAlgCat.of R R) y).val =
    Algebra.TensorProduct.rid R D D ((sectionUnitsEquiv base D x).val ⊗ₜ[R] (1 : R))
  rw [← hc, hy, pointsEquiv_naturality, Algebra.TensorProduct.rid_tmul, one_smul]
  let z := (pointsEquiv base D (Over.mk (𝟙 (Spec base))) x).val
  change Algebra.TensorProduct.rid R D D (Algebra.TensorProduct.lTensor (S := D) D c
    (Algebra.TensorProduct.lTensor (S := D) D ((algΓ base).map a).unop.hom z)) =
    sectionTensorEquiv base D z
  induction z using TensorProduct.inductionOn with
  | tmul d r =>
    rw [sectionTensorEquiv_tmul]
    simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.rid_tmul]
    rw [c_eq]
    change (Scheme.ΓSpecIso base).hom ((𝟙 (Spec base) : Spec base ⟶ Spec base).appTop r) • d =
      (Scheme.ΓSpecIso base).hom r • d
    rw [Scheme.Hom.id_appTop, CommRingCat.id_apply]
  | add z z' hz hz' => simp only [map_add, hz, hz']

/-- Changing coefficients of a section tensors its unit with the new scalar identity. -/
private theorem affineUnitsEquiv_change_section {S : Type u} [CommRing S] [Algebra R S]
    (x : rationalPoints W) :
    (P (CommAlgCat.of R S) (Lie.affineMap W (Algebra.ofId base S)
      (AffineWeil.sectionsCoeffEquiv R W x))).val =
      (sectionUnitsEquiv base D x).val ⊗ₜ[R] (1 : S) := by
  rw [Lie.affineMap_apply, affineUnitsEquiv_naturality]
  change Algebra.TensorProduct.lTensor (S := D) D (Algebra.ofId base S)
    (P (CommAlgCat.of R R) (AffineWeil.sectionsCoeffEquiv R W x)).val = _
  rw [affineUnitsEquiv_section]
  simp only [Algebra.TensorProduct.lTensor, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
    map_one]

end Langlands.GroupScheme.WeilGm

namespace Langlands.BruhatTits.IntegralModels.WeilCongruence

open IntegralModel

section PairCoordinates

variable (A : Type u) [CommRing A] [IsDomain A] [IsPrincipalIdealRing A]
  {C : Type u} [CommRing C] [Algebra A C] [Module.Finite A C] [Module.Free A C]
  (J : Ideal C)

local notation "base" => CommRingCat.of A
local notation "D" => pairs A J
local notation "W" => WeilGm.groupScheme (CommRingCat.of A)
local notation "ι" => GroupScheme.kernelι (quotient A J)
local notation "V" => WeilGm.sectionUnitsEquiv (CommRingCat.of A) D

private theorem first_includedSectionCoefficient (x : rationalPoints (group A J)) :
    first A J (V (rationalPoints.map ι x)).val = 1 := by
  let k := GroupScheme.kernelPointsEquiv (quotient A J) (Over.mk (𝟙 (Spec base)))
  have h (z : rationalPoints (W D)) :
      WeilGm.sectionUnitsEquiv base A (z ≫ (quotient A J).hom.hom) =
        Units.map (first A J).toMonoidHom (V z) :=
    coefficientMap_sectionUnits (first A J) z
  have hx : (k x).val ≫ (quotient A J).hom.hom = 1 := (k x).property
  have hv := (h (k x).val).symm
  rw [hx, map_one] at hv
  exact congrArg Units.val hv

variable (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K]
  (B : Type u) [CommRing B] [Algebra K B] [Module.Finite K B]
  (e : K ⊗[A] C ≃ₐ[K] B) (a : A) (ha : a ≠ 0) (hJ : algebraMap A C a ∈ J)

local notation "M" => integralModel A K J B e a ha hJ

private theorem sectionUnit_eq_add (x : (M).integralSections) (b : A) (X : (M).LieModule)
    (hx : (WeilGm.rationalUnitsEquiv K B ((M).integralPointMap x) : B) =
      1 + algebraMap A K b • e (1 ⊗ₜ[A] (lieIdealEquiv A J X).val)) :
    (V (rationalPoints.map ι x)).val =
      1 + b • WeilGm.lieCoefficientEquiv A D (Lie.targetMapLinear ι A X) := by
  let v := V (rationalPoints.map ι x)
  let d := WeilGm.lieCoefficientEquiv A D (Lie.targetMapLinear ι A X)
  have hv₁ : first A J v.val = 1 := first_includedSectionCoefficient A J x
  have hd₂ : second A J d = (lieIdealEquiv A J X).val := rfl
  have hg : e (1 ⊗ₜ[A] second A J v.val) =
      1 + algebraMap A K b • e (1 ⊗ₜ[A] (lieIdealEquiv A J X).val) :=
    (integralPoint_val A K J B e a ha hJ x).symm.trans hx
  have hv₂ : second A J v.val = 1 + b • second A J d := by
    apply Algebra.TensorProduct.includeRight_injective (A := K) (B := C)
      (IsFractionRing.injective A K)
    apply e.injective
    change e (1 ⊗ₜ[A] second A J v.val) = e (1 ⊗ₜ[A] (1 + b • second A J d))
    have hs : (1 : K) ⊗ₜ[A] (b • second A J d) =
        (algebraMap A K b) • ((1 : K) ⊗ₜ[A] second A J d) := by
      rw [← TensorProduct.smul_tmul b (1 : K), TensorProduct.smul_tmul',
        Algebra.smul_def b (1 : K), mul_one, smul_eq_mul, mul_one]
    rw [hg, TensorProduct.tmul_add, ← Algebra.TensorProduct.one_def, map_add, map_one, hs,
      map_smul, hd₂]
  apply Subtype.ext
  apply Prod.ext
  · change first A J v.val = first A J (1 + b • d)
    rw [hv₁, map_add, map_one, map_smul, first_lieCoefficient_inclusion, smul_zero, add_zero]
  · change second A J v.val = second A J (1 + b • d)
    rw [map_add, map_one, map_smul, hv₂]

end PairCoordinates

/-- The actual congruence–Lie map in the coefficient ideal of the Weil pair model. -/
theorem congruenceLieEvaluation : CongruenceLieEvaluationStatement := by
  intro A K _ _ _ _ _ _ _ C _ _ _ _ J B _ _ _ e a ha hJ n m h hm b hb j X hX g hg
  subst j
  let M := integralModel A K J B e a ha hJ
  let incl := GroupScheme.kernelι (quotient A J)
  let D := pairs A J
  let W := WeilGm.groupScheme (CommRingCat.of A) D
  obtain ⟨x, rfl⟩ := (M.congruenceSubgroupEquiv n).surjective g
  rw [congruenceSubgroupEquiv_val] at hg
  have hv := sectionUnit_eq_add A J K B e a ha hJ x.val b X hg
  let S := congruenceRing A m
  let I := congruenceTransitionIdeal A h
  let i := congruenceIdealReduction A h ⟨b, hb⟩
  let f : A →ₐ[A] S := Algebra.ofId A S
  have hI : I ^ 2 = ⊥ := congruenceTransitionAlgHom_ker_sq A h (by omega)
  let P := WeilGm.affineUnitsEquiv (CommRingCat.of A) D (CommAlgCat.of A S)
  let d := WeilGm.lieCoefficientEquiv A D (Lie.targetMapLinear incl A X)
  apply congruenceLieHom_of_tangentPoint M (group_smooth A J) h hm ⟨b, hb⟩
  change _ = Lie.SquareZero.tangentPoint M.group I hI i (lieKernelMap M.group f X.toMul)
  apply Subtype.ext
  apply (cancel_mono incl.hom.hom).mp
  apply P.injective
  apply Units.ext
  calc
    (P ((M.congruenceReductionToKernel h (M.congruenceSubgroupEquiv n x)).val ≫
        incl.hom.hom)).val = (1 + b • d) ⊗ₜ[A] (1 : S) := by
      rw [congruenceReductionToKernel_section, congruenceAffinePointsEquiv_reductionAt,
        Lie.affineMap_apply, Category.assoc, ← AffineWeil.sectionsCoeffEquiv_target]
      change (P (Lie.affineMap W f
        (AffineWeil.sectionsCoeffEquiv A W (rationalPoints.map incl x.val)))).val = _
      rw [WeilGm.affineUnitsEquiv_change_section, hv]
    _ = 1 + d ⊗ₜ[A] (i : S) := by
      change (1 + b • d) ⊗ₜ[A] (1 : S) = 1 + d ⊗ₜ[A] algebraMap A S b
      rw [TensorProduct.add_tmul, ← Algebra.TensorProduct.one_def, TensorProduct.smul_tmul,
        Algebra.smul_def b (1 : S), mul_one]
    _ = (P ((Lie.SquareZero.tangentPoint M.group I hI i
        (lieKernelMap M.group f X.toMul)).val ≫ incl.hom.hom)).val := by
      rw [← Lie.SquareZero.kernelTargetMap_val, Lie.SquareZero.kernelTargetMap_tangentPoint,
        ← lieKernelMap_target]
      exact (WeilGm.affineUnitsEquiv_tangentPoint A D I hI i (Lie.targetMapLinear incl A X)).symm

end Langlands.BruhatTits.IntegralModels.WeilCongruence
