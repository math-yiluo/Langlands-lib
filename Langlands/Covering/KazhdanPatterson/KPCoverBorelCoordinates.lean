import Langlands.Covering.KazhdanPatterson.KPCoverBorelParameters
import Langlands.Global.AdelicWeylParameterEquivalence
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterRestrictionInjective
import Langlands.GroupScheme.Rational.MinimalStandardDynamicComparison
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Character coordinates for the Kazhdan–Patterson Borel

The singleton block determinants restrict to the coordinate characters of the diagonal torus.
They form a basis of the rational character lattice of the upper triangular Borel.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear (BlockShape)

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "B" => BlockShape.singletons r
local notation "J" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "𝕜" => CommRingCat.of K
local notation "iD" => GroupScheme.GeneralLinear.diagonalTorus (Fin r) 𝕜
local notation "tP" => StandardParabolicFamily.torus (family K r) (kpBorelIndex K r) ≫
  StandardParabolicFamily.l (family K r) (kpBorelIndex K r)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

omit [NumberField K] in
/-- There are no simple roots inside the blocks of the singleton shape. -/
@[simp] theorem kpBorelIndex_val : (kpBorelIndex K r).val = ∅ := by
  change blockSimpleRoots K B = ∅
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨a, ha, rfl⟩
  have hblock (i : Fin r) : Langlands.Geometric.blockIndex B i = i := by
    have hi : BlockShape.index B i (0 : Fin 1) = i := BlockShape.singletons_index i 0
    simpa only [hi] using Langlands.Geometric.blockIndex_index B i (0 : Fin 1)
  have h := (blockIndex_adjacent_eq_iff B a).mpr ((BlockShape.mem_uncuts_iff B a).mp ha)
  rw [hblock, hblock] at h
  exact (adjacentRootPair a).property h

omit [NumberField K] in
private theorem torus_blockParabolic_comp :
    (tP ≫ (parabolicIso K B).hom) ≫ blockParabolicHom (Fin r) 𝕜 (blockShapeWeight B) = iD := by
  rw [Category.assoc, parabolicIso_hom_comp, Category.assoc]
  exact (family K r).torus_comp J

omit [NumberField K] in
private theorem characterEval_blockParabolicCharacter_diagonal (T : Over (Spec 𝕜))
    (x : T ⟶ (splitTorus (Spec 𝕜) (ULift.{u} (Fin r))).X)
    (y : T ⟶ (blockParabolicScheme (Fin r) 𝕜 (blockShapeWeight B)).X)
    (hy : y ≫ (blockParabolicHom (Fin r) 𝕜 (blockShapeWeight B)).hom.hom =
      x ≫ (iD).hom.hom) (j : Fin r) :
    characterEval (parabolicBlockCharacter B 𝕜 j) T y =
      splitTorus.pointsEquiv (ULift.{u} (Fin r)) T x ⟨j⟩ := by
  rw [parabolicBlockCharacter, characterEval_characterRestrict, characterEval_determinantCharacter,
    pointsEquiv_parabolicBlockHom]
  apply Units.ext
  change ((BlockShape.leviProjection B Γ(T.left, ⊤)
      (blockParabolicTestPointsEquiv B 𝕜 T y) j).val).det = _
  rw [Matrix.det_fin_one, BlockShape.leviProjection_apply]
  have hj : BlockShape.index B j (0 : Fin 1) = j := BlockShape.singletons_index j 0
  simp only [hj, blockParabolicTestPointsEquiv_val, hy, pointsEquiv_diagonalTorus_val,
    Matrix.diagonal_apply_eq]

omit [NumberField K] in
private theorem characterCoordEquiv_symm_single (j : Fin r) :
    (characterCoordEquiv (Fin r) K).symm (Pi.single j (1 : ℤ)) =
      splitTorus.proj (Spec 𝕜) (ULift.{u} (Fin r)) ⟨j⟩ := by
  have hχ : (characterCoordEquiv (Fin r) K).symm (Pi.single j (1 : ℤ)) =
      (splitTorus.characterLatticeEquiv K (ULift.{u} (Fin r))).symm (Pi.single ⟨j⟩ 1) := by
    apply (characterCoordEquiv (Fin r) K).injective
    ext i
    rw [LinearEquiv.apply_symm_apply, characterCoordEquiv_apply, AddEquiv.apply_symm_apply]
    simp [Pi.single_apply]
  rw [hχ, splitTorus.characterLatticeEquiv_symm_eq, Finset.sum_eq_single (⟨j⟩ : ULift.{u} (Fin r))]
  · simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

omit [NumberField K] in
private theorem characterRestrict_blockCharacter (j : Fin r) :
    characterRestrict tP (blockCharacter K B j) =
      characterRestrict (tP ≫ (parabolicIso K B).hom) (parabolicBlockCharacter B 𝕜 j) := by
  exact (DFunLike.congr_fun (characterRestrict_comp tP (parabolicIso K B).hom) _).symm

omit [NumberField K] in
private theorem torus_blockParabolic_points (T : Over (Spec 𝕜))
    (x : T ⟶ (family K r).T.toGrp.X) :
    (x ≫ (tP ≫ (parabolicIso K B).hom).hom.hom) ≫
        (blockParabolicHom (Fin r) 𝕜 (blockShapeWeight B)).hom.hom =
      x ≫ (iD).hom.hom := by
  rw [Category.assoc, ← Grp.comp_hom_hom, torus_blockParabolic_comp]

omit [NumberField K] in
private theorem restrict_kpBorel_eq_projection (j : Fin r) :
    characterRestrict tP (blockCharacter K B j) =
      (splitTorus.proj (Spec 𝕜) (ULift.{u} (Fin r)) ⟨j⟩ : rationalCharacters (family K r).T.toGrp) := by
  refine rationalCharacters.ext_characterEval fun T x => ?_
  calc
    _ = characterEval (parabolicBlockCharacter B 𝕜 j) T
        (x ≫ (tP ≫ (parabolicIso K B).hom).hom.hom) :=
      (congrArg (fun χ => characterEval χ T x) (characterRestrict_blockCharacter K r j)).trans
        (characterEval_characterRestrict _ _ T x)
    _ = splitTorus.pointsEquiv (ULift.{u} (Fin r)) T x ⟨j⟩ :=
      characterEval_blockParabolicCharacter_diagonal K r T x _
        (torus_blockParabolic_points K r T x) j
    _ = _ := (splitTorus.comp_proj (Spec 𝕜) (ULift.{u} (Fin r)) x ⟨j⟩).symm

omit [NumberField K] in
/-- The determinant of the `j`-th singleton block restricts to the `j`-th coordinate character. -/
@[simp] theorem characterCoordEquiv_restrict_kpBorel (j : Fin r) :
    characterCoordEquiv (Fin r) K (characterRestrict tP (blockCharacter K B j)) =
      Pi.single j 1 :=
  (characterCoordEquiv (Fin r) K).eq_symm_apply.mp
    ((restrict_kpBorel_eq_projection K r j).trans (characterCoordEquiv_symm_single K r j).symm)

omit [NumberField K] in
private theorem characterRestrict_kpBorel_injective : Function.Injective (characterRestrict tP) := by
  let fam := family K r
  let ν := fam.ν
  let S : StandardIndex K (kpLinearScheme K r) fam.i ν := ⟨∅, Set.empty_subset _⟩
  have hJS : J = S := Subtype.ext (kpBorelIndex_val K r)
  change (fun I : StandardIndex K (kpLinearScheme K r) fam.i ν =>
    Function.Injective (characterRestrict (fam.torus I ≫ fam.l I))) J
  rw [hJS]
  change Function.Injective (characterRestrict (fam.torus S ≫ fam.l S))
  have hLevi := (fam.isCompatible S).levi
  rw [characterRestrict_comp, AddMonoidHom.coe_comp]
  apply Function.Injective.comp _ hLevi.characterRestrict_bijective.injective
  change Function.Injective (characterRestrict (Standard.leviTorusHom fam.i ν ∅))
  have hM := hLevi.isConnectedReductive
  have hrep := Standard.isRepresentedBy_leviHom fam.i ν ∅
  have hmax : IsMaximalSplitTorus (Standard.leviTorusHom fam.i ν ∅) :=
    Standard.isMaximalSplitTorus_leviTorusHom fam.i ν ∅ fam.maximalSplit
  have hcent : IsCentral (Standard.leviTorusHom fam.i ν ∅) := by
    apply isCentral_of_range_le_torusCentralizer hrep.1
    rw [Standard.leviTorusHom_comp, hrep.2,
      standardLevi_empty_eq_torusCentralizer_of_generic fam.i ν fam.connectedReductive
        fam.maximalSplit fam.generic]
  exact characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hM
    ⟨⟨hmax.1, hcent⟩, fun S' s hs x hx => hmax.2 S' s hs.1 x hx⟩

/-- Restriction to the diagonal torus gives integer coordinates on the Borel character lattice. -/
def kpBorelCharacterEquiv : rationalCharacters P ≃ₗ[ℤ] (Fin r → ℤ) := by
  classical
  let e := (characterCoordEquiv (Fin r) K).toLinearMap.comp (characterRestrict tP).toIntLinearMap
  apply LinearEquiv.ofBijective e
  refine ⟨(characterCoordEquiv (Fin r) K).injective.comp (characterRestrict_kpBorel_injective K r), ?_⟩
  intro x
  refine ⟨∑ j, x j • blockCharacter K B j, ?_⟩
  calc
    e (∑ j, x j • blockCharacter K B j) = ∑ j, x j • (Pi.basisFun ℤ (Fin r)) j := by
      simp only [map_sum, map_smul, Pi.basisFun_apply]
      exact Finset.sum_congr rfl fun j _ => congrArg (x j • ·) (characterCoordEquiv_restrict_kpBorel K r j)
    _ = x := by rw [← Module.Basis.equivFun_symm_apply]; rfl

private def kpBorelCharacterBasis : Module.Basis (Fin r) ℤ (rationalCharacters P) :=
  (Pi.basisFun ℤ (Fin r)).map (kpBorelCharacterEquiv K r).symm

omit [NumberField K] in
private theorem kpBorelCharacterBasis_apply (j : Fin r) :
    kpBorelCharacterBasis K r j = blockCharacter K B j := by
  apply (kpBorelCharacterEquiv K r).injective
  rw [kpBorelCharacterBasis, Module.Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  exact (characterCoordEquiv_restrict_kpBorel K r j).symm

/-- Diagonal complex exponents are linear coordinates on the Borel parameter space. -/
def kpBorelParameterEquiv : (Fin r → ℂ) ≃ₗ[ℂ] ComplexCharacterParameter K P :=
  ((kpBorelCharacterBasis K r).baseChange ℂ).equivFun.symm

omit [NumberField K] in
@[simp] theorem kpBorelParameterEquiv_apply (ν : Fin r → ℂ) :
    kpBorelParameterEquiv K r ν = kpBorelParameter K r ν := by
  rw [kpBorelParameterEquiv, Module.Basis.equivFun_symm_apply]
  simp only [Module.Basis.baseChange_apply, kpBorelCharacterBasis_apply, TensorProduct.smul_tmul',
    smul_eq_mul, mul_one]
  rfl

end Langlands.KazhdanPatterson
