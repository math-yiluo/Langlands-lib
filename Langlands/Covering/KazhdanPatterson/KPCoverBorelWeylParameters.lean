import Langlands.Covering.KazhdanPatterson.KPCoverBorelCoordinates
import Langlands.Global.AdelicAutomorphicExponentDecompositionReduction
import Langlands.Global.AdelicSplitMinimalParabolicCompactCover
import Langlands.GroupScheme.Reductive.GeneralLinearMaximal

/-! # The Weyl action on the standard Borel character parameters -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.GeneralLinear (BlockShape)

variable (K : Type u) [Field K] [NumberField K] (r : ℕ)

local notation "𝕜" => CommRingCat.of K
local notation "G" => kpLinearScheme K r
local notation "J" => kpBorelIndex K r
local notation "P" => StandardParabolicFamily.P (family K r) (kpBorelIndex K r)
local notation "M" => StandardParabolicFamily.M (family K r) (kpBorelIndex K r)
local notation "t" => StandardParabolicFamily.torus (family K r) (kpBorelIndex K r)
local notation "lStd" => StandardParabolicFamily.l (family K r) (kpBorelIndex K r)
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "iD" => diagonalTorus (Fin r) 𝕜

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpBorelTorus_isIso : IsIso t := by
  let fam := family K r
  let J₀ : StandardIndex K G fam.i fam.ν := ⟨∅, Set.empty_subset _⟩
  have hj : J = J₀ := Subtype.ext (kpBorelIndex_val K r)
  change (fun I : StandardIndex K G fam.i fam.ν => IsIso (fam.torus I)) J
  rw [hj]
  let e := Standard.splitMinimalLeviIso fam.i fam.ν fam.connectedReductive fam.maximalSplit
    fam.generic (isMaximalTorus_diagonalTorus (n := Fin r) K)
  have he := Standard.splitMinimalLeviIso_hom fam.i fam.ν fam.connectedReductive fam.maximalSplit
    fam.generic (isMaximalTorus_diagonalTorus (n := Fin r) K)
  have h : e.hom = fam.torus J₀ := he
  change IsIso (fam.torus J₀)
  rw [← h]
  infer_instance

private local instance kpBorelLeviRadical_isIso : IsIso (subgroupMultiplication lStd uStd) :=
  StandardParabolicFamily.isIso_subgroupMultiplication_levi_radical (family K r) J

/-- The Levi retraction of the standard Borel, obtained from its radical decomposition. -/
def kpBorelLeviProjection : P ⟶ M :=
  leviRetraction lStd uStd ((family K r).isUnipotentRadical J).1.isNormal

omit [NumberField K] in
@[simp]
theorem levi_comp_kpBorelLeviProjection : lStd ≫ kpBorelLeviProjection K r = 𝟙 M :=
  levi_comp_leviRetraction lStd uStd ((family K r).isUnipotentRadical J).1.isNormal

variable (s : Equiv.Perm (Fin r))

local notation "cT" => CommGroupScheme.groupHom (Iso.inv (torusPerm (CommRingCat.of K) s))

/-- Conjugation of the standard Borel Levi by the inverse of the permutation matrix. -/
def kpBorelLeviWeylMap : M ⟶ M :=
  inv t ≫ cT ≫ t

omit [NumberField K] in
theorem torus_comp_kpBorelLeviWeylMap :
    t ≫ kpBorelLeviWeylMap K r s = cT ≫ t := by
  rw [kpBorelLeviWeylMap, ← Category.assoc, IsIso.hom_inv_id, Category.id_comp]
  rfl

set_option maxHeartbeats 650000 in
omit [NumberField K] in
/-- The permutation point and the displayed Levi map satisfy the standard self-intertwining
conjugation condition. -/
theorem isWeylConjugation_kpBorelLeviWeylMap :
    IsWeylConjugation pStd lStd pStd lStd (permPoint 𝕜 s) (kpBorelLeviWeylMap K r s) := by
  constructor
  · let τ := torusPerm 𝕜 s
    let e : (family K r).T.toGrp ≅ (family K r).T.toGrp :=
      { hom := cT
        inv := CommGroupScheme.groupHom τ.hom
        hom_inv_id := congrArg Additive.toMul τ.inv_hom_id
        inv_hom_id := congrArg Additive.toMul τ.hom_inv_id }
    have : IsIso cT := e.isIso_hom
    unfold kpBorelLeviWeylMap
    infer_instance
  · apply (cancel_epi t).mp
    have hD : t ≫ lStd ≫ pStd = iD := (family K r).torus_comp J
    let d : G ⟶ G := ((G).innerIso (permPoint 𝕜 s)).inv
    have h := (isNormalizingPoint_permPoint 𝕜 s).inv
    rw [IsNormalizingPoint, innerIso_inv_hom] at h
    calc
      _ = cT ≫ iD := by
        rw [← Category.assoc t (kpBorelLeviWeylMap K r s),
          torus_comp_kpBorelLeviWeylMap, Category.assoc, hD]
      _ = iD ≫ d := h.symm
      _ = (t ≫ lStd ≫ pStd) ≫ d := congrArg (fun k => k ≫ d) hD.symm
      _ = _ := by simp only [Category.assoc, d]

omit [NumberField K] in
private theorem characterRestrict_kpBorelLeviWeylMap (i : Fin r) :
    characterRestrict (kpBorelLeviProjection K r ≫ kpBorelLeviWeylMap K r s ≫ lStd)
        (blockCharacter K (BlockShape.singletons r) i) =
      blockCharacter K (BlockShape.singletons r) (s i) := by
  let tP := t ≫ lStd
  let cP := kpBorelLeviProjection K r ≫ kpBorelLeviWeylMap K r s ≫ lStd
  let χ := blockCharacter K (BlockShape.singletons r) i
  have hcomp : tP ≫ cP = cT ≫ tP := by
    change (t ≫ lStd) ≫ kpBorelLeviProjection K r ≫ kpBorelLeviWeylMap K r s ≫ lStd =
      cT ≫ t ≫ lStd
    rw [Category.assoc, ← Category.assoc lStd, levi_comp_kpBorelLeviProjection, Category.id_comp,
      ← Category.assoc t, torus_comp_kpBorelLeviWeylMap, Category.assoc]
  have hχ : characterRestrict tP (characterRestrict cP χ) =
      characterAut (torusPerm 𝕜 s) (characterRestrict tP χ) := by
    change ((characterRestrict tP).comp (characterRestrict cP)) χ = _
    rw [← characterRestrict_comp, hcomp, characterRestrict_comp, AddMonoidHom.comp_apply]
    rfl
  apply (kpBorelCharacterEquiv K r).injective
  change characterCoordEquiv (Fin r) K (characterRestrict tP (characterRestrict cP χ)) = _
  rw [hχ, characterAut_torusPerm]
  funext j
  rw [characterCoordEquiv_permutationAction]
  change characterCoordEquiv (Fin r) K (characterRestrict tP χ) (s⁻¹ j) =
    characterCoordEquiv (Fin r) K
      (characterRestrict tP (blockCharacter K (BlockShape.singletons r) (s i))) j
  dsimp only [χ, tP]
  rw [characterCoordEquiv_restrict_kpBorel, characterCoordEquiv_restrict_kpBorel]
  have he : s⁻¹ j = i ↔ j = s i := by
    change s.symm j = i ↔ j = s i
    exact s.symm_apply_eq
  simp only [Pi.single_apply, he]

omit [NumberField K] in
/-- Pullback by the Levi conjugation permutes the diagonal exponents by the Weyl action. -/
theorem weylParameter_kpBorelParameter (ν : Fin r → ℂ) :
    weylParameter lStd (kpBorelLeviWeylMap K r s) (kpBorelLeviProjection K r)
      (kpBorelParameter K r ν) = kpBorelParameter K r (kpWeylParameter s ν) := by
  change weylParameter lStd (kpBorelLeviWeylMap K r s) (kpBorelLeviProjection K r)
    (∑ i, ν i ⊗ₜ[ℤ] blockCharacter K (BlockShape.singletons r) i) =
      ∑ i, kpWeylParameter s ν i ⊗ₜ[ℤ] blockCharacter K (BlockShape.singletons r) i
  rw [map_sum]
  simp_rw [weylParameter_tmul, characterRestrict_kpBorelLeviWeylMap]
  exact Fintype.sum_equiv s _ _ (fun i => by simp [kpWeylParameter])

end Langlands.KazhdanPatterson
