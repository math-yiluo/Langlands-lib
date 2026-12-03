import Langlands.Shimura.Unitary.ClozelIntermediateAdelicProduct

/-! # The rational scalar-unitary intersection on the represented groups -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra Langlands.GroupScheme Langlands.Global
open Langlands.Global.AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option quotPrecheck false
set_option maxHeartbeats 600000

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "S₀" => (Gm (Spec R)).toGrp
local notation "S" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis D.rationalInvolution
local notation "Bₐ" => CommAlgCat.of ℚ (Adeles ℚ)
local notation "Bq" => CommAlgCat.of ℚ ℚ
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "scalarQ" => GroupScheme.affinePointsTarget S₀ S Bq
local notation "unitaryQ" => GroupScheme.affinePointsTarget U D.rationalUnitaryInclusion Bq

private theorem scalar_multiplier_units (B : CommAlgCat ℚ) (s : GroupScheme.affinePoints S₀ B) :
    characterUnits ℚ G D.rationalMultiplier B (GroupScheme.affinePointsTarget S₀ S B s) =
      Gm.affineUnitsEquiv R B s ^ (2 : ℕ) := by
  let T := (algSpec R).obj (op B)
  let e := Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.toMonoidHom
  change e (Gm.pointsEquiv _ T ((s ≫ (S).hom.hom) ≫ D.rationalMultiplier.hom.hom)) =
    (e (Gm.pointsEquiv _ T s)) ^ 2
  rw [show D.rationalMultiplier = AlgebraInvolution.SchemeModel.multiplier D.rationalBasis
    D.rationalInvolution from rfl, AlgebraInvolution.SchemeModel.multiplier_points]
  change e ((D.rationalInvolution.baseChange ((algΓ R).obj T).unop).multiplier
    (AlgebraInvolution.SchemeModel.pointsEquiv D.rationalBasis D.rationalInvolution T
      (s ≫ (S).hom.hom))) = _
  rw [AlgebraInvolution.SchemeModel.scalarTorus_points]
  exact map_pow e _ _

private theorem unitary_affine_multiplier_one (B : CommAlgCat ℚ) (u : GroupScheme.affinePoints U B) :
    characterUnits ℚ G D.rationalMultiplier B
      (GroupScheme.affinePointsTarget U D.rationalUnitaryInclusion B u) = 1 := by
  let T := (algSpec R).obj (op B)
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier T
  have h := (e u).property
  change (u ≫ D.rationalUnitaryInclusion.hom.hom) ≫ D.rationalMultiplier.hom.hom = 1 at h
  change Gm.affineUnitsEquiv R B
    ((u ≫ D.rationalUnitaryInclusion.hom.hom) ≫ D.rationalMultiplier.hom.hom) = 1
  rw [h, map_one]

private theorem exists_unitary_affine_of_multiplier_one (B : CommAlgCat ℚ)
    (q : GroupScheme.affinePoints G B)
    (hq : characterUnits ℚ G D.rationalMultiplier B q = 1) :
    ∃ u : GroupScheme.affinePoints U B,
      GroupScheme.affinePointsTarget U D.rationalUnitaryInclusion B u = q := by
  let T := (algSpec R).obj (op B)
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier T
  let v := Gm.affineUnitsEquiv R B
  change v (q ≫ D.rationalMultiplier.hom.hom) = 1 at hq
  have h := v.injective (hq.trans (map_one v).symm)
  exact ⟨e.symm ⟨q, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨q, h⟩)⟩

private theorem rationalUnit_isSquare {a : ℚˣ} {s : Ideles ℚ}
    (h : diagonalUnits ℚ a = s ^ (2 : ℕ)) : IsSquare a := by
  have hval (V : Type) [Field V] [Algebra ℚ V] (f : Adeles ℚ →+* V) :
      IsSquare (algebraMap ℚ V (a : ℚ)) := by
    refine ⟨f (s : Adeles ℚ), ?_⟩
    have he := congrArg (fun x : Ideles ℚ => f (x : Adeles ℚ)) h
    change (f.comp (algebraMap ℚ (Adeles ℚ))) (a : ℚ) =
      f ((s ^ (2 : ℕ) : Ideles ℚ) : Adeles ℚ) at he
    rwa [show f.comp (algebraMap ℚ (Adeles ℚ)) = algebraMap ℚ V from Subsingleton.elim _ _,
      Units.val_pow_eq_pow_val, map_pow, pow_two] at he
  let f := (InfinitePlace.Completion.ringEquivRealOfIsReal Rat.isReal_infinitePlace).toRingHom.comp
    (infiniteProjection ℚ Rat.infinitePlace)
  obtain ⟨z, hz⟩ := AlgebraInvolution.rational_isSquare_of_local
    (hval ℝ f) (fun v => hval (FiniteCompletion ℚ v) (finiteProjection ℚ v))
  have hz0 : z ≠ 0 := by
    intro hz0
    rw [hz0, mul_zero] at hz
    exact a.ne_zero hz
  exact ⟨Units.mk0 z hz0, Units.ext hz⟩

/-- A principal point in the adelic scalar-unitary product already has a
scalar-unitary factorization over the rationals. -/
theorem exists_rational_scalar_unitary_of_adelic
    (q : RationalGroupPoints ℚ G) (s : AdelicGroupPoints ℚ S₀)
    (u : AdelicGroupPoints ℚ U) (h : rational ℚ G q = scalar s * unitary u) :
    ∃ (s₀ : RationalGroupPoints ℚ S₀) (u₀ : RationalGroupPoints ℚ U),
      q = scalarQ s₀ * unitaryQ u₀ := by
  let a := characterUnits ℚ G D.rationalMultiplier Bq q
  have he : diagonalUnits ℚ a = Gm.affineUnitsEquiv R Bₐ s ^ (2 : ℕ) := by
    have he := congrArg (character ℚ G D.rationalMultiplier) h
    rw [character_rational, map_mul] at he
    change diagonalUnits ℚ a =
      characterUnits ℚ G D.rationalMultiplier Bₐ (GroupScheme.affinePointsTarget S₀ S Bₐ s) *
      characterUnits ℚ G D.rationalMultiplier Bₐ
        (GroupScheme.affinePointsTarget U D.rationalUnitaryInclusion Bₐ u) at he
    rwa [D.scalar_multiplier_units, D.unitary_affine_multiplier_one, mul_one] at he
  obtain ⟨z, hz⟩ := rationalUnit_isSquare he
  let s₀ := (Gm.affineUnitsEquiv R Bq).symm z
  have hz' : characterUnits ℚ G D.rationalMultiplier Bq (scalarQ s₀) = a := by
    rw [D.scalar_multiplier_units, MulEquiv.apply_symm_apply, pow_two, ← hz]
  let q' : GroupScheme.affinePoints G Bq := (scalarQ s₀)⁻¹ * q
  have hq' : characterUnits ℚ G D.rationalMultiplier Bq q' = 1 := by
    change characterUnits ℚ G D.rationalMultiplier Bq ((scalarQ s₀)⁻¹ * q) = 1
    rw [map_mul, map_inv, hz']
    exact inv_mul_cancel a
  obtain ⟨u₀, hu₀⟩ := D.exists_unitary_affine_of_multiplier_one Bq q' hq'
  exact ⟨s₀, u₀, by rw [hu₀]; exact (mul_inv_cancel_left _ _).symm⟩

end Langlands.Shimura.CentralSimpleUnitaryData
