import Langlands.Global.AdelicCharacterNormOne
import Langlands.Global.SimilitudeSliceNormOne
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints
import Langlands.GroupScheme.CorepresentedAffineComparison

/-! # The multiplier norm kernel as the real similitude slice -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry Opposite NumberField
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints

variable {B : Type} [Ring B] [Algebra ℚ B] {κ : Type} [Fintype κ]
  (b : Module.Basis κ ℚ B) (σ : AlgebraInvolution ℚ B)

local notation "R" => CommRingCat.of ℚ
local notation "G" => SchemeModel.groupScheme b σ
local notation "χ" => SchemeModel.multiplier b σ
local notation "Ai" => InfiniteAdeles ℚ
local notation "Af" => FiniteAdeles ℚ
local notation "eℝ" => RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv

set_option maxHeartbeats 1000000 in
/-- On affine points the scheme multiplier evaluates to the tensor-algebra multiplier. -/
theorem characterUnits_schemeMultiplier (S : CommAlgCat ℚ) (x : (G).affinePoints S) :
    characterUnits ℚ G χ S x = Points.multiplier σ S (SchemeModel.affinePointsEquiv b σ S x) := by
  let T := (algSpec R).obj (op S)
  let e := (@Corepresented.affineSectionsIso R S).hom
  have h := @Corepresented.map_affineSectionsIso_pointsEquiv R
    σ.similitudeFunctor (σ.similitudeCoordinateAlgebra b) (σ.similitudeCorepresentableBy b) S x
  change σ.baseChangeMap e (SchemeModel.pointsEquiv b σ T x) =
    SchemeModel.affinePointsEquiv b σ S x at h
  rw [← h]
  change Units.map (Scheme.ΓSpecIso (CommRingCat.of S)).hom.hom.toMonoidHom
    (Gm.pointsEquiv (Spec R) T (x ≫ (χ).hom.hom)) =
    Units.map e.hom.toRingHom.toMonoidHom
      ((σ.baseChange ((algΓ R).obj T).unop).multiplier (SchemeModel.pointsEquiv b σ T x))
  rw [SchemeModel.multiplier_points]
  simp only [SchemeModel.multiplierPoints]
  exact congrArg (fun f : ((algΓ R).obj T).unop →+* S => Units.map f.toMonoidHom
    ((σ.baseChange ((algΓ R).obj T).unop).multiplier (SchemeModel.pointsEquiv b σ T x)))
    (@Corepresented.affineSectionsIso_hom_ringHom R S).symm

variable [Module.Finite ℚ B]

private def infinitePointsEquiv :
    InfiniteAdelicGroupPoints ℚ G ≃ₜ* σ.Points ℝ :=
  (SchemeModel.affinePointsContinuousEquiv b σ Ai).trans
    (σ.pointsContinuousEquiv (eℝ).symm)

/-- The rational scheme's adelic points are the product of the real and finite similitudes. -/
def adelicPointsProductEquiv :
    AdelicGroupPoints ℚ G ≃ₜ* σ.Points ℝ × σ.FiniteAdelicPoints :=
  let ei := σ.infinitePointsEquiv b
  let ef := SchemeModel.affinePointsContinuousEquiv b σ Af
  (split ℚ G).trans
    { toMulEquiv := MulEquiv.prodCongr ei.toMulEquiv ef.toMulEquiv
      continuous_toFun := ei.continuous.prodMap ef.continuous
      continuous_invFun := ei.symm.continuous.prodMap ef.symm.continuous }

set_option maxHeartbeats 1300000 in
private theorem schemeMultiplier_ideles (g : AdelicGroupPoints ℚ G) :
    ideleProductEquiv ℚ (character ℚ G χ g) =
      (Units.map (eℝ).toAlgEquiv.toMonoidHom
        (Points.multiplier σ ℝ (σ.adelicPointsProductEquiv b g).1),
        Points.multiplier σ Af (σ.adelicPointsProductEquiv b g).2) := by
  let f := CommAlgCat.ofHom (AlgHom.fst ℚ Ai Af)
  let h := CommAlgCat.ofHom (AlgHom.snd ℚ Ai Af)
  apply Prod.ext
  · have hf : (ideleProductEquiv ℚ (character ℚ G χ g)).1 =
        characterUnits ℚ G χ (CommAlgCat.of ℚ Ai) (infinite ℚ G g) :=
      (characterUnits_naturality ℚ G χ f g).symm
    change (ideleProductEquiv ℚ (character ℚ G χ g)).1 = _
    rw [hf, σ.characterUnits_schemeMultiplier]
    let x := SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ Ai) (infinite ℚ G g)
    change Points.multiplier σ Ai x = Units.map (eℝ).toAlgEquiv.toMonoidHom
      (Points.multiplier σ ℝ (σ.pointsMap (eℝ).symm.toAlgEquiv.toAlgHom x))
    apply Units.ext
    exact ((eℝ).toAlgEquiv.apply_symm_apply (Points.multiplier σ Ai x).val).symm
  · have hh : (ideleProductEquiv ℚ (character ℚ G χ g)).2 =
        characterUnits ℚ G χ (CommAlgCat.of ℚ Af) (AdelicGroupPoints.finite ℚ G g) :=
      (characterUnits_naturality ℚ G χ h g).symm
    change (ideleProductEquiv ℚ (character ℚ G χ g)).2 = _
    rw [hh, σ.characterUnits_schemeMultiplier]
    rfl

private theorem infiniteAbs_map_real (u : ℝˣ) :
    ((IdeleAbsoluteValue.infinite ℚ (Units.map (eℝ).toAlgEquiv.toMonoidHom u) : ℝ≥0) : ℝ) =
      |(u : ℝ)| := by
  classical
  rw [IdeleAbsoluteValue.coe_infinite, Fintype.prod_subsingleton _ Rat.infinitePlace,
    Rat.isReal_infinitePlace.mult_eq_one, pow_one]
  exact PositiveRealIdeles.norm_realEmbedding ℚ Rat.infinitePlace u.val

/-- The adelic character norm is the product of the real and finite multiplier norms. -/
theorem characterNorm_schemeMultiplier (g : AdelicGroupPoints ℚ G) :
    ((characterNorm ℚ G χ g : ℝ≥0) : ℝ) =
      σ.adelicMultiplierNorm (σ.adelicPointsProductEquiv b g) := by
  change (((IdeleAbsoluteValue.infinite ℚ (ideleProductEquiv ℚ (character ℚ G χ g)).1 *
    IdeleAbsoluteValue.finite ℚ (ideleProductEquiv ℚ (character ℚ G χ g)).2 : ℝ≥0ˣ) : ℝ≥0) :
      ℝ) = _
  rw [σ.schemeMultiplier_ideles b]
  change ((IdeleAbsoluteValue.infinite ℚ (Units.map (eℝ).toAlgEquiv.toMonoidHom
    (Points.multiplier σ ℝ (σ.adelicPointsProductEquiv b g).1)) : ℝ≥0) : ℝ) * _ = _
  rw [infiniteAbs_map_real]
  rfl

private theorem mem_adelicNormOne_product (g : AdelicGroupPoints ℚ G) :
    σ.adelicPointsProductEquiv b g ∈ σ.adelicNormOne ↔ g ∈ characterNormOne ℚ G χ := by
  rw [σ.mem_adelicNormOne]
  change σ.adelicMultiplierNorm (σ.adelicPointsProductEquiv b g) = 1 ↔
    characterNorm ℚ G χ g = 1
  rw [← σ.characterNorm_schemeMultiplier b]
  constructor
  · intro h
    apply Units.ext
    exact NNReal.eq h
  · intro h
    rw [h]
    rfl

private def characterNormOneProductEquiv : characterNormOne ℚ G χ ≃ₜ* σ.adelicNormOne where
  toFun g := ⟨σ.adelicPointsProductEquiv b g, (σ.mem_adelicNormOne_product b g).2 g.property⟩
  invFun x := ⟨(σ.adelicPointsProductEquiv b).symm x, (σ.mem_adelicNormOne_product b _).1 (by
    rw [ContinuousMulEquiv.apply_symm_apply]
    exact x.property)⟩
  left_inv g := Subtype.ext ((σ.adelicPointsProductEquiv b).symm_apply_apply g)
  right_inv x := Subtype.ext ((σ.adelicPointsProductEquiv b).apply_symm_apply x)
  map_mul' x y := Subtype.ext ((σ.adelicPointsProductEquiv b).map_mul x y)
  continuous_toFun :=
    ((σ.adelicPointsProductEquiv b).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((σ.adelicPointsProductEquiv b).symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The scheme multiplier norm kernel identifies with the product of the real slice
and the finite adelic group. -/
def characterNormOneSliceEquiv : characterNormOne ℚ G χ ≃ₜ* σ.SlicePoints :=
  (σ.characterNormOneProductEquiv b).trans σ.adelicNormOneSliceEquiv

/-- Rational scheme points identify with the similitudes of the rational algebra. -/
def rationalGroupPointsEquiv : RationalGroupPoints ℚ G ≃* σ.similitudes :=
  (SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ ℚ)).trans σ.basePointsEquiv.symm

set_option maxHeartbeats 800000 in
omit [Module.Finite ℚ B] in
private theorem affinePointsEquiv_rationalMap {S : CommAlgCat ℚ}
    (f : CommAlgCat.of ℚ ℚ ⟶ S) (x : RationalGroupPoints ℚ G) :
    SchemeModel.affinePointsEquiv b σ S ((G).affinePointMap f x) =
      σ.diagonalPoints S (σ.rationalGroupPointsEquiv b x) := by
  have h := SchemeModel.affinePointsEquiv_naturality b σ f x
  change SchemeModel.affinePointsEquiv b σ S ((G).affinePointMap f x) =
    σ.pointsMap f.hom (SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ ℚ) x) at h
  rw [h]
  have hbase : SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ ℚ) x =
      σ.diagonalPoints ℚ (σ.rationalGroupPointsEquiv b x) :=
    (σ.basePointsEquiv.apply_symm_apply _).symm
  rw [hbase, pointsMap_diagonalPoints]

set_option maxHeartbeats 1000000 in
/-- The adelic product comparison carries rational points to their diagonal. -/
theorem adelicPointsProductEquiv_rational (x : RationalGroupPoints ℚ G) :
    σ.adelicPointsProductEquiv b (rational ℚ G x) =
      (σ.diagonalPoints ℝ (σ.rationalGroupPointsEquiv b x),
        σ.finiteAdelicDiagonal (σ.rationalGroupPointsEquiv b x)) := by
  let ai := CommAlgCat.ofHom (Algebra.ofId ℚ (AdeleRing (𝓞 ℚ) ℚ))
  let pi := CommAlgCat.ofHom (AlgHom.fst ℚ Ai Af)
  let pf := CommAlgCat.ofHom (AlgHom.snd ℚ Ai Af)
  apply Prod.ext
  · have hi := (DFunLike.congr_fun ((G).affinePointMap_comp ai pi) x).symm
    have he := (congrArg (SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ Ai)) hi).trans
      (σ.affinePointsEquiv_rationalMap b (ai ≫ pi) x)
    let f := (eℝ).symm.toAlgEquiv.toAlgHom
    exact (congrArg (σ.pointsMap f) he).trans (σ.pointsMap_diagonalPoints f _)
  · have hf := (DFunLike.congr_fun ((G).affinePointMap_comp ai pf) x).symm
    exact (congrArg (SchemeModel.affinePointsEquiv b σ (CommAlgCat.of ℚ Af)) hf).trans
      (σ.affinePointsEquiv_rationalMap b (ai ≫ pf) x)

/-- The norm-one comparison carries rational points to the rational slice map. -/
theorem characterNormOneSliceEquiv_rational (x : RationalGroupPoints ℚ G) :
    σ.characterNormOneSliceEquiv b (rationalCharacterNormOne ℚ G χ x) =
      σ.rationalSlicePoint (σ.rationalGroupPointsEquiv b x) := by
  refine (congrArg σ.adelicNormOneSliceEquiv (Subtype.ext
    (σ.adelicPointsProductEquiv_rational b x))).trans (σ.adelicNormOneSliceEquiv_diagonal _)

theorem map_rationalCharacterNormOneSubgroup :
    (rationalCharacterNormOneSubgroup ℚ G χ).map
      (σ.characterNormOneSliceEquiv b).toMulEquiv.toMonoidHom = σ.rationalSliceSubgroup := by
  ext x
  constructor
  · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact ⟨σ.rationalGroupPointsEquiv b y, (σ.characterNormOneSliceEquiv_rational b y).symm⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨z, rfl⟩ := (σ.rationalGroupPointsEquiv b).surjective y
    exact ⟨_, ⟨z, rfl⟩, σ.characterNormOneSliceEquiv_rational b z⟩

end Langlands.Shimura.AlgebraInvolution
