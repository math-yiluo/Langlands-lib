import Langlands.Shimura.Unitary.SimilitudeScalarTorus
import Langlands.Shimura.Unitary.UnitaryGroupScheme
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.RationalIdeleSignExtension
import Langlands.GroupScheme.MultiplicativeGeometry
import Mathlib.Topology.Algebra.Group.OpenMapping

/-! # The scalar signs in the represented unitary group -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj RestrictedProduct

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
local notation "Uₐ" => AdelicGroupPoints ℚ U
local notation "Gₐ" => AdelicGroupPoints ℚ G
local notation "scalar" => AdelicGroupPoints.map ℚ S₀ G S
local notation "unitary" => AdelicGroupPoints.map ℚ U G D.rationalUnitaryInclusion
local notation "Ω" => rootsOfUnity 2 (Adeles ℚ)

/-- The multiplier of a scalar point is its square as a multiplicative group point. -/
theorem multiplier_scalarPoint (B : CommAlgCat ℚ) (a : GroupScheme.affinePoints S₀ B) :
    GroupScheme.affinePointsTarget G D.rationalMultiplier B
      (GroupScheme.affinePointsTarget S₀ S B a) = a ^ 2 := by
  let T := (algSpec R).obj (op B)
  apply (Gm.pointsEquiv (Spec R) T).injective
  change (Gm.pointsEquiv (Spec R) T) ((a ≫ (S).hom.hom) ≫ D.rationalMultiplier.hom.hom) = _
  rw [show D.rationalMultiplier = AlgebraInvolution.SchemeModel.multiplier D.rationalBasis
    D.rationalInvolution from rfl, AlgebraInvolution.SchemeModel.multiplier_points]
  change (D.rationalInvolution.baseChange ((algΓ R).obj T).unop).multiplier
    (AlgebraInvolution.SchemeModel.pointsEquiv D.rationalBasis D.rationalInvolution T
      (a ≫ (S).hom.hom)) = _
  rw [AlgebraInvolution.SchemeModel.scalarTorus_points]
  exact (map_pow (Gm.pointsEquiv (Spec R) T) a 2).symm

private def scalarSignToSimilitudes (B : CommAlgCat ℚ) : rootsOfUnity 2 B →*
    GroupScheme.affinePoints G B :=
  (GroupScheme.affinePointsTarget S₀ S B).comp
    ((Gm.affineUnitsEquiv R B).symm.toMonoidHom.comp (rootsOfUnity 2 B).subtype)

private theorem scalarSign_multiplier (B : CommAlgCat ℚ) (a : rootsOfUnity 2 B) :
    GroupScheme.affinePointsTarget G D.rationalMultiplier B (D.scalarSignToSimilitudes B a) = 1 := by
  let e := (Gm.affineUnitsEquiv R B).symm
  change GroupScheme.affinePointsTarget G D.rationalMultiplier B
    (GroupScheme.affinePointsTarget S₀ S B (e a.val)) = 1
  rw [D.multiplier_scalarPoint, ← map_pow e, (show a.val ^ 2 = 1 from a.property), map_one]

/-- Square-one scalars land in the multiplier kernel over every coefficient algebra. -/
def clozelUnitaryScalarSignPoints (B : CommAlgCat ℚ) : rootsOfUnity 2 B →*
    GroupScheme.affinePoints U B := by
  let T := (algSpec R).obj (op B)
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier T
  exact e.symm.toMonoidHom.comp ((D.scalarSignToSimilitudes B).codRestrict _ (D.scalarSign_multiplier B))

@[simp] theorem clozelUnitaryScalarSignPoints_inclusion (B : CommAlgCat ℚ) (a : rootsOfUnity 2 B) :
    GroupScheme.affinePointsTarget U D.rationalUnitaryInclusion B (D.clozelUnitaryScalarSignPoints B a) =
      GroupScheme.affinePointsTarget S₀ S B ((Gm.affineUnitsEquiv R B).symm (a : Bˣ)) := by
  let T := (algSpec R).obj (op B)
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier T
  exact congrArg Subtype.val (e.apply_symm_apply ⟨D.scalarSignToSimilitudes B a, D.scalarSign_multiplier B a⟩)

private theorem unitary_isClosedEmbedding : IsClosedEmbedding unitary := by
  let : IsClosedImmersion D.rationalUnitaryInclusion.hom.hom.left :=
    AlgebraInvolution.SchemeModel.unitaryInclusion_isClosedImmersion D.rationalBasis
      D.rationalInvolution
  exact AdelicGroupPoints.isClosedEmbedding_map ℚ U G D.rationalUnitaryInclusion

/-- The actual scalar adelic point group is multiplicatively homeomorphic to the ideles. -/
def clozelScalarAdelicEquiv : AdelicGroupPoints ℚ S₀ ≃ₜ* Ideles ℚ := by
  let : LocallyCompactSpace (Adeles ℚ) := adeles_locallyCompactSpace ℚ
  let : T2Space (Adeles ℚ) := adeles_t2Space ℚ
  let : LocallyCompactSpace (Ideles ℚ) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : IsAffine (Gm.relativeLaurent R).left := by
    dsimp [Gm.relativeLaurent]
    infer_instance
  let : IsAffine (S₀).X.left := IsAffine.of_isIso (Gm.relativeLaurentIso R).hom.left
  let e : AdelicGroupPoints ℚ S₀ ≃* Ideles ℚ := Gm.affineUnitsEquiv R Bₐ
  have h : Continuous e := Gm.continuous_affineUnitsEquiv R Bₐ
  exact { toMulEquiv := e, continuous_toFun := h, continuous_invFun :=
    e.toEquiv.continuous_symm_iff.mpr (e.toMonoidHom.isOpenMap_of_sigmaCompact e.surjective h) }

/-- The point comparison carries a rational scalar to its principal idele. -/
theorem clozelScalarAdelicEquiv_rational (s : RationalGroupPoints ℚ S₀) :
    clozelScalarAdelicEquiv (rational ℚ S₀ s) = diagonalUnits ℚ (Gm.affineUnitsEquiv R Bq s) :=
  Gm.affineUnitsEquiv_naturality R (CommAlgCat.ofHom (Algebra.ofId ℚ (Adeles ℚ))) s

/-- Pull back a Hecke character to the actual scalar adelic point group. -/
def clozelScalarHeckeCharacterOnPoints (χ : HeckeCharacter ℚ) : AdelicGroupPoints ℚ S₀ →ₜ* ℂˣ :=
  χ.onIdeles.comp ⟨clozelScalarAdelicEquiv.toMonoidHom, clozelScalarAdelicEquiv.continuous⟩

@[simp] theorem clozelScalarHeckeCharacterOnPoints_rational (χ : HeckeCharacter ℚ)
    (s : RationalGroupPoints ℚ S₀) : clozelScalarHeckeCharacterOnPoints χ (rational ℚ S₀ s) = 1 := by
  change χ.onIdeles (clozelScalarAdelicEquiv (rational ℚ S₀ s)) = 1
  rw [clozelScalarAdelicEquiv_rational, HeckeCharacter.onIdeles_diagonalUnits]

/-- The actual square-one ideles map continuously to the unitary adelic group. -/
def clozelUnitaryScalarSigns : Ω →ₜ* Uₐ where
  toMonoidHom := D.clozelUnitaryScalarSignPoints Bₐ
  continuous_toFun := by
    apply D.unitary_isClosedEmbedding.isInducing.continuous_iff.mpr
    have hc : Continuous (fun a : Ω => scalar (clozelScalarAdelicEquiv.symm (a : Ideles ℚ))) :=
      (scalar).continuous.comp (clozelScalarAdelicEquiv.symm.continuous.comp continuous_subtype_val)
    exact hc.congr (fun a => (D.clozelUnitaryScalarSignPoints_inclusion Bₐ a).symm)

@[simp] theorem clozelUnitaryScalarSigns_inclusion (a : Ω) :
    unitary (D.clozelUnitaryScalarSigns a) = scalar (clozelScalarAdelicEquiv.symm (a : Ideles ℚ)) :=
  D.clozelUnitaryScalarSignPoints_inclusion Bₐ a

/-- The scalar sign has central image in the actual unitary group. -/
theorem clozelUnitaryScalarSigns_commute (a : Ω) (u : Uₐ) :
    Commute (D.clozelUnitaryScalarSigns a) u := by
  apply D.unitary_isClosedEmbedding.injective
  rw [map_mul, map_mul, D.clozelUnitaryScalarSigns_inclusion]
  have h := AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis D.rationalInvolution
  exact (commute_of_mem_center (h ((algSpec R).obj (op Bₐ))
    (clozelScalarAdelicEquiv.symm a.val)) (unitary u)).eq

/-- Principal scalar signs give principal points of the unitary group. -/
theorem clozelUnitaryScalarSigns_diagonal (a : rootsOfUnity 2 ℚ) :
    D.clozelUnitaryScalarSigns ⟨diagonalUnits ℚ (a : ℚˣ), by
      change (diagonalUnits ℚ (a : ℚˣ)) ^ 2 = 1
      rw [← map_pow, (show (a : ℚˣ) ^ 2 = 1 from a.property), map_one]⟩ =
      rational ℚ U (D.clozelUnitaryScalarSignPoints Bq a) := by
  apply D.unitary_isClosedEmbedding.injective
  rw [D.clozelUnitaryScalarSigns_inclusion]
  let s := (Gm.affineUnitsEquiv R Bq).symm (a : ℚˣ)
  have hs : clozelScalarAdelicEquiv (rational ℚ S₀ s) = diagonalUnits ℚ (a : ℚˣ) := by
    rw [clozelScalarAdelicEquiv_rational,
      show Gm.affineUnitsEquiv R Bq s = (a : ℚˣ) from MulEquiv.apply_symm_apply _ _]
  change scalar (clozelScalarAdelicEquiv.symm (diagonalUnits ℚ (a : ℚˣ))) = _
  rw [← hs, ContinuousMulEquiv.symm_apply_apply]
  have hU := (DFunLike.congr_fun (rational_naturality ℚ U D.rationalUnitaryInclusion)
    (D.clozelUnitaryScalarSignPoints Bq a)).symm
  change unitary (rational ℚ U (D.clozelUnitaryScalarSignPoints Bq a)) =
    rational ℚ G (GroupScheme.affinePointsTarget U D.rationalUnitaryInclusion Bq
      (D.clozelUnitaryScalarSignPoints Bq a)) at hU
  rw [D.clozelUnitaryScalarSignPoints_inclusion Bq] at hU
  exact ((DFunLike.congr_fun (rational_naturality ℚ S₀ S) s).symm).trans hU.symm

/-- Every scalar-unitary intersection point arises from the square-one ideles. -/
theorem clozelUnitaryScalarSigns_of_eq (s : AdelicGroupPoints ℚ S₀) (u : Uₐ)
    (hu : unitary u = scalar s) : ∃ a : Ω, a.val = clozelScalarAdelicEquiv s ∧
      D.clozelUnitaryScalarSigns a = u := by
  let m := AdelicGroupPoints.map ℚ G S₀ D.rationalMultiplier
  let e := GroupScheme.kernelPointsEquiv D.rationalMultiplier ((algSpec R).obj (op Bₐ))
  have hm : m (unitary u) = 1 := (e u).property
  have hm' : m (scalar s) = s ^ 2 := D.multiplier_scalarPoint Bₐ s
  have hs : s ^ 2 = 1 := hm'.symm.trans (hu ▸ hm)
  have ht : clozelScalarAdelicEquiv s ^ 2 = 1 := by rw [← map_pow, hs, map_one]
  let a : Ω := ⟨clozelScalarAdelicEquiv s, ht⟩
  refine ⟨a, rfl, D.unitary_isClosedEmbedding.injective ?_⟩
  rw [D.clozelUnitaryScalarSigns_inclusion]
  change scalar (clozelScalarAdelicEquiv.symm (clozelScalarAdelicEquiv s)) = unitary u
  rw [ContinuousMulEquiv.symm_apply_apply, hu]

end Langlands.Shimura.CentralSimpleUnitaryData
