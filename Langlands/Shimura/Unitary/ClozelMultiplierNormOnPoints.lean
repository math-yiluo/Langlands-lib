import Langlands.Shimura.Unitary.ClozelScalarUnitaryNormalization
import Langlands.Shimura.Unitary.SimilitudeAdelicGroupPoints

/-! # The norm of the similitude multiplier in real and finite coordinates -/

noncomputable section

open NumberField CategoryTheory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical NNReal

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme AdelicGroupPoints

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "R" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "ν" => character ℚ G D.rationalMultiplier
local notation "Bi" => CommAlgCat.of ℚ (InfiniteAdeles ℚ)
local notation "Bf" => CommAlgCat.of ℚ (FiniteAdeles ℚ)

set_option maxHeartbeats 1000000 in
/-- Evaluation of the scheme multiplier agrees with the multiplier of the
similitude given by the affine-point comparison. -/
theorem rationalMultiplier_characterUnits (B : CommAlgCat ℚ) (a : (G).affinePoints B) :
    characterUnits ℚ G D.rationalMultiplier B a = ((σ).baseChange B).multiplier
      (D.rationalAffinePointsEquiv B a) := by
  let T := (algSpec R).obj (op B)
  let e := (@Corepresented.affineSectionsIso R B).hom
  have h := @Corepresented.map_affineSectionsIso_pointsEquiv R
    (AlgebraInvolution.similitudeFunctor.{0, 0, 0} σ) ((σ).similitudeCoordinateAlgebra D.rationalBasis)
    ((σ).similitudeCorepresentableBy D.rationalBasis) B a
  change (σ).baseChangeMap e (SchemeModel.pointsEquiv D.rationalBasis σ T a) =
    D.rationalAffinePointsEquiv B a at h
  rw [← h]
  change Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).hom.hom.toMonoidHom
    (Gm.pointsEquiv (Spec R) T (a ≫ D.rationalMultiplier.hom.hom)) =
    Units.map e.hom.toRingHom.toMonoidHom
      (((σ).baseChange ((algΓ R).obj T).unop).multiplier
        (SchemeModel.pointsEquiv D.rationalBasis σ T a))
  rw [show D.rationalMultiplier = SchemeModel.multiplier D.rationalBasis σ from rfl,
    SchemeModel.multiplier_points]
  simp only [SchemeModel.multiplierPoints]
  exact congrArg (fun f : ((algΓ R).obj T).unop →+* B => Units.map f.toMonoidHom
    (((σ).baseChange ((algΓ R).obj T).unop).multiplier
      (SchemeModel.pointsEquiv D.rationalBasis σ T a)))
    (@Corepresented.affineSectionsIso_hom_ringHom R B).symm

/-- The adelic norm twist transported to the product of the real and finite groups. -/
def clozelMultiplierNormOnPoints (e : ℕ) : D.AdelicPoints →ₜ* ℂˣ :=
  (D.clozelMultiplierNormTwist e).comp
    (ContinuousMonoidHom.toContinuousMonoidHom D.adelicPointsContinuousEquiv.symm)

set_option maxHeartbeats 1500000 in
private theorem multiplier_ideles (g : AdelicGroupPoints ℚ G) :
    ideleProductEquiv ℚ (ν g) =
      (Units.map RationalRealAdelicPoints.infiniteRealAlgebraMap.toMonoidHom
        (((σ).baseChange ℝ).multiplier (D.adelicPointsContinuousEquiv g).1),
        ((σ).baseChange (FiniteAdeles ℚ)).multiplier (D.adelicPointsContinuousEquiv g).2) := by
  let a := RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv
  let f := CommAlgCat.ofHom (AlgHom.fst ℚ (InfiniteAdeles ℚ) (FiniteAdeles ℚ))
  let h := CommAlgCat.ofHom (AlgHom.snd ℚ (InfiniteAdeles ℚ) (FiniteAdeles ℚ))
  apply Prod.ext
  · have hf : (ideleProductEquiv ℚ (ν g)).1 =
        characterUnits ℚ G D.rationalMultiplier Bi (infinite ℚ G g) :=
      (characterUnits_naturality ℚ G D.rationalMultiplier f g).symm
    change (ideleProductEquiv ℚ (ν g)).1 = _
    rw [hf, D.rationalMultiplier_characterUnits]
    let x := D.rationalAffinePointsEquiv Bi (infinite ℚ G g)
    change ((σ).baseChange (InfiniteAdeles ℚ)).multiplier x =
      Units.map a.toAlgEquiv.toMonoidHom
        (((σ).baseChange ℝ).multiplier ((σ).pointsMap a.toAlgEquiv.symm.toAlgHom x))
    apply Units.ext
    exact (a.toAlgEquiv.apply_symm_apply (((σ).baseChange (InfiniteAdeles ℚ)).multiplier x).val).symm
  · have hh : (ideleProductEquiv ℚ (ν g)).2 =
        characterUnits ℚ G D.rationalMultiplier Bf (AdelicGroupPoints.finite ℚ G g) :=
      (characterUnits_naturality ℚ G D.rationalMultiplier h g).symm
    change (ideleProductEquiv ℚ (ν g)).2 = _
    rw [hh, D.rationalMultiplier_characterUnits]
    rfl

set_option maxHeartbeats 1100000 in
/-- The real component of the norm twist is the power of the positive square
root of the absolute real multiplier. -/
theorem clozelMultiplierNormOnPoints_real (e : ℕ) (g : (σ).Points ℝ) :
    (D.clozelMultiplierNormOnPoints e (g, 1) : ℂ) =
      ((Real.sqrt |(((σ).baseChange ℝ).multiplier g : ℝˣ).val| : ℝ) : ℂ) ^ e := by
  let x := D.adelicPointsContinuousEquiv.symm (g, 1)
  have h := multiplier_ideles D x
  rw [show D.adelicPointsContinuousEquiv x = (g, 1) from
    D.adelicPointsContinuousEquiv.apply_symm_apply _] at h
  change (D.clozelMultiplierNormTwist e x : ℂ) = _
  rw [clozelMultiplierNormTwist, ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val]
  change (((NNReal.sqrt (IdeleAbsoluteValue.full ℚ (ν x) : ℝ≥0) : ℝ) : ℂ)) ^ e = _
  have hnorm : (((IdeleAbsoluteValue.full ℚ (ν x) : ℝ≥0ˣ) : ℝ≥0) : ℝ) =
      |(((σ).baseChange ℝ).multiplier g : ℝˣ).val| := by
    change (((IdeleAbsoluteValue.infinite ℚ (ideleProductEquiv ℚ (ν x)).1 *
      IdeleAbsoluteValue.finite ℚ (ideleProductEquiv ℚ (ν x)).2 : ℝ≥0ˣ) : ℝ≥0) : ℝ) = _
    rw [h]
    simp only [_root_.map_one, mul_one, IdeleAbsoluteValue.coe_infinite]
    rw [Fintype.prod_subsingleton _ Rat.infinitePlace, Rat.isReal_infinitePlace.mult_eq_one, pow_one]
    exact PositiveRealIdeles.norm_realEmbedding ℚ Rat.infinitePlace _
  rw [Real.coe_sqrt, hnorm]

set_option maxHeartbeats 1100000 in
/-- The finite component is trivial on an open subgroup, obtained by imposing
integrality of the multiplier and its inverse at every finite place. -/
theorem clozelMultiplierNormOnPoints_exists_open_finite (e : ℕ) :
    ∃ L : OpenSubgroup (σ).FiniteAdelicPoints, ∀ h ∈ L, D.clozelMultiplierNormOnPoints e (1, h) = 1 := by
  let i := ContinuousMonoidHom.toContinuousMonoidHom D.finiteAdelicPointsContinuousEquiv.symm
  let mf := RationalIdeleSign.finiteProjection.comp ((ν).comp ((ofFinite ℚ G).comp i))
  let L : OpenSubgroup (σ).FiniteAdelicPoints :=
    (IdeleAbsoluteValue.allIntegral ℚ).comap mf.toMonoidHom mf.continuous
  refine ⟨L, fun g hg => ?_⟩
  let x := ofFinite ℚ G (D.finiteAdelicPointsContinuousEquiv.symm g)
  have hx : D.adelicPointsContinuousEquiv x = (1, g) := by
    rw [D.adelicPointsContinuousEquiv_ofFinite, ContinuousMulEquiv.apply_symm_apply]
  have h := multiplier_ideles D x
  rw [hx] at h
  have hfirst : (ideleProductEquiv ℚ (ν x)).1 = 1 := by
    rw [h]
    simp only [_root_.map_one]
  have hfin : IdeleAbsoluteValue.finite ℚ (ideleProductEquiv ℚ (ν x)).2 = 1 :=
    Units.ext (IdeleAbsoluteValue.finiteValue_eq_one_of_mem_allIntegral ℚ (mf g) hg)
  have hnorm : IdeleAbsoluteValue.full ℚ (ν x) = 1 := by
    change IdeleAbsoluteValue.infinite ℚ (ideleProductEquiv ℚ (ν x)).1 *
      IdeleAbsoluteValue.finite ℚ (ideleProductEquiv ℚ (ν x)).2 = 1
    rw [hfirst, hfin, _root_.map_one, mul_one]
  rw [← hx]
  change D.clozelMultiplierNormTwist e (D.adelicPointsContinuousEquiv.symm
    (D.adelicPointsContinuousEquiv x)) = 1
  rw [ContinuousMulEquiv.symm_apply_apply, clozelMultiplierNormTwist, ContinuousMonoidHom.pow_apply]
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, hnorm, _root_.map_one, one_pow]

end Langlands.Shimura.CentralSimpleUnitaryData
