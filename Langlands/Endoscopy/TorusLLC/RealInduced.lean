import Langlands.Endoscopy.TorusLLC.RealDescent
import Langlands.Endoscopy.TorusLLC.RealReciprocity
import Langlands.Endoscopy.TorusLLC.IdentityCharacter

/-! # Induced-torus normalization over the real field -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality Multiplicative
open Weil.Archimedean Weil.Archimedean.RealWeil GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj Classical

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "Ω" => AlgebraicClosure ℝ
local notation "q" => MW.realWeilProjection
local notation "σ" => MW.realWeilProjection j
local notation "B" => CommGroupScheme.baseChange (algebraBaseMap ℝ Ω)

private local instance : FiniteDimensional ℝ Ω := Module.Finite.equiv realClosureEquiv.toLinearEquiv
private local instance : TopologicalSpace Ω := moduleTopology ℝ Ω
private local instance : IsModuleTopology ℝ Ω := ⟨rfl⟩
private local instance : IsTopologicalRing Ω := IsModuleTopology.isTopologicalRing ℝ Ω

section Comparison

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ)))

theorem realExtend_rationalCoeff (x : rationalPoints T.toGrp) :
    realExtend T (rationalCoeffEquiv ℝ T.toGrp x) =
      rationalCoeffEquiv Ω ((B).obj T).toGrp (rationalExtend ℝ Ω T.toGrp x) := by
  apply (realGeometricEquiv T).injective
  rw [realGeometricEquiv_extend]
  exact (baseChangeCoeffEquiv_rationalExtend ℝ Ω T.toGrp x).symm.trans
    (GaloisNorm.baseChange_rationalCoeff ℝ Ω T _).symm

theorem realEval_rationalCoeff (χ : characterLattice ((B).obj T))
    (y : rationalPoints ((B).obj T).toGrp) :
    realEval T χ (rationalCoeffEquiv Ω ((B).obj T).toGrp y) = rationalCharacterEval χ y := by
  have h := rationalCoeffEquiv_map Ω (CommGroupScheme.groupHom χ) y
  exact (congrArg (gmUnits Ω) h.symm).trans
    (GaloisPoint.gm_units_rationalCoeffEquiv Ω (rationalPoints.map (CommGroupScheme.groupHom χ) y))

end Comparison

variable (E : IntermediateField ℝ Ω) [FiniteDimensional ℝ E]

local notation "T" => inducedTorus E
local notation "U" => Functor.obj B T
local notation "hT" => inducedTorus_isTorus E
local notation "ρ" => torusAction ℝ Ω T
local notation "ν" => identityCocharacter E
local notation "χ" => identityCharacter E

theorem realEval_identity_extend (x : TorusPoints ℝ T) :
    realEval T χ (realExtend T x) = Units.map E.val.toMonoidHom (inducedPointsEquiv E x) := by
  obtain ⟨y, rfl⟩ := (rationalCoeffEquiv ℝ (T).toGrp).surjective x
  rw [realExtend_rationalCoeff, realEval_rationalCoeff]
  exact identityCharacter_extend E y

/-- The identity embedding coordinate of a point on a real induced torus,
viewed as a complex unit. -/
def realInducedUnit : TorusPoints ℝ T →* ℂˣ :=
  realComplexUnits.toMonoidHom.comp ((Units.map E.val.toMonoidHom).comp
    (inducedPointsEquiv E).toMonoidHom)

theorem realInducedUnit_injective : Function.Injective (realInducedUnit E) :=
  realComplexUnits.injective.comp ((Units.map_injective (f := E.val.toMonoidHom)
    E.val.injective).comp (inducedPointsEquiv E).injective)

theorem realInducedUnit_apply (x : TorusPoints ℝ T) :
    realInducedUnit E x = realComplexUnits (realEval T χ (realExtend T x)) := by
  rw [realEval_identity_extend]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem real_fix_bot (h : E = ⊥) (s : Gal(Ω/ℝ)) : s.toAlgHom.comp E.val = E.val := by
  ext x
  have hx : (x : Ω) ∈ (⊥ : IntermediateField ℝ Ω) := h ▸ x.property
  obtain ⟨a, ha⟩ := IntermediateField.mem_bot.mp hx
  change s (x : Ω) = (x : Ω)
  rw [← ha, AlgEquiv.commutes]

omit [FiniteDimensional ℝ E] in
private theorem real_move_top (h : E = ⊤) : (σ).symm.toAlgHom.comp E.val ≠ E.val := by
  intro he
  apply realProjection_j_ne_one
  rw [show (σ).symm = σ from realProjection_j_inv] at he
  ext x
  exact DFunLike.congr_fun he ⟨x, h.symm ▸ IntermediateField.mem_top⟩

private theorem realInduced_pairing :
    latticePairing U χ (ρ σ ν) = if E = ⊤ then 0 else 1 := by
  rw [identityCharacter_pairing_conjugate]
  by_cases h : E = ⊤
  · rw [ite_eq_left h, ite_eq_right (real_move_top E h)]
  · rw [ite_eq_right h, ite_eq_left (real_fix_bot E ((realSubextension_dichotomy E).resolve_right h) _)]

section Affine

private local instance : IsAffine (inducedTorus E).X.left := by
  let := (inducedTorus_isTorus E).isConnectedReductive_of_fieldSplitting.isAffineHom
  exact isAffine_of_isAffineHom (inducedTorus E).X.hom

theorem realInducedUnit_norm (v : Ωˣ) :
    realInducedUnit E (realPointNorm T (cocharacterPoint U ν v)) =
      if E = ⊤ then realComplexUnits v else realComplexUnits v * star (realComplexUnits v) := by
  rw [realInducedUnit_apply, realExtend_norm, realNorm_apply, realConj_cocharacter T hT,
    map_mul, realEval_cocharacter, realEval_cocharacter, identityCharacter_identityCocharacter,
    zpow_one, realInduced_pairing]
  split
  · rw [zpow_zero, mul_one]
  · rw [zpow_one, map_mul, realComplexUnits_conj]

/-- Over the base subfield the identity cocharacter is fixed. -/
def realBottomFixed (h : E = ⊥) : realFixed T :=
  ⟨ofAdd ν, identityCocharacter_fixed E σ (real_fix_bot E h σ)⟩

theorem realInducedUnit_sign (h : E = ⊥) :
    realInducedUnit E (realPointSign T hT (realBottomFixed E h)) = -1 := by
  rw [realInducedUnit_apply, realExtend_sign]
  change realComplexUnits (realEval T χ (cocharacterPoint U ν (-1))) = -1
  rw [realEval_cocharacter, identityCharacter_identityCocharacter, zpow_one, realComplexUnits_neg_one]

/-- Reciprocity written on the real points of the induced torus. -/
def realInducedPoint : weilSubgroup q E →* TorusPoints ℝ T :=
  (inducedPointsEquiv E).symm.toMonoidHom.comp (realReciprocity E)

private theorem realInducedUnit_point (w : weilSubgroup q E) :
    realInducedUnit E (realInducedPoint E w) =
      realComplexUnits (Units.map E.val.toMonoidHom (realReciprocity E w)) := by
  change realComplexUnits (Units.map E.val.toMonoidHom (inducedPointsEquiv E
    ((inducedPointsEquiv E).symm (realReciprocity E w)))) = _
  rw [MulEquiv.apply_symm_apply]

private theorem realInducedUnit_bottom (w : weilSubgroup q E) (h : E ≠ ⊤) :
    (realInducedUnit E (realInducedPoint E w) : ℂ) = (abelianCoordinate w.val : ℝ) := by
  rw [realInducedUnit_point, realReciprocity, dite_eq_right h]
  change realClosureEquiv.symm (E.val (algebraMap ℝ E (abelianCoordinate w.val : ℝ))) = _
  rw [AlgHom.commutes, AlgEquiv.commutes]
  rfl

theorem realInducedPoint_ofComplex (u : ℂˣ) :
    realInducedPoint E ⟨ofComplex u, ofComplex_mem_weilSubgroup E u⟩ =
      realPointNorm T (cocharacterPoint U ν (realComplexUnits.symm u)) := by
  apply realInducedUnit_injective E
  rw [realInducedUnit_norm, ContinuousMulEquiv.apply_symm_apply]
  split
  · rename_i h
    rw [realInducedUnit_point, realReciprocity, dite_eq_left h]
    apply Units.ext
    change realClosureEquiv.symm (realClosureEquiv (u : ℂ)) = _
    rw [AlgEquiv.symm_apply_apply]
  · rename_i h
    apply Units.ext
    rw [realInducedUnit_bottom E _ h]
    change (abelianCoordinate (ofComplex u) : ℝ) = (u : ℂ) * star (u : ℂ)
    rw [abelianCoordinate_ofComplex, complexNorm_apply, Complex.star_def, Complex.mul_conj]

omit [FiniteDimensional ℝ E] in
private theorem real_ne_top_of_j (hj : j ∈ weilSubgroup q E) : E ≠ ⊤ := by
  intro h
  exact Bool.noConfusion (parity_eq_false_of_mem_top E h ⟨j, hj⟩)

theorem realInducedPoint_j (hj : j ∈ weilSubgroup q E) :
    realInducedPoint E ⟨j, hj⟩ =
      realPointSign T hT (realBottomFixed E
        ((realSubextension_dichotomy E).resolve_right (real_ne_top_of_j E hj))) := by
  apply realInducedUnit_injective E
  rw [realInducedUnit_sign]
  apply Units.ext
  rw [realInducedUnit_bottom E _ (real_ne_top_of_j E hj)]
  change (abelianCoordinate j : ℝ) = (-1 : ℂ)
  rw [abelianCoordinate_j, Units.val_neg, Units.val_one, Complex.ofReal_neg, Complex.ofReal_one]

variable (z : ordinaryCocycles (torusAction ℝ Ω (inducedTorus E)) q)

theorem realCorrespondence_induced_ofComplex (u : ℂˣ) :
    realCorrespondence T hT z (realInducedPoint E ⟨ofComplex u, ofComplex_mem_weilSubgroup E u⟩) =
      AnalyticDual.character ρ (z.val (ofComplex u)) (ofAdd ν) := by
  rw [realInducedPoint_ofComplex, realCorrespondence_norm, realNormCharacter_apply,
    ContinuousMulEquiv.apply_symm_apply]
  rfl

theorem realCorrespondence_induced_j (hj : j ∈ weilSubgroup q E) :
    realCorrespondence T hT z (realInducedPoint E ⟨j, hj⟩) =
      AnalyticDual.character ρ (z.val j) (ofAdd ν) := by
  rw [realInducedPoint_j, realCorrespondence_sign]
  rfl

theorem realCorrespondence_induced (w : weilSubgroup q E) :
    realCorrespondence T hT z (realInducedPoint E w) =
      AnalyticDual.character ρ (z.val w.val) (ofAdd ν) := by
  obtain ⟨w, hw⟩ := w
  rcases realWeil_cases w with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · exact realCorrespondence_induced_ofComplex E z u
  · have hu := ofComplex_mem_weilSubgroup E u
    have hj : j ∈ weilSubgroup q E := by
      simpa only [inv_mul_cancel_left] using (weilSubgroup q E).mul_mem
        ((weilSubgroup q E).inv_mem hu) hw
    change realCorrespondence T hT z (realInducedPoint E (⟨ofComplex u, hu⟩ * ⟨j, hj⟩)) =
      AnalyticDual.character ρ (z.val (ofComplex u * j)) (ofAdd ν)
    rw [map_mul, map_mul, realCorrespondence_induced_ofComplex, realCorrespondence_induced_j,
      z.property, realProjection_ofComplex, one_smul, map_mul]
    rfl

end Affine

theorem real_isInducedNormalized : IsInducedNormalized q realReciprocity realCorrespondence :=
  fun E _ z w => realCorrespondence_induced E z w

end Langlands.Endoscopy.TorusLLC
