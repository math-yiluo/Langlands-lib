import Langlands.BaseChange.Unitary.SimilitudeLevelCharacter
import Langlands.BaseChange.Unitary.PrincipalSeriesSphericalSummand
import Langlands.Representation.Twist.SubquotientDefinitions
import Langlands.Representation.SemisimpleIntertwining

/-! # Semisimplicity up to a character twist on the level Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace PrincipalSeries.BorelData

variable {L : Type*} [Group L] [TopologicalSpace L] [LocallyCompactSpace L]
  [NonarchimedeanGroup L] (BL : BorelData L)

/-- Semisimplicity of the principal series induced from any unramified unitary character. -/
def UnitarySemisimple : Prop :=
  ∀ χ : BL.UnramifiedCharacter, χ.IsUnitary →
    Representation.IsSemisimpleRepresentation (BL.principalSeries χ).representation

/-- Multiplication of sections by `ν` identifies the twisted action with the principal
series of the product character. -/
def twistRepresentationEquiv (ν : L →* ℂˣ) (hνU : ∀ x ∈ BL.borel.U, ν x = 1)
    (hνK : ∀ x ∈ BL.level.subgroup, ν x = 1) {χ₁ χ₂ : BL.UnramifiedCharacter}
    (h : ∀ m, χ₂.toMonoidHom m = χ₁.toMonoidHom m * ν m) :
    (twist ν (BL.principalSeries χ₁).representation).Equiv
      (BL.principalSeries χ₂).representation where
  toLinearEquiv := BL.twistEquiv ν hνU hνK h
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply BL.principalSeries_ext
    intro x
    change (ν x : ℂ) * ((ν g : ℂ) * BL.eval χ₁ f (x * g)) =
      (ν (x * g) : ℂ) * BL.eval χ₁ f (x * g)
    rw [map_mul, Units.val_mul, mul_assoc]

theorem semisimple_of_twist (hunit : BL.UnitarySemisimple)
    (ν : L →* ℂˣ) (hνU : ∀ x ∈ BL.borel.U, ν x = 1) (hνK : ∀ x ∈ BL.level.subgroup, ν x = 1)
    (χ : BL.UnramifiedCharacter)
    (habs : ∀ m : BL.borel.M, ‖(χ.toMonoidHom m : ℂ)‖ = ‖(ν m : ℂ)‖) :
    Representation.IsSemisimpleRepresentation (BL.principalSeries χ).representation := by
  let χu : BL.UnramifiedCharacter :=
    { toMonoidHom := χ.toMonoidHom * (ν.comp BL.borel.M.subtype)⁻¹
      trivial_on_level := by
        intro t ht
        rw [MonoidHom.mem_ker, MonoidHom.mul_apply, χ.trivial_on_level ht, one_mul,
          MonoidHom.inv_apply, MonoidHom.comp_apply, Subgroup.coe_subtype,
          hνK _ (show ((t : L)) ∈ BL.level.subgroup from ht), inv_one] }
  have hu : χu.IsUnitary := by
    intro t
    change ‖((χ.toMonoidHom t * (ν t)⁻¹ : ℂˣ) : ℂ)‖ = 1
    have hne : ‖(ν t : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr (Units.ne_zero _)
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, habs t]
    exact mul_inv_cancel₀ hne
  have he (m : BL.borel.M) : χ.toMonoidHom m = χu.toMonoidHom m * ν m := by
    change χ.toMonoidHom m = χ.toMonoidHom m * (ν m)⁻¹ * ν m
    rw [inv_mul_cancel_right]
  exact Langlands.Representation.isSemisimpleRepresentation_of_equiv
    ((twistSubrepresentationOrderIso ν (BL.principalSeries χu).representation).complementedLattice_iff.mp
      (hunit χu hu)) (BL.twistRepresentationEquiv ν hνU hνK he)

end PrincipalSeries.BorelData

namespace SimilitudeModel

open PrincipalSeries

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

theorem standardLevi_principalSeries_semisimple [Fintype C.unitary.W]
    (P' : StandardLeviShape C.unitary)
    (hunit : (C.standardLeviPrincipalSeriesBorel P').UnitarySemisimple)
    (χ' : (C.standardLeviPrincipalSeriesBorel P').UnramifiedCharacter)
    (ρ : C.standardLevi P' →* ℂˣ)
    (hρU : ∀ x ∈ (C.standardLeviPrincipalSeriesBorel P').borel.U, ρ x = 1)
    (hρK : ∀ x ∈ (C.standardLeviPrincipalSeriesBorel P').level.subgroup, ρ x = 1)
    (a : ℝ) (c : C.unitary.W × Fin n → ℝ)
    (hc : ∀ w (x y : Fin n), (P'.blocks w).coordinateBlock x = (P'.blocks w).coordinateBlock y →
      c (w, x) = c (w, y))
    (habs : ∀ t : (C.standardLeviPrincipalSeriesBorel P').borel.M,
      ‖(χ'.toMonoidHom t : ℂ)‖ = Real.exp (a * ∑ y : C.unitary.W × Fin n,
        c y * (C.diagonalOrd ⟨((t : C.standardLevi P') : C.G), t.2⟩ y.1 y.2 : ℝ)) *
          ‖(ρ t : ℂ)‖) :
    Representation.IsSemisimpleRepresentation
      ((C.standardLeviPrincipalSeriesBorel P').principalSeries χ').representation := by
  refine (C.standardLeviPrincipalSeriesBorel P').semisimple_of_twist hunit
    (C.levelCharacter P' a c * ρ) (fun x hx => ?_) (fun x hx => ?_) χ' (fun t => ?_)
  · rw [MonoidHom.mul_apply, hρU x hx, mul_one]
    refine C.levelCharacter_eq_one P' a c x fun w β => ?_
    rw [blockOrd, C.blockDet_eq_one_of_mem_N P' w β x hx, Units.val_one, LocalFieldData.ord_one]
  · rw [MonoidHom.mul_apply, hρK x hx, mul_one]
    exact C.levelCharacter_eq_one P' a c x fun w β => C.blockOrd_eq_zero_of_mem_K P' w β x hx
  · rw [MonoidHom.mul_apply, Units.val_mul, norm_mul, norm_levelCharacter,
      C.levelExponent_of_mem_T P' c hc _ t.2, habs t]

private theorem norm_restricted_character.{v} {L G : Type v} [Group L] [TopologicalSpace L] [Group G]
    [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace L]
    [NonarchimedeanGroup L] {BL : PrincipalSeries.BorelData L} {B : PrincipalSeries.BorelData G}
    (e : BL.BorelEmbedding B) (χ : B.UnramifiedCharacter) (t : BL.borel.M) :
    ‖((e.character χ).toMonoidHom t : ℂ)‖ =
      ‖(χ.toMonoidHom (e.torusEquiv t) : ℂ)‖ * ‖(e.halfModulusRatio t : ℂ)‖ := by
  rw [← norm_mul, ← Units.val_mul]
  rfl

theorem levelShape_principalSeries_semisimple [Fintype C.unitary.W] (h2 : IsUnit (2 : S))
    (Tc : PrincipalSeries.TorusCoordinates C.principalSeriesBorel)
    (R : PrincipalSeries.RootData Tc)
    (hR : C.HasMatrixRootData Tc R (C.fullMatrixChart h2).incl none)
    (χ : C.principalSeriesBorel.UnramifiedCharacter) (hχ : R.IsAntidominant χ)
    {P' : StandardLeviShape C.unitary}
    (hP' : P' = StandardLeviShape.levelShape none ((C.fullMatrixChart h2).lambda Tc χ)
      ((C.fullMatrixChart h2).isLevelParameter_lambda Tc R hR χ hχ))
    (hunit : (C.standardLeviPrincipalSeriesBorel P').UnitarySemisimple) :
    Representation.IsSemisimpleRepresentation
      ((C.standardLeviPrincipalSeriesBorel P').principalSeries
      ((C.principalSeriesBorel.restrictEmbedding (C.standardLevi P') (C.isClosed_standardLevi P')
        (C.torus_le_standardLevi P')).character χ)).representation := by
  obtain ⟨c, hc, hnorm⟩ := (C.fullMatrixChart h2).exists_norm_eq_exp Tc χ
  have hunimod : Aubert.General.IsUnimodularModulus C.principalSeriesBorel.borel.U
      C.principalSeriesBorel.borel.closed_U :=
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
      (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
  refine C.standardLevi_principalSeries_semisimple P' hunit _ (C.leviHalfModulus P')
    (C.leviHalfModulus_eq_one_of_mem_unipotent h2 P') (C.leviHalfModulus_eq_one_of_mem_level P')
    (Real.log (Tc.q : ℝ)) c (fun w x y hxy => hc w x y ?_) (fun t => ?_)
  · subst hP'
    exact ((StandardLeviShape.coordinateBlock_levelShape_eq_iff _ w x y).mp hxy).2
  · have hratio : (C.principalSeriesBorel.restrictEmbedding (C.standardLevi P')
        (C.isClosed_standardLevi P') (C.torus_le_standardLevi P')).halfModulusRatio t =
        C.leviHalfModulus P' t :=
      (C.radicalComplement P').halfModulusRatio_apply _ _ hunimod t
    refine (norm_restricted_character _ χ t).trans ?_
    rw [hnorm]
    exact congrArg₂ (· * ·) rfl (congrArg (fun u : ℂˣ => ‖(u : ℂ)‖) hratio)

theorem standardLevi_levelShape_principalSeries_semisimple [Fintype C.unitary.W]
    (h2 : IsUnit (2 : S)) (Q : StandardLeviShape C.unitary)
    (Tc : PrincipalSeries.TorusCoordinates (C.standardLeviPrincipalSeriesBorel Q))
    (R : PrincipalSeries.RootData Tc)
    (hR : C.HasMatrixRootData Tc R (C.leviMatrixChart h2 Q).incl (some Q))
    (χ : (C.standardLeviPrincipalSeriesBorel Q).UnramifiedCharacter)
    (hχ : R.IsAntidominant χ) {P' : StandardLeviShape C.unitary}
    (hP' : P' = StandardLeviShape.levelShape (some Q) ((C.leviMatrixChart h2 Q).lambda Tc χ)
      ((C.leviMatrixChart h2 Q).isLevelParameter_lambda Tc R hR χ hχ))
    (hle : C.standardLevi P' ≤ C.standardLevi Q)
    (hunit : (C.standardLeviPrincipalSeriesBorel P').UnitarySemisimple) :
    Representation.IsSemisimpleRepresentation
      ((C.standardLeviPrincipalSeriesBorel P').principalSeries
      ((C.standardLeviEmbedding hle).character χ)).representation := by
  obtain ⟨c, hc, hnorm⟩ := (C.leviMatrixChart h2 Q).exists_norm_eq_exp Tc χ
  have hunimod : Aubert.General.IsUnimodularModulus C.principalSeriesBorel.borel.U
      C.principalSeriesBorel.borel.closed_U :=
    Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ _
      (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
  refine C.standardLevi_principalSeries_semisimple P' hunit _
    (C.leviHalfModulus P' * ((C.leviHalfModulus Q).comp (Subgroup.inclusion hle))⁻¹)
    (fun x hx => ?_) (fun x hx => ?_)
    (Real.log (Tc.q : ℝ)) c (fun w x y hxy => hc w x y ?_) (fun t => ?_)
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      C.leviHalfModulus_eq_one_of_mem_unipotent h2 P' x hx,
      C.leviHalfModulus_eq_one_of_mem_unipotent h2 Q (Subgroup.inclusion hle x)
        ((C.standardLeviEmbedding hle).map_unipotent x hx), inv_one, mul_one]
  · rw [MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply,
      C.leviHalfModulus_eq_one_of_mem_level P' x hx,
      C.leviHalfModulus_eq_one_of_mem_level Q (Subgroup.inclusion hle x)
        ((C.standardLeviEmbedding hle).map_level x hx), inv_one, mul_one]
  · subst hP'
    exact ((StandardLeviShape.coordinateBlock_levelShape_eq_iff _ w x y).mp hxy).2
  · have hratio : (C.standardLeviEmbedding hle).halfModulusRatio t =
        (C.leviHalfModulus P' * ((C.leviHalfModulus Q).comp (Subgroup.inclusion hle))⁻¹) t := by
      rw [C.standardLeviEmbedding_halfModulusRatio hle t,
        (C.radicalComplement P').halfModulusRatio_apply _ _ hunimod t,
        (C.radicalComplement Q).halfModulusRatio_apply _ _ hunimod
          ((C.standardLeviEmbedding hle).torusEquiv t)]
      rfl
    rw [norm_restricted_character, hnorm, hratio]
    rfl

end SimilitudeModel

end Langlands.BaseChange.Unitary
