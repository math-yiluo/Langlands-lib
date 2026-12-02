import Langlands.Geometry.Building.TorusFiltration.QuotientFunctoriality
import Langlands.Geometry.Building.TorusFiltration.PositivePowerSaturation

/-! # Degree powers on minimal congruent quotients -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 4000

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "p" => ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))

/-- A natural number prime to the residue characteristic is a unit of the
integers of the maximal unramified field. -/
theorem isUnit_natCast_fixedFieldIntegers_of_coprime (n : ℕ) (hn : n.Coprime p) :
    IsUnit (n : O) := by
  have hprime : Nat.Prime p := by
    let : Algebra 𝓀[F] (IsLocalRing.ResidueField O) := (residueToFixedField F).toAlgebra
    rw [← Algebra.ringChar_eq 𝓀[F] (IsLocalRing.ResidueField O)]
    exact CharP.prime_ringChar 𝓀[F]
  apply (IsLocalRing.residue_ne_zero_iff_isUnit _).mp
  rw [map_natCast]
  exact fun h => (hprime.coprime_iff_not_dvd.mp hn.symm) ((ringChar.spec _ n).mp h)

variable (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] (hT : IsTorus T.toGrp)
  (r s : ℝ≥0)

omit [IsAffine T.X.left] in
private theorem point_comp_degree
    {U : Over (Spec (CommRingCat.of K))} (n : ℕ) (x : U ⟶ T.X) :
    x ≫ (CommGroupScheme.groupHom ((n : ℤ) • 𝟙 T)).hom.hom = x ^ n := by
  rw [comp_groupHom_zsmul x (n : ℤ) (𝟙 T), zpow_natCast]
  change (x ≫ (𝟙 T.toGrp : T.toGrp ⟶ T.toGrp).hom.hom) ^ n = _
  rw [Grp.id_hom_hom, Category.comp_id]

/-- The degree power acts by the same power on the point quotient. -/
theorem minimalCongruentQuotientMap_degree (n : ℕ) (q : minimalCongruentQuotient F T hT r s) :
    minimalCongruentQuotientMap F hT hT ((n : ℤ) • 𝟙 T) r s q = q ^ n := by
  refine QuotientGroup.induction_on q fun x => ?_
  change (QuotientGroup.mk' _)
    (minimalCongruentPointsMap F hT hT ((n : ℤ) • 𝟙 T) r x) =
      (QuotientGroup.mk' ((minimalCongruentPoints F T hT s).subgroupOf
        (minimalCongruentPoints F T hT r)) x) ^ n
  rw [← map_pow]
  apply congrArg (QuotientGroup.mk' _)
  apply Subtype.ext
  exact point_comp_degree F T n x.val

/-- The differential of a degree power acts by multiplication by that
degree on the Lie quotient. -/
theorem minimalCongruentLieQuotientMap_degree (n : ℕ)
    (q : minimalCongruentLieQuotient F T hT r s) :
    minimalCongruentLieQuotientMap F hT hT ((n : ℤ) • 𝟙 T) r s q = n • q := by
  refine Submodule.Quotient.induction_on _ q fun X => ?_
  let P := (minimalCongruentLie F T hT s).comap (minimalCongruentLie F T hT r).subtype
  change P.mkQ _ = n • P.mkQ X
  rw [← map_nsmul]
  apply congrArg P.mkQ
  apply Subtype.ext
  change GenericLie.map O (CommGroupScheme.groupHom ((n : ℤ) • 𝟙 T)) X.val = n • X.val
  apply (GenericLie.equiv O T.toGrp).injective
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [GenericLie.map_apply, LinearEquiv.apply_symm_apply, map_nsmul]
  exact point_comp_degree F T n (GenericLie.equiv O T.toGrp X.val).toMul.val

/-- The degree power is injective on a positive-depth point quotient for
degree prime to the residue characteristic. -/
theorem minimalCongruentQuotient_pow_injective_of_coprime (hr : 0 < r)
    (n : ℕ) (hn : n.Coprime p) :
    Function.Injective (fun q : minimalCongruentQuotient F T hT r s => q ^ n) := by
  intro q q' he
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q'
  have he' : (QuotientGroup.mk (x ^ n) : minimalCongruentQuotient F T hT r s) =
      QuotientGroup.mk (y ^ n) := by
    exact ((QuotientGroup.mk' _).map_pow x n).trans (he.trans
      ((QuotientGroup.mk' _).map_pow y n).symm)
  have hm := QuotientGroup.eq_iff_div_mem.mp he'
  change ((x.val : rationalPoints T.toGrp) ^ n / y.val ^ n) ∈
    minimalCongruentPoints F T hT s at hm
  rw [← div_pow] at hm
  have hp : x.val / y.val ∈ minimalCongruentPlus F T hT 0 :=
    Set.mem_iUnion.mpr ⟨⟨r, hr⟩, (minimalCongruentPoints F T hT r).div_mem x.property y.property⟩
  exact QuotientGroup.eq_iff_div_mem.mpr
    (minimalCongruentPoints_mem_of_coprime_pow F T hT hp s hn hm)

end Langlands.Geometry.Building
