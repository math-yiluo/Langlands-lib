import Langlands.Global.AdelicIntertwiningLeviQuotient
import Langlands.Global.AdelicIntrinsicStandardFamily
import Langlands.Global.AdelicLeviFibreConstantTerm

/-! # Intrinsic constant terms of normalized Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions AdelicSubgroupPoints

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (I : StandardIndex F G fam.i fam.ν)

local notation "M" => fam.M I
local notation "jM" => fam.l I ≫ fam.p I
local instance : IsAffineHom (M).X.hom := (fam.isCompatible I).levi.isConnectedReductive.isAffineHom
local notation "low" => fam.intrinsicStandardFamily I

/-- Taking the constant term of a normalized Levi slice along an intrinsic standard
parabolic agrees with the normalized slice of the corresponding ambient constant term. -/
def NormalizedLeviSliceConstantTermStatement : Prop :=
  ∀ (Q : StandardIndex F G fam.i fam.ν) (hQI : Q ≤ I) {φ : AdelicGroupPoints F G → ℂ},
    Continuous φ →
    IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) φ →
    ∀ (k : AdelicGroupPoints F G) (m : AdelicGroupPoints F M),
      (low).constantTerm (fam.intrinsicStandardIndex I Q hQI)
        (fun x => normalizedLeviValue (fam.p I) (fam.l I) φ x k) m =
      normalizedLeviValue (fam.p I) (fam.l I) (fam.constantTerm Q φ) m k

set_option maxHeartbeats 1800000 in
theorem constantTerm_normalizedLeviSlice : fam.NormalizedLeviSliceConstantTermStatement I := by
  intro Q hQI φ hc hInv k m
  let J := fam.intrinsicStandardIndex I Q hQI
  let w := (low).iU J ≫ (low).p J
  let W := SubgroupFunctor.range w
  let lam := -halfModulusParameter F (fam.P I)
  let c := parameterPower F (fam.P I) lam (map F M (fam.P I) (fam.l I) m)
  have hW : W = (SubgroupFunctor.range (fam.iU Q ≫ fam.p Q)).comap jM := by
    change SubgroupFunctor.range ((low).iU J ≫ (low).p J) = _
    rw [(low).range_radical_eq_standardUnipotent J, fam.range_radical_eq_standardUnipotent Q]
    exact ((fam.intrinsicStandardRootData I).2.2.2 Q.val hQI).2.2
  have hpow (u : adelicPoints F M W) :
      parameterPower F (fam.P I) lam (map F M (fam.P I) (fam.l I) u.val) = 1 := by
    obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp u.property
    change map F ((low).U J) M w v = u.val at hv
    have hlog : characterLog F (fam.P I) (map F M (fam.P I) (fam.l I) u.val) = 0 := by
      rw [← hv, characterLog_map, characterLog_map,
        characterLog_eq_zero_of_isUnipotent ((low).isUnipotentRadical J).1.isUnipotent v,
        map_zero, map_zero]
    exact InducedInnerProductIntegrable.parameterPower_of_characterLog_eq_zero lam hlog
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F M W) :=
    (low).compactSpace_radicalRationalQuotient J
  have hcompare := fam.subgroupConstantTerm_leviFibre w hQI hW hc hInv k m
  change subgroupConstantTerm F w (fun x => normalizedLeviValue (fam.p I) (fam.l I) φ x k) m =
    normalizedLeviValue (fam.p I) (fam.l I) (fam.constantTerm Q φ) m k
  calc
    _ = c * subgroupConstantTerm F w (fam.leviFibre I φ k) m := by
      unfold subgroupConstantTerm
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      let u : adelicPoints F M W := y.out
      change normalizedLeviValue (fam.p I) (fam.l I) φ (u.val * m) k =
        c * fam.leviFibre I φ k (u.val * m)
      rw [normalizedLeviValue, map_mul (map F M (fam.P I) (fam.l I)),
        InducedInnerProductIntegrable.parameterPower_mul, hpow u, one_mul,
        leviFibre, map_comp_apply_of_hom, map_mul (map F M (fam.P I) (fam.l I))]
    _ = _ := by rw [hcompare]; rfl

/-- A norm-one left factor leaves the normalizing character at the fixed Levi argument. -/
theorem constantTerm_normalizedLeviSlice_mul_of_mem_normOne
    (Q : StandardIndex F G fam.i fam.ν) (hQI : Q ≤ I)
    {φ : AdelicGroupPoints F G → ℂ} (hc : Continuous φ)
    (hInv : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F (fam.p I) (fam.iU I) (fam.l I)) φ)
    (k : AdelicGroupPoints F G) (b : normOneSubgroup F M) (m : AdelicGroupPoints F M) :
    (low).constantTerm (fam.intrinsicStandardIndex I Q hQI)
        (fun x => normalizedLeviValue (fam.p I) (fam.l I) φ x k) (b.val * m) =
      parameterPower F (fam.P I) (-halfModulusParameter F (fam.P I))
        (map F M (fam.P I) (fam.l I) m) *
          fam.constantTerm Q φ (map F M G jM b.val * (map F M G jM m * k)) := by
  have hlog : characterLog F (fam.P I) (map F M (fam.P I) (fam.l I) b.val) = 0 := by
    rw [characterLog_map, (characterLog_eq_zero_iff F M _).mpr b.property, map_zero]
  rw [fam.constantTerm_normalizedLeviSlice I Q hQI hc hInv, normalizedLeviValue,
    map_mul (map F M (fam.P I) (fam.l I)),
    InducedInnerProductIntegrable.parameterPower_mul,
    InducedInnerProductIntegrable.parameterPower_of_characterLog_eq_zero _ hlog,
    one_mul]
  simp only [map_mul, map_comp_apply_of_hom, mul_assoc]

end Langlands.Global.StandardParabolicFamily
