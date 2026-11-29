import Langlands.Global.AdelicNestedExponentRestriction
import Langlands.Global.AdelicConstantTermSplitComponent
import Langlands.Global.AdelicCuspidalProductVanishing
import Langlands.Global.AdelicIntertwiningElementaryChainStatement
import Langlands.Global.CuspidalTestExpansion.TranslateSpan
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Global.AdelicSplitComponentShifts

/-! # Normalized inducing exponents vanish on the outer split component -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme AdelicGroupPoints Langlands.HarishChandraSchwartz
  RestrictionSplitCentre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "Forms" => AdelicGroupPoints F G → ℂ

attribute [local instance] positiveSplitComponentCommGroup

/-- Every nonzero raw exponent component of the inner constant term of a
split-equivariant inducing form restricts to the outer half-modulus parameter. -/
def InducingExponentCentreStatement : Prop :=
  ∀ (I Q : Idx) (hQI : Q ≤ I) (φ : Forms),
    fam.IsRadicalInvariant I φ →
    IsSplitComponentEquivariant (fam.p I) (fam.l I) φ →
    ∀ (ν : ComplexCharacterParameter F (fam.P Q)) (f : Forms),
      f ∈ fam.translateSpan Q (fam.constantTerm Q φ) → f ≠ 0 →
      fam.HasUnnormalizedExponent Q ν f →
      fam.nestedExponentRestrict hQI (ν - halfModulusParameter F (fam.P Q)) = 0

set_option maxHeartbeats 2400000 in
theorem inducingExponentCentre : fam.InducingExponentCentreStatement := by
  intro I Q hQI φ hU hφ ν f hf hne hExp
  obtain ⟨degree, hPoly⟩ := hExp
  have hOuter : fam.HasUnnormalizedExponent I (fam.nestedExponentRestrict hQI ν) f :=
    ⟨degree, fam.nestedPolynomialOrbitRestriction Q I hQI ν degree f hPoly⟩
  have hEigen (a : fam.positiveSplitComponent I) :
      fam.unnormalizedAction I a φ = fam.halfModulus I a.val • φ := by
    obtain ⟨s, hs, ha⟩ := a.property
    let m := map F (fam.A I).toGrp (fam.M I) (fam.a I) s
    have hm : m ∈ canonicalSubgroup F (fam.M I) :=
      imageSubgroup_eq_canonicalSubgroup (fam.isCompatible I).splitComponent ▸ ⟨s, hs, rfl⟩
    have hmap : map F (fam.M I) (fam.P I) (fam.l I) m = a.val := by
      rw [← map_comp_apply_of_hom]
      exact ha
    funext g
    simpa only [unnormalizedAction, Pi.smul_apply, smul_eq_mul, halfModulus, hmap] using hφ m hm g
  have heq : fam.nestedExponentRestrict hQI ν = halfModulusParameter F (fam.P I) := by
    apply (eisensteinPositiveParameters F G (fam.P I) (fam.M I) (fam.A I) (fam.p I)
      (fam.l I) (fam.a I) (fam.rootPresentation I)).2
    funext a
    let T : Module.End ℂ Forms := fam.splitComponentRepresentation I a
    let z := fam.halfModulus I a.val
    have hEigCT : T (fam.constantTerm Q φ) = z • fam.constantTerm Q φ := by
      change fam.unnormalizedAction I a (fam.constantTerm Q φ) = _
      rw [← fam.constantTerm_unnormalizedAction_of_radicalInvariant hQI a hU,
        hEigen a, fam.constantTerm_const_smul]
    obtain ⟨b, hb⟩ := fam.exists_positiveSplitComponent_lift hQI a
    have hPoint : map F (fam.P Q) G (fam.p Q) b.val = map F (fam.P I) G (fam.p I) a.val := by
      rw [← fam.nestedParabolicHom_comp hQI, map_comp_apply_of_hom, hb]
    have hShift : fam.splitComponentRepresentation Q b = T := by
      apply LinearMap.ext
      intro v
      funext g
      change v (map F (fam.P Q) G (fam.p Q) b.val * g) =
        v (map F (fam.P I) G (fam.p I) a.val * g)
      rw [hPoint]
    have hSpan : fam.translateSpan Q (fam.constantTerm Q φ) ≤ T.eigenspace z := by
      apply Submodule.span_le.mpr
      rintro _ ⟨x, rfl⟩
      apply Module.End.mem_eigenspace_iff.mpr
      have hComm := commute_jointFamily (fam.splitComponentRepresentation Q) b x
      rw [hShift] at hComm
      rw [← Module.End.mul_apply, hComm.eq, Module.End.mul_apply, hEigCT, map_smul]
    have h1 : f ∈ T.genEigenspace z 1 := hSpan hf
    let w := parameterPower F (fam.P I) (fam.nestedExponentRestrict hQI ν) a.val
    obtain ⟨m, hm⟩ := (mem_jointGenEigenspace.mp
      (fam.mem_jointGenEigenspace_of_hasUnnormalizedExponent I hOuter)) a
    have h2 : f ∈ T.genEigenspace w m :=
      Module.End.mem_genEigenspace_nat.mpr (LinearMap.mem_ker.mpr hm)
    change w = z
    by_contra h
    exact hne ((Submodule.disjoint_def.mp (T.disjoint_genEigenspace h _ _)) f h2 h1)
  rw [map_sub, heq, fam.nestedExponentRestrict_halfModulusParameter hQI, sub_self]

end Langlands.Global.StandardParabolicFamily
