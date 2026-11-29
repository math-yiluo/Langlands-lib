import Langlands.Global.AdelicNestedLeviHalfModulus
import Langlands.Global.AdelicNormalizedLeviTests
import Langlands.Global.AdelicConstantTermTransitivity

/-! # Normalized inducing functions on the parabolic inside a Levi -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions
open InducedInnerProductIntegrable (parameterPower_mul parameterPower_add parameterPower_zero
  parameterPower_map_of_mem_normOne parameterPower_of_characterLog_eq_zero)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {L J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam L J) (j : t.P ⟶ fam.P L)
  (l : fam.M L ⟶ t.P)
  {U : GroupScheme (Spec (CommRingCat.of F))} (iU : U ⟶ t.P)

local notation "GA" => AdelicGroupPoints F G
local notation "M" => fam.M J
local notation "MA" => AdelicGroupPoints F M
local notation "Q" => fam.P J
local notation "δ" => halfModulusParameter F Q
local notation "leviMap" => map F M G (fam.l J ≫ fam.p J)
local notation "lA" => map F M Q (fam.l J)
local notation "ΓL" => parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)
local notation "Γt" => parabolicQuotientSubgroup F t.p iU l

private instance innerClosed : IsClosedImmersion t.p.hom.hom.left := t.parabolic.isClosedSubgroup
private instance innerAffine : IsAffine t.P.X.left := isAffine_of_isAffineHom t.p.hom.hom.left
private instance innerFinite : LocallyOfFiniteType t.P.X.hom :=
  IsClosedSubgroup.locallyOfFiniteType (j := t.p) t.parabolic.isClosedSubgroup

set_option maxHeartbeats 900000 in
/-- Removing the outer half modulus makes the restricted split-component covariance the
intrinsic covariance of the parabolic inside the outer Levi. -/
theorem normalizedLeviFibre_nestedCovariance
    (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) (hl : l ≫ j = fam.l L)
    {φ : GA → ℂ} (hφ : IsSplitComponentEquivariant (fam.p L) (fam.l L) φ) (k : GA) :
    IsSplitComponentEquivariant t.p l (fam.normalizedLeviFibre J φ k) := by
  intro a ha m
  let x := map F (fam.M L) t.P l a
  let y := map F t.P M t.p x
  have he : map F t.P (fam.P L) j x = map F (fam.M L) (fam.P L) (fam.l L) a := by
    dsimp only [x]
    rw [← map_comp_apply_of_hom, hl]
  have ham : leviMap y = map F (fam.P L) G (fam.p L) (map F (fam.M L) (fam.P L) (fam.l L) a) := by
    dsimp only [y]
    rw [← map_comp_apply_of_hom t.p, ← hj, map_comp_apply_of_hom j, he]
  have hOuter : map F t.P Q (t.p ≫ fam.l J) x = lA y := map_comp_apply_of_hom t.p x
  have hδ := t.nestedLeviHalfModulus j hj x
  rw [he, hOuter] at hδ
  have hcancel : parameterPower F Q δ (lA y) * parameterPower F Q (-δ) (lA y) = 1 := by
    rw [← parameterPower_add, add_neg_cancel, parameterPower_zero]
  change fam.normalizedLeviFibre J φ k (y * m) =
    parameterPower F t.P (halfModulusParameter F t.P) x * fam.normalizedLeviFibre J φ k m
  unfold normalizedLeviFibre leviFibre
  rw [map_mul (leviMap) y m, mul_assoc, ham, hφ a ha, hδ, map_mul (lA) y m, parameterPower_mul]
  calc
    _ = (parameterPower F Q δ (lA y) * parameterPower F Q (-δ) (lA y)) *
        (parameterPower F t.P (halfModulusParameter F t.P) x *
          (φ (leviMap m * k) * parameterPower F Q (-δ) (lA m))) := by ring
    _ = _ := by rw [hcancel, one_mul]

set_option maxHeartbeats 1050000 in
/-- The normalized inner restriction is invariant under the intrinsic parabolic quotient
subgroup, using the matched rational Levi and the range of the inner radical. -/
theorem normalizedLeviFibre_nestedInvariant
    (hj : j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J) (hl : l ≫ j = fam.l L)
    (hu : LeviSubgroup.IsGeometricUnipotentRadical iU)
    (hRange : SubgroupFunctor.range (iU ≫ t.p ≫ fam.l J ≫ fam.p J) ≤
      SubgroupFunctor.range (fam.iU L ≫ fam.p L))
    {φ : GA → ℂ} (hφ : IsLeftInvariantUnder F G ΓL φ) (k : GA) :
    IsLeftInvariantUnder F M Γt (fam.normalizedLeviFibre J φ k) := by
  have hA (a : MA) (ha : leviMap a ∈ ΓL) (hzero : characterLog F M a = 0) (m : MA) :
      fam.normalizedLeviFibre J φ k (a * m) = fam.normalizedLeviFibre J φ k m := by
    have hzero' : characterLog F Q (lA a) = 0 := by rw [characterLog_map, hzero, map_zero]
    unfold normalizedLeviFibre leviFibre
    rw [map_mul (leviMap), mul_assoc, hφ _ ha, map_mul (lA), parameterPower_mul,
      parameterPower_of_characterLog_eq_zero _ hzero', one_mul]
  apply isLeftInvariantUnder_sup
  · rintro _ ⟨u, rfl⟩ m
    let a := map F U M (iU ≫ t.p) u
    have ha : leviMap a ∈ ΓL := by
      apply Subgroup.mem_sup_left
      change leviMap a ∈ (SubgroupFunctor.range (fam.iU L ≫ fam.p L)).carrier _
      rw [← map_comp_apply_of_hom, Category.assoc]
      exact hRange _ ⟨u, rfl⟩
    have hzero : characterLog F M a = 0 := by
      dsimp only [a]
      rw [characterLog_map, characterLog_eq_zero_of_isUnipotent hu.1.isUnipotent, map_zero]
    exact hA a ha hzero m
  · rintro _ ⟨r, rfl⟩ m
    let a := map F (fam.M L) M (l ≫ t.p) (rational F (fam.M L) r)
    have ha : leviMap a ∈ ΓL := by
      apply Subgroup.mem_sup_right
      refine ⟨r, ?_⟩
      change map F (fam.M L) G (fam.l L ≫ fam.p L) (rational F (fam.M L) r) = leviMap a
      rw [← map_comp_apply_of_hom, Category.assoc, ← hj, ← Category.assoc, hl]
    have hzero : characterLog F M a = 0 := by
      dsimp only [a]
      rw [characterLog_map, characterLog_rational, map_zero]
    exact hA a ha hzero m

variable {K : Subgroup (AdelicGroupPoints F G)}
  {N d e : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsG : SmoothOfRelativeDimension d G.X.hom)
  (hsM : SmoothOfRelativeDimension e (fam.M J).X.hom)
  (hcG : AdelicDifferentialCommutator F G hsG)
  (hcM : AdelicDifferentialCommutator F (fam.M J) hsM)

local notation "KM" => K.comap (leviMap).toMonoidHom
local notation "K∞" => K.comap (ofInfinite F G).toMonoidHom
local notation "KM∞" => (KM).comap (ofInfinite F M).toMonoidHom
local notation "ρM" => (fam.l J ≫ fam.p J) ≫ rho

/-- The normalized restriction of an ambient inducing function is an automorphic
function on the corresponding parabolic quotient inside the outer Levi. -/
def NestedLeviNormalizedAutomorphyStatement : Prop :=
  L ≤ J → j ≫ fam.p L = t.p ≫ fam.l J ≫ fam.p J → l ≫ j = fam.l L →
    LeviSubgroup.IsGeometricUnipotentRadical iU →
    SubgroupFunctor.range (iU ≫ t.p ≫ fam.l J ≫ fam.p J) ≤
      SubgroupFunctor.range (fam.iU L ≫ fam.p L) →
    0 < N → IsClosedSubgroup rho →
    IsMaximalCompactSubgroup F G K → IsMaximalCompactSubgroup F M KM →
    ∀ φ : GA → ℂ, IsAutomorphicFunctionOn F G hsG hcG ΓL K∞ rho φ →
      ∀ k : K, IsAutomorphicFunctionOn F M hsM hcM Γt KM∞ ρM (fam.normalizedLeviFibre J φ k.val)

set_option maxHeartbeats 1500000 in
theorem nestedLeviNormalizedAutomorphy :
    t.NestedLeviNormalizedAutomorphyStatement (K := K) j l iU rho hsG hsM hcG hcM := by
  intro hLJ hj hl hu hRange hN hρ hK hMax φ hφ k
  let hJ := fam.isCompatible J
  let root : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, hJ⟩
  have hm := Langlands.Plancherel.parabolicRadical_isIso_subgroupMultiplication root fam.connectedReductive
    (fam.isUnipotentRadical J)
  have huOuter : IsLeftInvariantUnder F G (parabolicUnipotentImage F (fam.p J) (fam.iU J)) φ := by
    intro x hx
    exact hφ.1 x (Subgroup.mem_sup_left (fam.radical_le_of_le hLJ _ hx))
  let : IsClosedImmersion (𝟙 M : M ⟶ M).hom.hom.left := by
    change IsClosedImmersion (𝟙 (fam.M J).X.left)
    infer_instance
  let hId : IsIwasawaCompact (𝟙 M) KM := by
    refine ⟨hMax.1, Set.eq_univ_of_forall fun m => ?_⟩
    exact ⟨m, ⟨m, by simp⟩, 1, (KM).one_mem, mul_one m⟩
  let lam := parameterRestrict (fam.l J) (-δ)
  let f := fam.leviFibre J φ k.val
  have hTwist : hId.parameterTwist f lam = fam.normalizedLeviFibre J φ k.val := by
    funext m
    have hH : hId.height m = characterLog F M m := by simpa using hId.height_map m
    change f m * hId.heightPower lam m = f m * parameterPower F Q (-δ) (lA m)
    rw [IsIwasawaCompact.heightPower, hH]
    change f m * parameterPower F M (parameterRestrict (fam.l J) (-δ)) m =
      f m * parameterPower F Q (-δ) (lA m)
    rw [parameterPower_pullback]
  have hρM : IsClosedSubgroup ρM := (hJ.levi.isClosedSubgroup.comp hJ.parabolic.isClosedSubgroup).comp hρ
  have hsm : IsAdelicSmoothFunction F M f :=
    isAdelicSmoothFunction_translatedLeviRestriction (fam.l J) hφ.2.1 k.val
  have hKfin : IsInfiniteSubgroupFiniteFunction F M KM∞ f :=
    compactFinite_translatedLeviRestriction (fam.l J) hK hφ.2.2.1 k
  have hZ : IsCenterFiniteFunction F M hsM hcM f :=
    isCenterFiniteFunction_translatedLeviRestriction (fam.l J) (fam.iU J)
      fam.connectedReductive hJ.parabolic (fam.isUnipotentRadical J) hJ.levi hm hsG hsM hcG hcM
      hφ.2.1 huOuter hφ.2.2.2.1 k.val
  have hg : HasModerateGrowthFunction F M ρM f :=
    fam.hasModerateGrowthFunction_leviFibre hN J hφ.2.2.2.2 k.val
  refine ⟨t.normalizedLeviFibre_nestedInvariant j l iU hj hl hu hRange hφ.1 k.val, ?_⟩
  rw [← hTwist]
  exact ⟨hId.isAdelicSmoothFunction_parameterTwist hMax hsM hsm lam,
    hId.isInfiniteSubgroupFiniteFunction_parameterTwist hKfin lam,
    hId.isCenterFiniteFunction_parameterTwist_of_isIso hsM hcM hMax hsm hZ lam,
    hId.hasModerateGrowthFunction_parameterTwist ρM hρM hg lam⟩

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
