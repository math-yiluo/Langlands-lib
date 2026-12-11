import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanSubgroupRegular
import Langlands.Representation.RealReductive.DiscreteSeriesIdentityComponentConstituent
import Langlands.Representation.RealReductive.EllipticCartanOccurrenceAverage
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.IdentityComponentRegularCharacterTransferProof
import Langlands.Representation.RealReductive.RegularCharacterTranslation

/-! # The central action determined by an elliptic Cartan numerator -/

noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)}

variable (hc : R.IsConnectedRealPoints) (hell : R.IsEllipticCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P)

local notation "hI" => connectedRealPointsInnerType A G R hc
local notation "H" => Subgroup.connectedComponentOfOne R.zeroGroup
local notation "S" => RealReductiveGroup.identityComponent (R.zeroReductive hI)
local notation "i" =>
  ContinuousMulEquiv.symm (RealReductiveGroup.fullSliceEquiv S
    (R.zeroGroup_identityComponent_zeroReductive hI))
local notation "Btilde" => R.rhoCover 𝔥 P
local notation "Btilde₀" => R.rhoCoverOnIdentityComponent 𝔥 P
local notation "proj" => R.rhoCoverProjection 𝔥 P
local notation "reg" => R.rhoCoverRegularSet 𝔥 P
local notation "den" => R.weylDenominator 𝔥 P
local notation "W" => R.cartanWeylGroup 𝔥
local notation "J" => cartanIdentityComponentWeylSubgroup R 𝔥
local notation "ZB" => R.cartanCentralSubgroup 𝔥
local notation "weylMap" => rhoCoverWeylMap hc (And.left hell) hP
local notation "ε" => cartanWeylSignature hc (And.left hell) (P := P)

/-- The character of the central Cartan subgroup obtained from the canonical central lifts. -/
def rhoCoverCentralCharacter (η : Btilde →* ℂˣ) : ZB →* ℂˣ :=
  η.comp (rhoCoverCentralLift hI P)

set_option maxHeartbeats 400000 in
/-- A nonzero local numerator for a seed with no negative-signature stabilizer
determines the action of the central Cartan elements in the identity component. -/
theorem action_centralCartan_of_identityComponentCartanFormula
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {τ : HilbertRepresentation.{v, w} H}
    (hU : τ.IsUnitary) (hIrr : τ.IsIrreducible)
    {Φ : (S).zeroGroup → ℂ}
    (hΦ : IsRegularCharacterFunction τ (1 : (S).splitComponent →* ℂˣ)
      ((R.zeroGroupIdentityComponentMeasure μ).comap (S).zeroGroup.subtype) Φ)
    {η : Btilde →* ℂˣ} (hη : Continuous η) (hN : ¬ R.HasNegativeRhoCoverWeylStabilizer 𝔥 P η)
    {d : ℂ} (hd : d ≠ 0)
    (hnum : ∀ (x : Btilde) (hx : x ∈ Btilde₀), x ∈ reg →
      den x * Φ (i ⟨proj x, hx⟩) = d * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ))
    (z : ZB) (hz : (z.1 : R.zeroGroup) ∈ H) (v : τ.Space) :
    τ.action ⟨z.1, hz⟩ v = (rhoCoverCentralCharacter hc η z : ℂ) • v := by
  let zH : H := ⟨z.1, hz⟩
  have hzH : zH ∈ Subgroup.center H := Subgroup.mem_center_iff.mpr fun y =>
    Subtype.ext (Subgroup.mem_center_iff.mp z.2 (y : R.zeroGroup))
  obtain ⟨a, ha⟩ := Archimedean.exists_eq_scalar_of_unitary_commute τ.action hU hIrr
    (τ.action zH) fun y => (show Commute zH y from
      (Subgroup.mem_center_iff.mp hzH y).symm).map τ.action
  have hscalar (y : τ.Space) : τ.action zH y = a • y := by
    rw [ha, smul_apply, ContinuousLinearMap.id_apply]
  obtain ⟨x, hx, hxreg, hne⟩ := exists_identityComponentCartanAlternant_ne_zero hc hell hP hη hN
  let ztilde := rhoCoverCentralLift hI P z
  have hzx : ztilde * x ∈ Btilde₀ := (Btilde₀).mul_mem hz hx
  have hzxreg := (centralLift_mul_mem_rhoCoverRegularSet hI z x).mpr hxreg
  let R₀ := R.zeroReductive hI
  let S₀ := R₀.identityComponent
  let htop := R.zeroGroup_identityComponent_zeroReductive hI
  let i₀ := (S₀.fullSliceEquiv htop).symm
  let xH : H := ⟨proj x, hx⟩
  let zxH : H := ⟨proj (ztilde * x), hzx⟩
  have hnumx : den x * Φ (i₀ xH) = d * ∑ᶠ j : J, ε j * (η (weylMap j x) : ℂ) :=
    hnum x hx hxreg
  have hnumzx : den (ztilde * x) * Φ (i₀ zxH) =
      d * ∑ᶠ j : J, ε j * (η (weylMap j (ztilde * x)) : ℂ) := hnum _ hzx hzxreg
  have hnx : den x * Φ (i₀ xH) ≠ 0 := hnumx.symm ▸ mul_ne_zero hd hne
  let : SecondCountableTopology R.zeroGroup := R.secondCountableTopology_zeroGroup
  let μH := R.zeroGroupIdentityComponentMeasure μ
  let : μH.IsHaarMeasure := R.isHaarMeasure_zeroGroupIdentityComponentMeasure hI μ
  have hopen : IsOpen (S₀.zeroGroup : Set H) := by
    rw [htop, Subgroup.coe_top]
    exact isOpen_univ
  let ν := μH.comap S₀.zeroGroup.subtype
  let : ν.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (f := S₀.zeroGroup.subtype) (mH := inferInstance) μH
      hopen.isOpenEmbedding_subtypeVal
  change IsRegularCharacterFunction τ (1 : S₀.splitComponent →* ℂˣ) ν Φ at hΦ
  have hxG : R.IsRegular ((xH : R.zeroGroup) : G) :=
    R.isRegular_of_mem_rhoCoverRegularSet hc hell.1 hP
      (fun _ hα => R.finrank_cartanRootSpace_eq_one hell.1 hα) hxreg
  have hxS : S₀.IsRegular (i₀ xH : H) :=
    (R₀.isRegular_identityComponent_iff xH).mpr
      ((R.isRegular_zeroReductive_iff hI xH).mpr hxG)
  have htranslated := S₀.regularCharacterFunction_mul_of_mem_center
    (Bridge.isInnerType_identityComponent R₀ (R.zeroReductive_isInnerType hI))
    continuous_one hΦ (i₀ zH) hzH a hscalar (i₀ xH) hxS
  have hproj : zxH = zH * xH := by
    apply Subtype.ext
    change (proj (ztilde * x) : R.zeroGroup) = (z.1 : R.zeroGroup) * (proj x : R.zeroGroup)
    exact congrArg (R.cartanSubgroup 𝔥).subtype (map_mul proj ztilde x)
  have hleft : den (ztilde * x) * Φ (i₀ zxH) = a * (den x * Φ (i₀ xH)) := by
    calc
      _ = den x * Φ (i₀ (zH * xH)) :=
        congrArg₂ (· * ·) (weylDenominator_centralLift_mul hI z x) (congrArg (fun y => Φ (i₀ y)) hproj)
      _ = den x * (a * Φ (i₀ xH)) :=
        congrArg (den x * ·) ((congrArg Φ (map_mul i₀ zH xH)).trans htranslated)
      _ = _ := mul_left_comm _ _ _
  have hright : den (ztilde * x) * Φ (i₀ zxH) = (η ztilde : ℂ) * (den x * Φ (i₀ xH)) := by
    let : Finite W := R.finite_cartanWeylGroup_of_thetaStable hI hell.1
    let : Fintype J := Fintype.ofFinite J
    have hfixed (j : J) : weylMap j ztilde = ztilde :=
      rhoCoverWeylMap_centralLift hc hell.1 hP j z
    rw [hnumzx, hnumx]
    simp only [finsum_eq_sum_of_fintype, map_mul, hfixed, Units.val_mul]
    rw [mul_left_comm (η ztilde : ℂ) d]
    apply congrArg (d * ·)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have heq : a = (η ztilde : ℂ) := mul_right_cancel₀ hnx (hleft.symm.trans hright)
  exact (hscalar v).trans (congrArg (· • v) heq)

end Langlands.RealReductive.RealReductiveGroup
