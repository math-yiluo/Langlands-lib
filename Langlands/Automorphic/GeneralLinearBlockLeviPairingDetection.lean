import Langlands.Automorphic.GeneralLinearBlockLeviSliceSeparation
import Langlands.Automorphic.GeneralLinearCuspidalDatumSquareIntegrable
import Langlands.Global.AdelicLeviFibreCuspidality
import Langlands.Global.AdelicRelativeCorootIwasawaMeasure

/-! # Detection by pairings on the norm-one block Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3000000

namespace Langlands.Automorphic.DiscreteHeckeIsolation

open Langlands.Global Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints GeneralLinearGroupPoints
  GeneralLinearStandardFamily StandardParabolicFamily PositiveRealTorus
  AdelicBlockEisensteinGeometry AdelicBlockScalarSections LeftCosetSpace

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {n k : ℕ}
  (d : Fin (k + 1) → ℕ) (hd : ∑ i, (d i + 1) = n)

local notation "G" => groupScheme (Fin n) (CommRingCat.of F)
local notation "B" => cuspidalDatumShape d hd
local notation "fam" => family F n
local notation "J" => blockIndex F n (cuspidalDatumShape d hd)
local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "M" => StandardParabolicFamily.M (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "l" => StandardParabolicFamily.l (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "p" => StandardParabolicFamily.p (family F n) (blockIndex F n (cuspidalDatumShape d hd))
local notation "M₁" => normOneSubgroup F M
local notation "νM" => normOneRationalQuotientHaarMeasure F M
local notation "H" => relativePositiveSubgroup (l ≫ p) ((fam).a J)
local notation "K" => standardCompactPoints F n
local notation "ΓP" => parabolicQuotientSubgroup F p ((fam).iU J) l
local notation "leviMap" => AdelicGroupPoints.map F M G (l ≫ p)
local notation "rel" => (fam).relativeSplitPoint J
local notation "coeff" => blockCoefficient F B

private local instance (s : ℕ) : IsAffine (groupScheme (Fin s) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin s) _

private local instance (s : ℕ) : LocallyOfFiniteType (groupScheme (Fin s) (CommRingCat.of F)).X.hom :=
  have := (isConnectedReductive_generalLinear F (Fin s)).smooth
  inferInstance

/-- Norm-one Levi pairings with pure block coefficients detect a continuous
relatively cuspidal function whose split and compact Levi slices are square-integrable. -/
def GeneralLinearBlockLeviPairingDetectionStatement : Prop :=
  ∀ (f : A → ℂ), Continuous f → IsLeftInvariantUnder F G ΓP f → (fam).IsCuspidalAlong J f →
    (∀ (b : H) (u : K), MemLp (normOneRationalRestriction
      ((fam).leviFibre J f (rel b * u.val))) 2 νM) →
    (∀ (S : ∀ i, CuspidalOperatorRealization F (d i)),
      (∀ i, CuspidalPairPoles.IsTrivialOnSplitCentre (S i)) →
      ∀ (v : ∀ i, (S i).Space) (b : H) (u : K),
        (fam).leviPairing J f (rel b * u.val)
          (coeff (datumRealizations d hd S) v ∘ blockLeviAdelicEquiv F B) = 0) →
    (fun x : A₁ => f x.val) =ᵐ[(Measure.haar : Measure A₁)] 0

set_option maxRecDepth 4096 in
private theorem datumCoefficient_on_blockQuotient
    (S : ∀ i, CuspidalOperatorRealization F (d i)) (v : ∀ i, (S i).Space)
    (q : NormOneRationalQuotient F M) (i : Fin (k + 1)) :
    ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
        (adelicHomeomorph F (d i + 1) (blockLeviNormOneQuotientEquiv F B q i).out.val) =
      ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
        (blockLeviAdelicEquiv F B q.out.val i) := by
  let ψ := ContinuousRationalFunctions.evaluate F (d i + 1) ((S i).realization.toContinuous (v i))
  let ψ' := ψ ∘ adelicHomeomorph F (d i + 1)
  let Gᵢ := groupScheme (Fin (d i + 1)) (CommRingCat.of F)
  have hψ' : IsLeftInvariantUnder F Gᵢ (rationalSubgroup F Gᵢ) ψ' := by
    rintro _ ⟨r, rfl⟩ y
    change ψ (adelicHomeomorph F (d i + 1) (rational F Gᵢ r * y)) =
      ψ (adelicHomeomorph F (d i + 1) y)
    rw [map_mul, adelicHomeomorph_rational]
    exact ContinuousRationalFunctions.evaluate_rational F (d i + 1)
      ((S i).realization.toContinuous (v i)) (rationalEquiv F (d i + 1) r) (adelicHomeomorph F (d i + 1) y)
  let m := blockLeviNormOneEquiv F B q.out i
  let Γᵢ := rationalNormOneSubgroup F Gᵢ
  have hRep : blockLeviNormOneQuotientEquiv F B q i = mk Γᵢ m :=
    congrArg (fun q' => blockLeviNormOneQuotientEquiv F B q' i) (Quotient.out_eq q).symm
  calc
    _ = normOneRationalRestriction ψ' (blockLeviNormOneQuotientEquiv F B q i) := rfl
    _ = normOneRationalRestriction ψ' (mk Γᵢ m) :=
      congrArg (normOneRationalRestriction ψ') hRep
    _ = ψ' m.val := normOneRationalRestriction_mk hψ' m
    _ = _ := congrArg ψ (adelicHomeomorph_blockLeviNormOneEquiv F B q.out i)

set_option maxRecDepth 4096 in
theorem generalLinearBlockLeviPairingDetection :
    GeneralLinearBlockLeviPairingDetectionStatement F d hd := by
  classical
  intro f hf hInv hCusp hLp hTest
  have hSlice (b : H) (u : K) (m : M₁) :
      f (leviMap m.val * (rel b * u.val)) = 0 := by
    let g := rel b * u.val
    let slice := (fam).leviFibre J f g
    have hs := (fam).continuous_leviFibre J hf g
    have hsInv := (fam).isLeftInvariantUnder_leviFibre J hInv g
    have hsCusp := (fam).leviFibreCuspidality J f hf hInv hCusp g
    have hZero : normOneRationalRestriction slice =ᵐ[νM] 0 := by
      apply generalLinearBlockLeviSliceSeparation F d hd slice hs hsInv hsCusp (hLp b u)
      intro S hS v
      refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)) (hTest S hS v b u)
      apply congrArg (normOneRationalRestriction slice q * ·)
      apply congrArg (starRingEnd ℂ)
      change (∏ i : Fin (k + 1), ContinuousRationalFunctions.evaluate F (d i + 1)
        ((S i).realization.toContinuous (v i))
        (adelicHomeomorph F (d i + 1) (blockLeviNormOneQuotientEquiv F B q i).out.val)) =
        ∏ i : Fin (k + 1), ContinuousRationalFunctions.evaluate F (d i + 1)
          ((S i).realization.toContinuous (v i)) (blockLeviAdelicEquiv F B q.out.val i)
      exact Finset.prod_congr rfl fun i _ => datumCoefficient_on_blockQuotient F d hd S v q i
    let : (νM).IsOpenPosMeasure := isOpenPosMeasure_discreteQuotientMeasure
      (rationalNormOneSubgroup F M) (isDiscrete_rationalNormOneSubgroup F M) Measure.haar
    have hPoint := congrFun (Measure.eq_of_ae_eq hZero
      (continuous_normOneRationalRestriction hs hsInv) continuous_const)
        (mk (rationalNormOneSubgroup F M) m)
    rwa [normOneRationalRestriction_mk hsInv] at hPoint
  let hK := isIwasawaCompact_p F n (fam).bot
  obtain ⟨_, _, _, _, _, _, hMeasure, _⟩ := (fam).relativeCorootIwasawaMeasure J hK
  change ∀ᵐ x ∂(Measure.haar : Measure A₁), f x.val = 0
  rw [← hMeasure.map_eq]
  apply (ae_map_iff hMeasure.measurable.aemeasurable
    (measurableSet_eq_fun (hf.comp continuous_subtype_val).measurable measurable_const)).2
  refine Filter.Eventually.of_forall fun x => ?_
  obtain ⟨⟨u, t, m⟩, k'⟩ := x
  change f ((fam).relativeCorootGroupCoordinates J hK ((u, t, m), k')).val = 0
  rw [(fam).relativeCorootGroupCoordinates_val J hK, mul_assoc]
  have hu : u.val ∈ ΓP := by
    apply Subgroup.mem_sup_left
    exact u.property
  rw [hInv _ hu]
  let b := ((fam).relativeSplitCoordinatesEquiv J).symm t
  change f ((rel b * leviMap m.val) * k'.val) = 0
  have hComm : Commute (rel b) (leviMap m.val) := by
    unfold relativeSplitPoint
    exact (positivePointMap_commute F M ((fam).A J) ((fam).a J)
      ((fam).isCompatible J).splitComponent.1.2 b.val m.val).map (leviMap)
  rw [hComm.eq, mul_assoc]
  exact hSlice b k' m

end Langlands.Automorphic.DiscreteHeckeIsolation
