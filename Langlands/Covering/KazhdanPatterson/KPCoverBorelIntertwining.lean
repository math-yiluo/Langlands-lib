import Langlands.Covering.BorelWeylQuotientIntegral
import Langlands.Covering.GenuineBorelEisensteinUnfolding
import Langlands.Covering.KazhdanPatterson.KPCoverBorelWeylQuotient
import Langlands.Covering.KazhdanPatterson.KPCoverStandardBorelLift
import Langlands.Covering.KazhdanPatterson.KPEisensteinGenericInjectivity

/-! # The standard Borel intertwining integral on the Kazhdan–Patterson cover -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open Langlands.GeneralLinear Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.GeneralLinearStandardFamily
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}

local notation "G" => kpLinearScheme K r
local notation "pStd" => StandardParabolicFamily.p (family K r) (kpBorelIndex K r)
local notation "uStd" => StandardParabolicFamily.iU (family K r) (kpBorelIndex K r)
local notation "W" => SubgroupFunctor.range (uStd ≫ pStd)
local notation "N" => AdelicSubgroupPoints.adelicPoints K G W
local notation "X" => FullUpper (Adeles K) r
local notation "hK" => isIwasawaCompact_p_blockIndex K r (BlockShape.singletons r)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance

private local instance kpStandardBorelRadical_affine :
    IsAffine ((family K r).U (kpBorelIndex K r)).X.left :=
  isAffine_left_of_isClosedSubgroup K (uStd ≫ pStd) (by
    unfold IsClosedSubgroup
    infer_instance)

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : MeasurableSpace (X) := borel _
private local instance : BorelSpace (X) := ⟨rfl⟩
private local instance : SecondCountableTopology (X) :=
  (unitriangularPatternHomeomorph (R := Adeles K) fullUpperPattern
    fullUpperTransitive).secondCountableTopology
private local instance (s : Equiv.Perm (Fin r)) : MeasurableSpace (WeylMinus (Adeles K) s) :=
  borel _
private local instance (s : Equiv.Perm (Fin r)) : BorelSpace (WeylMinus (Adeles K) s) := ⟨rfl⟩

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hpowers : ∀ a : A, a ^ n = 1)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D

variable (s : Equiv.Perm (Fin r))

local notation "wPoint" => permPoint (CommRingCat.of K) s
local notation "wA" => innerAdelicPoint K G wPoint
local notation "Γ" => intertwiningRationalSubgroup K pStd uStd (uStd ≫ pStd) wA
local notation "Λ" => MonoidHom.range (weylPlusRational s⁻¹ K)
local notation "jStd" => MonoidHom.comp (kpStandardBorelUnipotentLift D hpowers)
  (Subgroup.inclusion (adelicPoints_range_le_parabolicUnipotentImage K pStd uStd))

/-- The unnormalized intertwining integral on the cover for the standard Borel, at the
character parameter corresponding to the coordinate tuple `ν`. -/
def kpStandardBorelIntertwiningIntegral (f : E → ℂ) (ν : Fin r → ℂ) (g : E) : ℂ :=
  intertwiningIntegral hK (kpCoverProjection D) (kpCoverRationalLift D σ) uStd
    (uStd ≫ pStd) jStd wPoint f (kpBorelParameter K r ν) g

private theorem flatBorelFamily_unipotent_mul {Y : Type w} [Group Y] {π : Y →* AdelicGL K r}
    {a : Y} (ha : π a ∈ upperUnipotent r (Adeles K)) {f : Y → ℂ}
    (hf : ∀ y, f (a * y) = f y) (ν : Fin r → ℂ) (y : Y) :
    flatBorelFamily π f ν (a * y) = flatBorelFamily π f ν y := by
  obtain ⟨t, ht⟩ := exists_isBorelIwasawaDiagonal (π y)
  have ht' : IsBorelIwasawaDiagonal (π (a * y)) t := by
    rw [map_mul]
    simpa only [one_mul] using ht.mul_left (s := 1) ha.1 (fun i => by simpa using ha.2 i)
  rw [isFlatBorelFamily_flatBorelFamily π f _ _ _ ht',
    isFlatBorelFamily_flatBorelFamily π f _ _ _ ht, hf]

private theorem continuous_flatBorelFamily_section {Y : Type w} [Group Y] [TopologicalSpace Y]
    {π : Y →* AdelicGL K r} (hπ : Continuous π) {f : Y → ℂ} (hf : Continuous f)
    (ν : Fin r → ℂ) : Continuous (flatBorelFamily π f ν) := by
  let family (z : (Fin r → ℂ) × Y) := flatBorelFamily π f z.1 z.2
  have hfamily : Continuous family := continuous_flatBorelFamily («p» := π) (f := f) hπ hf
  have hν : Continuous (fun y : Y => (ν, y)) := continuous_const.prodMk continuous_id
  have heq : flatBorelFamily π f ν = family ∘ fun y => (ν, y) := rfl
  rw [heq]
  exact hfamily.comp hν

variable {c : ℤ}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hσ : ∀ x, kpNumberFieldAdelicProjection D (σ x) = AdelicGL.rational K r x)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The standard Borel integral on the cover equals the matrix integral over the inversion
entries, applied to the flat family of the inducing section. -/
theorem kpStandardBorelIntertwiningIntegral_eq_borelIntertwiningIntegral
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (ν : Fin r → ℂ) (g : E) :
    letI := D.adelicTopology
    kpStandardBorelIntertwiningIntegral D σ hpowers s f ν g =
      borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ)
        haar s (flatBorelFamily p f ν) g := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  have : haar.IsAddHaarMeasure := hhaar.1
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ
  let hn := Nat.pos_of_neZero n
  let hcent := kpNumberFieldAdelicProjection_ker_le_center D
  let hpow := kpNumberFieldAdelicProjection_ker_pow_eq_one D hpowers
  let hsurj := kpNumberFieldAdelicProjection_surjective D
  let L := (borelUnipotentSplitting hcent hpow hn hsurj).val
  have hL : IsCompatibleBorelLift U L :=
    isCompatibleBorelLift_splitting U hn hcent hpow hsurj
  have hLp (x : upperUnipotent r (Adeles K)) : p (L x) = x.val :=
    (borelUnipotentSplitting hcent hpow hn hsurj).property x
  have hLc : Continuous L := continuous_borelUnipotentSplitting hn hcent hpow hsurj
    (kpNumberFieldAdelicProjection_isLocalHomeomorph D hOpen hπ)
  have hind := (mem_borelInducedFunctions p U _ _ ω f).mp (Submodule.mem_inf.mp hf).1
  let twist := flatBorelFamily p f ν
  have hpC : Continuous p := kpNumberFieldAdelicProjection_continuous D hOpen hπ
  have hfC : Continuous f := hind.1
  have htc : Continuous twist := continuous_flatBorelFamily_section («π» := p) hpC hfC ν
  have htu (x : upperUnipotent r (Adeles K)) (y : E) : twist (L x * y) = twist y :=
    flatBorelFamily_unipotent_mul (π := p) (a := L x) (by rw [hLp x]; exact x.property)
      (invariant_borelLift_of_block U L hL f hind.2.2.2.2 x) ν y
  let S := borelWeylSection σ L twist g s
  have hSc : Continuous S :=
    htc.comp ((continuous_const.mul (hLc.comp continuous_subtype_val)).mul continuous_const)
  have hInv (a : WeylPlus (Adeles K) s⁻¹) (x : X) :
      S (weylPlusInclusion s⁻¹ a * x) = S x := by
    let b := σ (permutation r K s⁻¹)
    change twist (b * L (a.val * x.val) * g) = twist (b * L x.val * g)
    rw [map_mul, show b * (L a.val * L x.val) * g =
      (b * L a.val * b⁻¹) * (b * L x.val * g) by group]
    have he := borelLift_weylPlus_conjugate U hn hcent hpow L hLp s⁻¹ a
    change b * L a.val * b⁻¹ = _ at he
    rw [he, htu]
  have hInv' (a : X) (ha : a ∈ Λ) (x : X) : S (a * x) = S x := by
    obtain ⟨b, rfl⟩ := ha
    exact hInv (rationalPatternHom K (weylPlusPattern s⁻¹) (weylPlusTransitive s⁻¹) b) x
  let e := kpStandardBorelRadicalMatrixHomeomorph K r
  let q := kpBorelIntertwiningQuotientEquiv K r s
  have hq := measurePreserving_kpBorelIntertwiningQuotientEquiv K r s haar hhaar
  let S' : LeftCosetSpace Λ → ℂ := fun x => S x.out
  have hS' : Measurable S' := measurable_comp_out Λ S hSc.measurable hInv'
  have htwist : parameterTwist hK (kpCoverProjection D) f (kpBorelParameter K r ν) = twist := by
    rw [parameterTwist_kpBorelParameter]
    congr 1
    apply MonoidHom.ext
    intro x
    exact (GeneralLinearGroupPoints.adelicEquiv K r).apply_symm_apply (p x)
  have hσs : kpCoverRationalLift D σ (rationalInnerPoint K G wPoint) = σ (permGL K s) :=
    congrArg σ (rationalSubgroupEquiv_rationalInnerPoint_permPoint K r s)
  have hlift (x : N) : jStd x = L (e x).val := rfl
  have harg (x : LeftCosetSpace Γ) :
      intertwiningIntegrand hK (kpCoverProjection D) (kpCoverRationalLift D σ) uStd
        (uStd ≫ pStd) jStd wPoint f (kpBorelParameter K r ν) g x = S' (q x) := by
    have hqx : q x = LeftCosetSpace.mk Λ (e x.out) := by
      conv_lhs => rw [← Quotient.out_eq x]
      rfl
    obtain ⟨a, ha, heq⟩ := out_mk_eq_mul Λ (e x.out)
    change parameterTwist hK (kpCoverProjection D) f (kpBorelParameter K r ν)
      ((kpCoverRationalLift D σ (rationalInnerPoint K G wPoint))⁻¹ * jStd x.out * g) = _
    rw [htwist, hσs, hlift, show S' (q x) = S (q x).out from rfl, hqx, heq, hInv' a ha]
    rw [← map_inv, permGL_eq_permutation, permutation_inv]
    rfl
  let chart := unitriangularPatternHomeomorph (R := Adeles K)
    (weylMinusPattern s⁻¹) (weylMinusTransitive s⁻¹)
  let reindex := MeasurableEquiv.piCongrLeft
    (fun _ : UnitriangularPatternEntry (weylMinusPattern s⁻¹) => Adeles K) (weylMinusEntryEquiv s⁻¹)
  let e' := reindex.trans chart.symm.toMeasurableEquiv
  have he' : MeasurePreserving e' (Measure.pi fun _ => haar)
      (patternAdeleMeasure K (weylMinusPattern s⁻¹) (weylMinusTransitive s⁻¹) haar) :=
    (show MeasurePreserving chart.symm _ _ from ⟨chart.symm.measurable, rfl⟩).comp
      (measurePreserving_piCongrLeft (fun _ => haar) (weylMinusEntryEquiv s⁻¹))
  have hentries (Y : permutationInversions r s⁻¹ → Adeles K) :
      S (weylMinusInclusion s⁻¹ (e' Y)) = borelIntertwiningIntegrand U s twist g Y := by
    have hi : reindex Y = Y ∘ (weylMinusEntryEquiv s⁻¹).symm := by
      funext i
      obtain ⟨j, rfl⟩ := (weylMinusEntryEquiv s⁻¹).surjective i
      simp only [reindex, MeasurableEquiv.piCongrLeft_apply_apply, Function.comp_apply,
        Equiv.symm_apply_apply]
    rw [borelIntertwiningIntegrand_eq_compatible U L hL, permGL_eq_permutation,
      ← map_inv, permutation_inv]
    change twist (σ (permutation r K s⁻¹) * L (chart.symm (reindex Y)).val * g) = _
    rw [hi]
    rfl
  unfold kpStandardBorelIntertwiningIntegral intertwiningIntegral
  calc
    _ = ∫ x : LeftCosetSpace Γ, S' (q x) ∂intertwiningMeasure K pStd uStd (uStd ≫ pStd) wA :=
      integral_congr_ae (Filter.Eventually.of_forall harg)
    _ = ∫ x : LeftCosetSpace Λ, S x.out ∂LeftCosetSpace.discreteQuotientMeasure Λ
        (isDiscrete_weylPlusRational_range K r s)
        (patternAdeleMeasure K fullUpperPattern fullUpperTransitive haar) := by
      change _ = ∫ x, S' x ∂_
      rw [← hq.map_eq, integral_map hq.measurable.aemeasurable hS'.aestronglyMeasurable]
    _ = ∫ y : WeylMinus (Adeles K) s⁻¹, S (weylMinusInclusion s⁻¹ y)
          ∂patternAdeleMeasure K (weylMinusPattern s⁻¹) (weylMinusTransitive s⁻¹) haar :=
      integral_borelWeylQuotient K s⁻¹ haar hhaar (isDiscrete_weylPlusRational_range K r s)
        S hSc.measurable hInv
    _ = _ := by
      simpa only [borelIntertwiningIntegral, hentries] using
        (he'.integral_comp' (fun y => S (weylMinusInclusion s⁻¹ y))).symm

end Langlands.KazhdanPatterson
