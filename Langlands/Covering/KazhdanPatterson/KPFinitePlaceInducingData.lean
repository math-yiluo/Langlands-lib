import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots
import Langlands.Covering.KazhdanPatterson.KPExceptionalLocalComponentProof
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntegralComparison
import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors
import Langlands.Covering.KazhdanPatterson.KPPlaceSetTorusCosets

/-! # The finite-place inducing datum in Bruhat coordinates -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 250000

namespace Langlands.KazhdanPatterson.WeilHilbertSymbol

open Filter IsDedekindDomain KTheory NumberField ValuativeRel
open GlobalClassFieldTheory.Reciprocity
open Langlands.Covering.GenuineAutomorphic Langlands.GroupTheory
open GeneralLinear (BlockShape)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  (hζ : (primitiveRoots n K).Nonempty) (p : HeightOneSpectrum (𝓞 K)) (c : ℤ)
  (hc : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup (m + 1) (placeCompletion K v)))
  (ρ : ∀ v : NumberFieldPlace K,
    (typeASteinbergProjection (m + 1) (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (m + 1 + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (m + 1 + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "v" => (Sum.inl p : NumberFieldPlace K)
set_option hygiene false in
local notation "F" => (HeightOneSpectrum.adicAbv K p).Completion
set_option hygiene false in
local notation "D₀" =>
  @WeilHilbertSymbol.kpNumberFieldAdelicCocycleData K _ _ n _ hζ (m + 1) c hc ρ J hJ s hs
set_option hygiene false in
local notation "σ" =>
  @WeilHilbertSymbol.kpFinitePlaceLocalCocycle K _ _ n _ hζ p (m + 1) c hc ρ
set_option hygiene false in
local notation "Φ" =>
  @WeilHilbertSymbol.kpFinitePlaceCoverEquiv K _ _ n _ hζ p (m + 1) c hc ρ J hJ s hs
set_option hygiene false in
local notation "η" => kpFinitePlaceHilbertPairing hζ p
set_option hygiene false in
local notation "M" => leviPreimage (singletons (m + 1)) σ
set_option hygiene false in
local notation "degreeNZ" => kpFinitePlace_natCast_ne_zero (n := n) p
set_option hygiene false in
local notation "hA" => kpFinitePlace_rootsOfUnity_pow (n := n) p

/-- The tame degree is nonzero in the residue field of a finite place. -/
theorem kpFinitePlace_residue_natCast_ne_zero
    (hv : v ∈ kpNumberFieldTamePlaces (K := K) n) : (n : 𝓀[F]) ≠ 0 := by
  let b : FML.ringOfIntegers F := ⟨(n : F)⁻¹, kpFinitePlace_inv_degree_mem_integer p hv⟩
  have hunit : IsUnit (n : FML.ringOfIntegers F) :=
    ⟨⟨n, b, Subtype.ext (mul_inv_cancel₀ degreeNZ), Subtype.ext (inv_mul_cancel₀ degreeNZ)⟩, rfl⟩
  have hr := hunit.map (IsLocalRing.residue (FML.ringOfIntegers F))
  rw [map_natCast] at hr
  exact hr.ne_zero

/-- The finite-place cover equivalence carries the torus preimage to the singleton Levi. -/
theorem kpFinitePlaceCoverEquiv_symm_mem_torus_iff (x : (σ).Extension) :
    (Φ).symm x ∈ kpLocalTorusPreimage D₀ v ↔ x ∈ M := by
  change (∃ t : Fin (m + 1) → Fˣ, GroupScheme.GeneralLinear.diagonalMatrixUnits F t =
    ((Φ).symm x).right) ↔ x ∈ M
  rw [kpFinitePlaceCoverEquiv_symm_right]
  constructor
  · rintro ⟨t, ht⟩
    exact GeneralLinear.mem_singletons_leviSubgroup_of_diagonal F
      (congrArg (fun g : GeneralLinear (m + 1) F => g.val) ht).symm
  · intro hx
    obtain ⟨t, ht⟩ := GeneralLinear.exists_diagonal_of_mem_singletons_leviSubgroup F hx
    exact ⟨t, Units.ext ht.symm⟩

variable {H : ∀ w, Subgroup ((D₀).localCocycle w).Extension}
  (hH : IsKPLocalMaximalAbelianFamily D₀ H)

set_option hygiene false in
local notation "Ω" => (H v).comap ((Φ).symm.toMonoidHom.comp (M).subtype)

/-- Send an element of the transported inducing subgroup to its restricted-product component. -/
def kpFinitePlaceInducingSubgroupToLocal : Ω →* H v :=
  (((Φ).symm.toMonoidHom.comp (M).subtype).comp (Ω).subtype).codRestrict _ fun x => x.property

set_option hygiene false in
local notation "ι" =>
  @kpFinitePlaceInducingSubgroupToLocal K _ _ n _ m hζ p c hc ρ J hJ s hs H

include hH in
theorem isMaximalCommutative_kpFinitePlaceInducingSubgroup : IsMaximalCommutative Ω := by
  apply (isMaximalCommutative_iff_centralizer_eq Ω).mpr
  ext x
  constructor
  · intro hx
    change (Φ).symm x.val ∈ H v
    apply mem_of_commute_of_isKPLocalMaximalAbelianFamily D₀ hH
      ((kpFinitePlaceCoverEquiv_symm_mem_torus_iff hζ p c hc ρ hJ s hs x.val).mpr x.property)
    intro a ha
    let y : M := ⟨Φ a, (kpFinitePlaceCoverEquiv_symm_mem_torus_iff hζ p c hc ρ hJ s hs _).mp
      (by rw [MulEquiv.symm_apply_apply]; exact hH.1 v ha)⟩
    have hy : y ∈ Ω := by
      change (Φ).symm (Φ a) ∈ H v
      rwa [MulEquiv.symm_apply_apply]
    have he := Subgroup.mem_centralizer_iff.mp hx y hy
    simpa only [Subgroup.coe_mul, map_mul, y, MulEquiv.symm_apply_apply] using
      congrArg (fun z : M => (Φ).symm z.val) he
  · intro hx
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    apply Subtype.ext
    apply (Φ).symm.injective
    change (Φ).symm (y.val * x.val) = (Φ).symm (x.val * y.val)
    rw [map_mul, map_mul]
    exact hH.2.1 v ((Φ).symm y.val) hy ((Φ).symm x.val) hx

variable (hv : v ∈ kpNumberFieldTamePlaces (K := K) n)

set_option hygiene false in
local notation "Dv" => @kpFinitePlaceIntegralSplitData K _ _ n _ (m + 1) hζ p c hc ρ J hJ s hs hv

include hH hv in
/-- A maximal abelian local group containing the integral lifts transports to the tame inducing
subgroup. Its centre and the integral torus generate the tame subgroup. -/
theorem kpFinitePlaceInducingSubgroup_eq_tame
    (hT : (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v)
    (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing η c t u) :
    Ω = kpTameInducingSubgroup σ c := by
  have hmax := isMaximalCommutative_kpFinitePlaceInducingSubgroup hζ p c hc ρ hJ s hs hH
  have htame := isMaximalCommutative_kpTameInducingSubgroup σ η c hσ
    (primitiveRoots_finitePlaceCompletion_nonempty hζ p) (Or.inr rfl)
    (kpFinitePlace_residue_natCast_ne_zero p hv)
  have hle : kpTameInducingSubgroup σ c ≤ Ω := by
    intro x hx
    obtain ⟨z, hz, u, hu, rfl⟩ := exists_mem_center_mul_torusSection σ η c hA hσ
      (kpFinitePlaceHilbertPairing_swap hζ p) hx
    refine (Ω).mul_mem (hmax.center_le hz) (hT ⟨?_, ?_⟩)
    · apply (kpFinitePlaceCoverEquiv_symm_mem_integralLevel_iff hζ p c hc ρ hJ s hs hv _).mpr
      exact sectionMap_diagonalUnits_mem_range σ Dv degreeNZ
        (isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData hζ p c hc ρ hJ s hs hv) hu
    · exact (kpFinitePlaceCoverEquiv_symm_mem_torus_iff hζ p c hc ρ hJ s hs _).mpr
        (torusSection σ u).property
  exact le_antisymm (htame.le_of_ge hmax.isMulCommutative hle) hle

set_option hygiene false in
local notation "H₀" => kpAdelicLocalProduct (K := K) (n := n) (r := m + 1) D₀ H

variable (hB : H₀ ≤ borelPreimage (kpNumberFieldAdelicProjection D₀)) (ω' : H₀ →* ℂˣ)

set_option hygiene false in
local notation "χ₀" => (ω').comp ((kpLocalSubgroupEmbedding D₀ H v).comp ι)

/-- The adelic half modulus restricted via the finite-place embedding is the local half
modulus of the singleton Levi. -/
theorem kpFinitePlace_halfModulus_eq (x : M)
    (hx : kpFinitePlaceAdelicEmbedding hζ p c hc ρ hJ s hs x.val ∈
      borelPreimage (kpNumberFieldAdelicProjection D₀)) :
    (borelHalfModulus (kpNumberFieldAdelicProjection D₀) ⟨_, hx⟩ : ℂ) =
      (((kpTorusHalfModulus σ Dv degreeNZ x : ℝ≥0) : ℝ) : ℂ) := by
  let t := torusUnits σ x
  have ht : projection σ x.val = diagonalUnits t :=
    (torusDiagonal_torusUnits σ x).symm.trans (torusDiagonal_eq_diagonalUnits t)
  have ht' : (projection σ x.val).val = Matrix.diagonal fun i => (t i : F) := by
    rw [ht]
    rfl
  rw [borelHalfModulus_kpFinitePlaceAdelicEmbedding_of_diagonal hζ c hc ρ hJ s hs p x.val t ht' hx,
    kpTorusHalfModulus_val, kpTorusModulus_eq degreeNZ x t ht']
  congr 1
  rw [Real.coe_sqrt, coe_upperRootProduct_one]
  exact (sqrt_prod_Ioi_div_eq_prod_rpow_borelRho _
    (fun i => NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _)))).symm

private theorem kpFinitePlaceSubgroupEmbedding_val (a : Ω) :
    (kpLocalSubgroupEmbedding D₀ H v (ι a)).val =
      kpFinitePlaceAdelicEmbedding hζ p c hc ρ hJ s hs a.val.val := rfl

/-- The local scalar covariance uses the transported star character times the local half
modulus. -/
theorem kpFinitePlace_normalizedInducingCharacter (a : Ω) :
    (kpLocalSphericalCharacter D₀ H hB ω' v (ι a) : ℂ) =
      (((kpTorusHalfModulus σ Dv degreeNZ a.val : ℝ≥0) : ℝ) : ℂ) * (χ₀ a : ℂ) := by
  let x := kpLocalSubgroupEmbedding D₀ H v (ι a)
  let j := kpFinitePlaceAdelicEmbedding hζ p c hc ρ hJ s hs
  let π := kpNumberFieldAdelicProjection D₀
  have hEmbed : x.val = j a.val.val := kpFinitePlaceSubgroupEmbedding_val hζ p c hc ρ hJ s hs a
  have hx : j a.val.val ∈ borelPreimage π := hEmbed ▸ hB x.property
  have hEq : (⟨x.val, hB x.property⟩ : borelPreimage π) = ⟨j a.val.val, hx⟩ :=
    Subtype.ext hEmbed
  have hδ := (congrArg (fun z : borelPreimage π => (borelHalfModulus π z : ℂ)) hEq).trans
    (kpFinitePlace_halfModulus_eq hζ p c hc ρ hJ s hs hv a.val hx)
  calc
    _ = (ω' x : ℂ) * (borelHalfModulus π ⟨x.val, hB x.property⟩ : ℂ) :=
      coe_kpLocalSphericalCharacter D₀ H hB ω' v (ι a)
    _ = (χ₀ a : ℂ) * (((kpTorusHalfModulus σ Dv degreeNZ a.val : ℝ≥0) : ℝ) : ℂ) :=
      congrArg (fun y : ℂ => (ω' x : ℂ) * y) hδ
    _ = _ := mul_comm _ _

set_option maxHeartbeats 1000000 in
private theorem kpFinitePlace_starCharacter_eq_one_of_mem_level
    (hχ : ∀ a : H v, a.val ∈ (D₀).liftedLevel v → kpLocalSphericalCharacter D₀ H hB ω' v a = 1)
    (a : Ω) (ha : a.val.val ∈ (Dv).lift.range) : χ₀ a = 1 := by
  have ht : projection σ a.val.val = diagonalUnits (torusUnits σ a.val) :=
    (torusDiagonal_torusUnits σ a.val).symm.trans (torusDiagonal_eq_diagonalUnits _)
  have hunit : ∀ i, torusUnits σ a.val i ∈ FML.unitGroup F :=
    torusUnits_mem_unitGroup_of_mem_range σ Dv degreeNZ
      (isKPNormalizedIntegralSplitData_kpFinitePlaceIntegralSplitData hζ p c hc ρ hJ s hs hv)
      (x := a.val) ha
  have hδ : kpTorusHalfModulus σ Dv degreeNZ a.val = 1 :=
    kpTorusHalfModulus_of_units degreeNZ ht hunit
  have h := kpFinitePlace_normalizedInducingCharacter hζ p c hc ρ hJ s hs hv hB ω' a
  rw [hχ (ι a) ((kpFinitePlaceCoverEquiv_symm_mem_integralLevel_iff hζ p c hc ρ hJ s hs hv _).mpr ha),
    hδ] at h
  apply Units.ext
  simpa only [Units.val_one, NNReal.coe_one, Complex.ofReal_one, one_mul] using h.symm

private theorem kpFinitePlace_starCharacter_continuous
    (hχ : ∀ a : H v, a.val ∈ (D₀).liftedLevel v → kpLocalSphericalCharacter D₀ H hB ω' v a = 1) :
    letI := (Dv).topology
    Continuous χ₀ := by
  let : TopologicalSpace (σ).Extension := (Dv).topology
  let : IsTopologicalGroup (σ).Extension := (Dv).isTopologicalGroup
  apply continuous_of_continuousAt_one χ₀
  have hO : IsOpen {a : Ω | a.val.val ∈ (Dv).lift.range} :=
    (Dv).isOpenEmbedding_lift.isOpen_range.preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hOne : (1 : Ω) ∈ {a : Ω | a.val.val ∈ (Dv).lift.range} := (Dv).lift.range.one_mem
  have he : (fun _ : Ω => (1 : ℂˣ)) =ᶠ[nhds 1] χ₀ :=
    Filter.mem_of_superset (hO.mem_nhds hOne) fun a ha =>
      (kpFinitePlace_starCharacter_eq_one_of_mem_level hζ p c hc ρ hJ s hs hv hB ω' hχ a ha).symm
  exact continuousAt_const.congr he

section PrincipalSeries

variable {ω : kpPowerCenterPreimage D₀ c →* ℂˣ}
  (hC : kpPowerCenterPreimage D₀ c ≤ H₀)
  (hω' : ∀ z : kpPowerCenterPreimage D₀ c, ω' ⟨z.val, hC z.property⟩ = ω z)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n K))
  (hω : ∀ a : rootsOfUnity n K, ω ⟨inl (D₀).cocycle a, inl_mem_kpPowerCenterPreimage D₀ c a⟩ =
    ε.val a)

/-- The faithful central character at the completion, in the local coefficient group. -/
def kpFinitePlaceFaithfulCoefficientCharacter : FaithfulCoefficientCharacter (rootsOfUnity n F) :=
  ⟨ε.val.comp (kpFinitePlaceCoefficientEquiv hζ p).symm.toMonoidHom,
    ε.property.comp (kpFinitePlaceCoefficientEquiv hζ p).symm.injective⟩

include hω' hω in
private theorem kpFinitePlace_starCharacter_coefficient
    (a : rootsOfUnity n F) (z : Ω) (hz : z.val.val = inl σ a) :
    χ₀ z = (kpFinitePlaceFaithfulCoefficientCharacter hζ p ε).val a := by
  let b := (kpFinitePlaceCoefficientEquiv hζ p).symm a
  have hb : (Φ).symm (inl σ a) = inl ((D₀).localCocycle v) b :=
    (Φ).symm_apply_eq.mpr (by rw [kpFinitePlaceCoverEquiv_inl]; exact
      (congrArg (inl σ) ((kpFinitePlaceCoefficientEquiv hζ p).apply_symm_apply a)).symm)
  let z₀ : kpPowerCenterPreimage D₀ c := ⟨inl (D₀).cocycle b, inl_mem_kpPowerCenterPreimage D₀ c b⟩
  have he : kpLocalSubgroupEmbedding D₀ H v (ι z) = ⟨z₀.val, hC z₀.property⟩ := by
    classical
    apply Subtype.ext
    change (D₀).localEmbedding v ((Φ).symm z.val.val) = inl (D₀).cocycle b
    rw [hz, hb, RestrictedProductCocycleData.localEmbedding_inl]
  calc
    χ₀ z = ω' (kpLocalSubgroupEmbedding D₀ H v (ι z)) := rfl
    _ = ω' ⟨z₀.val, hC z₀.property⟩ := congrArg ω' he
    _ = ω z₀ := hω' z₀
    _ = ε.val b := hω b
    _ = (kpFinitePlaceFaithfulCoefficientCharacter hζ p ε).val a := rfl

set_option maxHeartbeats 1000000 in
include hH hω' hω in
/-- The genuine principal-series datum of the local star character at a tame place. -/
def kpFinitePlacePrincipalSeriesCharacter
    (hχ : ∀ a : H v, a.val ∈ (D₀).liftedLevel v → kpLocalSphericalCharacter D₀ H hB ω' v a = 1) :
    KPPrincipalSeriesCharacter σ Dv (kpFinitePlaceFaithfulCoefficientCharacter hζ p ε) := by
  refine ⟨Ω, isMaximalCommutative_kpFinitePlaceInducingSubgroup hζ p c hc ρ hJ s hs hH, χ₀,
    kpFinitePlace_starCharacter_continuous hζ p c hc ρ hJ s hs hv hB ω' hχ, ?_⟩
  intro a
  exact kpFinitePlace_starCharacter_coefficient hζ p c hc ρ hJ s hs ω' hC hω' ε hω a _ rfl

variable (hχ : ∀ a : H v, a.val ∈ (D₀).liftedLevel v → kpLocalSphericalCharacter D₀ H hB ω' v a = 1)

set_option hygiene false in
local notation "P" =>
  kpFinitePlacePrincipalSeriesCharacter hζ p c hc ρ hJ s hs hH hv hB ω' hC hω' ε hω hχ

/-- The transported character is trivial on its intersection with the lifted integral level. -/
theorem kpFinitePlacePrincipalSeriesCharacter_isCanonicalTame
    (hT : (D₀).liftedLevel v ⊓ kpLocalTorusPreimage D₀ v ≤ H v)
    (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing η c t u) :
    (P).IsCanonicalTame σ Dv c :=
  ⟨kpFinitePlaceInducingSubgroup_eq_tame hζ p c hc ρ hJ s hs hH hv hT hσ,
    kpFinitePlace_starCharacter_eq_one_of_mem_level hζ p c hc ρ hJ s hs hv hB ω' hχ⟩

/-- The central character of the transported datum inherits exceptionality from the adelic
power-centre character. -/
theorem kpFinitePlacePrincipalSeriesCharacter_isExceptional
    (hcoeff : ∀ (w : NumberFieldPlace K) (α : TypeARoot (m + 1 + 1))
      (a b : (placeCompletion K w)ˣ),
        ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (hex : IsKPAdelicExceptionalCharacter D₀ c ω)
    (hσ : ∀ t u : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing η c t u) :
    IsKPExceptionalCharacter σ η c hA hσ (P).centralCharacter :=
  kpExceptionalLocalComponent K n hζ (m + 1) c hc ρ J hJ s hs hcoeff ω hex p (P).centralCharacter
    (fun _ hz => hω' ⟨_, hz⟩) hσ

end PrincipalSeries

end Langlands.KazhdanPatterson.WeilHilbertSymbol
