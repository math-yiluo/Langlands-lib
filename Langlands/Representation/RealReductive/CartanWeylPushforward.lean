import Langlands.Representation.RealReductive.CartanWeylFibres
import Langlands.Representation.RealReductive.WeylIntegrationStatement
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # The Weyl pushforward on the zero group -/

noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
  Set Topology
open scoped ENNReal

set_option autoImplicit false

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

private theorem isMulRightInvariant_of_compatible {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [T2Space Γ] [LocallyCompactSpace Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] {H : Subgroup Γ} [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (μ : Measure Γ) [μ.IsHaarMeasure] (μH : Measure H) [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient H)) (hc : IsCompatible H μ μH ν) : IsMulRightInvariant μ where
  map_mul_right_eq_self g := by
    apply Measure.ext_of_integral_eq_on_compactlySupported
    intro f
    let b : Γ → ℂ := fun x => (f x : ℂ)
    let t : Γ ≃ₜ Γ := Homeomorph.mulRight g
    have hb : Continuous b := Complex.continuous_ofReal.comp f.continuous
    have hbc : HasCompactSupport b :=
      f.hasCompactSupport.comp_left Complex.ofReal_zero
    have hbt : Continuous (b ∘ t) := hb.comp t.continuous
    have hbtc : HasCompactSupport (b ∘ t) := hbc.comp_homeomorph t
    have hq : (∫ x, b (t x) ∂μ) = ∫ x, b x ∂μ := by
      calc
        _ = ∫ q, quotientAverage H μH (b ∘ t) q ∂ν := (hc.integral_formula _ hbt hbtc).symm
        _ = ∫ q, quotientAverage H μH b (rightTranslate H g q) ∂ν :=
          integral_congr_ae (Filter.Eventually.of_forall fun q =>
            (quotientAverage_rightTranslate H μH b g q).symm)
        _ = ∫ q, quotientAverage H μH b q ∂ν :=
          (hc.right_invariant g).integral_comp (rightTranslate H g).toMeasurableEquiv.measurableEmbedding _
        _ = _ := hc.integral_formula b hb hbc
    have he := hq
    simp only [b, integral_complex_ofReal, Complex.ofReal_inj] at he
    exact (integral_map (measurable_mul_const g).aemeasurable
      (f.continuous.aestronglyMeasurable (μ := μ.map (fun x => x * g)))).trans he

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The absolute Weyl discriminant as a measure density on a Cartan subgroup. -/
def cartanWeylDensity (h : LieSubalgebra ℝ R.lieAlgebra) (s : R.cartanSubgroup h) : ℝ≥0∞ :=
  ENNReal.ofReal |R.weylDiscriminant (s : G)|

variable {h : LieSubalgebra ℝ R.lieAlgebra}

/-- The regular conjugates of a Cartan subgroup form a measurable set. -/
theorem measurableSet_cartanRegularConjugates (h : LieSubalgebra ℝ R.lieAlgebra) :
    MeasurableSet (R.cartanRegularConjugates h) := by
  have : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.t2Space
  have : LocallyCompactSpace R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.locallyCompactSpace
  have : SecondCountableTopology R.zeroGroup := by
    have := secondCountableTopology_subgroup R.zeroGroupToUnits.range
    exact R.zeroGroupUnitsEquiv.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace (R.cartanSubgroup h) := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have : SecondCountableTopology (R.cartanSubgroup h) :=
    TopologicalSpace.Subtype.secondCountableTopology (R.cartanSubgroup h : Set R.zeroGroup)
  let S : Set (R.zeroGroup × R.cartanSubgroup h) := {z | R.IsRegular (z.2 : G)}
  have hs : IsOpen S := R.isOpen_regularZeroGroup.preimage (continuous_subtype_val.comp continuous_snd)
  have : LocallyCompactSpace S := hs.locallyCompactSpace
  have : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology S
  let p : S → R.zeroGroup := fun z => z.val.1⁻¹ * (z.val.2 : R.zeroGroup) * z.val.1
  have hp : Continuous p := by
    have h₁ := continuous_fst.comp (continuous_subtype_val (p := (· ∈ S)))
    have h₂ := continuous_subtype_val.comp (continuous_snd.comp
      (continuous_subtype_val (p := (· ∈ S))))
    exact (h₁.inv.mul h₂).mul h₁
  have he : Set.range p = R.cartanRegularConjugates h := by
    ext g
    exact ⟨fun ⟨⟨⟨x, s⟩, hs⟩, hg⟩ => ⟨x, s, hs, hg⟩,
      fun ⟨x, s, hs, hg⟩ => ⟨⟨(x, s), hs⟩, hg⟩⟩
  obtain ⟨C, hC, hEq⟩ := isSigmaCompact_range hp
  rw [← he, ← hEq]
  exact MeasurableSet.iUnion (fun i => (hC i).measurableSet)

set_option maxHeartbeats 1000000 in
/-- The weighted quotient-by-Cartan measure pushes forward to Haar measure on the associated
regular conjugates, multiplied by the number of regular preimages. -/
theorem map_cartanConjOrbit_eq_smul (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan h)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hc : IsCompatible (R.cartanSubgroup h) μ μH ν) :
    (ν.prod (μH.withDensity (R.cartanWeylDensity h))).map
        (R.cartanConjOrbit hR hh.1) =
      (Nat.card (R.cartanWeylGroup h) : ℝ≥0∞) • μ.restrict (R.cartanRegularConjugates h) := by
  let H := R.cartanSubgroup h
  let Z := R.zeroGroupToUnits.range
  let K := R.cartanRangeSubgroup h
  let e := R.zeroGroupUnitsEquiv
  let eH := R.cartanRangeEquiv h
  let eQ := R.cartanQuotientEquiv h
  let eP := eQ.prodCongr eH.toHomeomorph
  have hZc : IsClosed (Z : Set Aˣ) := R.isClosedEmbedding_zeroGroupToUnits.isClosed_range
  have hKc : IsClosed (K : Set Z) :=
    (R.isClosed_cartanUnitsSubgroup h).preimage continuous_subtype_val
  have : SecondCountableTopology Z := secondCountableTopology_subgroup Z
  have : LocallyCompactSpace Z := hZc.locallyCompactSpace
  have : LocallyCompactSpace K := hKc.locallyCompactSpace
  have : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set Z)
  have : SecondCountableTopology (LeftQuotient K) :=
    (leftQuotient_isOpenQuotientMap K).secondCountableTopology
  have : SecondCountableTopology R.zeroGroup := e.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.locallyCompactSpace
  have : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient K) := borel (LeftQuotient K)
  have : BorelSpace (LeftQuotient K) := ⟨rfl⟩
  let k := R.isExpLieAlgebra_zeroGroupUnits
  let W := R.cartanLieSubmoduleInZeroGroup h
  let hA := R.isAbelianLieSubgroup_cartanRange hR hh.1
  let μ' := μ.map e
  let μH' := μH.map eH
  let ν' := ν.map eQ
  have : IsHaarMeasure μ' := e.isHaarMeasure_map μ
  have : IsHaarMeasure μH' := eH.isHaarMeasure_map μH
  have : IsMulRightInvariant μH' := isMulRightInvariant_map eH μH
  have hc' : IsCompatible K μ' μH' ν' :=
    isCompatible_map_equiv e H K eH (fun _ => rfl) eQ (R.cartanQuotientEquiv_mk h) μ μH ν hc
  have : IsMulRightInvariant μ' := isMulRightInvariant_of_compatible μ' μH' ν' hc'
  obtain ⟨V, hV⟩ := W.exists_isCompl
  let p := W.projection V hV
  have hpW : ∀ X, p X ∈ W := Submodule.projection_apply_mem hV
  have hWp : ∀ X ∈ W, p X = X := fun _ hX => Submodule.projection_apply_of_mem_left hV hX
  let m := Nat.card (R.cartanWeylGroup h)
  have : Finite (R.cartanWeylGroup h) := R.finite_cartanWeylGroup_of_thetaStable
    (connectedRealPointsInnerType A G R hR) hh
  have hm : 0 < m := Nat.card_pos
  let Φ := conjOrbitMap K hA.mul_comm
  let ψ := R.cartanConjOrbit hR hh.1
  have hCom (z : LeftQuotient H × H) : e (ψ z) = Φ (eP z) := e.apply_symm_apply _
  have hD (s : H) : k.weylDenominator W (eH s) = R.weylDiscriminant (s : G) :=
    R.weylDenominator_cartanRangeEquiv hR hh.1 s
  have hreg (z : LeftQuotient H × H) :
      R.IsRegular (z.2 : G) ↔ k.weylDenominator W (eP z).2 ≠ 0 := by
    change R.IsRegular (z.2 : G) ↔ k.weylDenominator W (eH z.2) ≠ 0
    rw [hD, IsRegular]
  have hfiber (z' : LeftQuotient K × K) (hz' : k.weylDenominator W z'.2 ≠ 0) :
      Nat.card {w : LeftQuotient K × K // k.weylDenominator W w.2 ≠ 0 ∧ Φ w = Φ z'} = m := by
    obtain ⟨z, rfl⟩ := eP.surjective z'
    have he := eP.toEquiv.subtypeEquiv (p := fun w => R.IsRegular (w.2 : G) ∧ ψ w = ψ z)
      (q := fun w => k.weylDenominator W w.2 ≠ 0 ∧ Φ w = Φ (eP z)) (fun w => by
        change _ ↔ k.weylDenominator W (eP w).2 ≠ 0 ∧ Φ (eP w) = Φ (eP z)
        rw [← hCom, ← hCom, e.injective.eq_iff, hreg])
    rw [← Nat.card_congr he]
    obtain ⟨q, s⟩ := z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change Nat.card {w : LeftQuotient H × H //
      R.IsRegular (w.2 : G) ∧ ψ w = ψ (Quotient.mk _ x, s)} = m
    rw [show ψ (Quotient.mk _ x, s) = _ from R.cartanConjOrbit_mk hR hh.1 x s]
    exact R.natCard_cartanConjOrbit_regular_fibre hR hh.1 x s
      ((hreg (Quotient.mk _ x, s)).mpr hz')
  have hmap := k.map_conjOrbitMap_eq_smul μ' μH' ν' hKc hc'
    (Module.finBasis ℝ R.zeroGroupLieAlgebra) (fun X => hWp _ (hpW X)) hpW hWp hA hm hfiber
  let ρ' : K → ℝ≥0∞ := fun s => ENNReal.ofReal |k.weylDenominator W s|
  let ρ := R.cartanWeylDensity h
  have hρ' : Measurable ρ' := ENNReal.measurable_ofReal.comp (k.continuous_weylDenominator hA).abs.measurable
  have heH : Measurable eH := eH.continuous.measurable
  have hweight : (μH.withDensity ρ).map eH = μH'.withDensity ρ' := by
    ext s hs
    rw [Measure.map_apply heH hs, withDensity_apply _ (heH hs), withDensity_apply _ hs,
      setLIntegral_map hs hρ' heH]
    congr 1
    funext x
    change _ = ENNReal.ofReal |k.weylDenominator W (eH x)|
    rw [hD]
    rfl
  have hprod : (ν.prod (μH.withDensity ρ)).map eP = ν'.prod (μH'.withDensity ρ') := by
    rw [← hweight]
    exact (Measure.map_prod_map ν (μH.withDensity ρ) eQ.continuous.measurable heH).symm
  have himg : Φ '' {w | k.weylDenominator W w.2 ≠ 0} = e '' R.cartanRegularConjugates h := by
    rw [← R.image_cartanConjOrbit_regular hR hh.1]
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨z, rfl⟩ := eP.surjective w
      exact ⟨ψ z, ⟨z, (hreg z).mpr hw, rfl⟩, hCom z⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨eP z, (hreg z).mp hz, (hCom z).symm⟩
  let em := e.toHomeomorph.toMeasurableEquiv
  have hres : μ'.restrict (e '' R.cartanRegularConjugates h) =
      (μ.restrict (R.cartanRegularConjugates h)).map em := by
    have he := em.restrict_map μ (em '' R.cartanRegularConjugates h)
    rw [Set.preimage_image_eq _ em.injective] at he
    exact he
  change Measure.map ψ (ν.prod (μH.withDensity ρ)) = (m : ℝ≥0∞) • μ.restrict _
  apply em.measurableEmbedding.map_injective
  rw [Measure.map_map em.measurable (R.continuous_cartanConjOrbit hR hh.1).measurable,
    show em ∘ ψ = Φ ∘ eP from funext hCom,
    ← Measure.map_map (continuous_conjOrbitMap K hA.mul_comm).measurable eP.continuous.measurable,
    hprod, hmap, himg, Measure.map_smul, hres]
  exact em.measurable.aemeasurable

end Langlands.RealReductive.RealReductiveGroup
