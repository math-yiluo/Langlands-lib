import Langlands.Representation.RealReductive.ConnectedWeylIntegrationStatement
import Langlands.Representation.RealReductive.AbelianCartanWeylIntegration
import Langlands.Representation.RealReductive.InnerTypeRegularHaarProof
import Langlands.Representation.RealReductive.FullSliceRegularCharacter

set_option autoImplicit false
noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory MeasureTheory.Measure
  Set Topology
open scoped ENNReal

namespace Langlands.RealReductive

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

namespace RealReductiveGroup

open private isClosedEmbedding_cartanUnitsHom isExpLieAlgebra_cartanUnits from
  Langlands.Representation.RealReductive.CartanWeylSubgroup
open private adjoint_exp_smul_eq_self_of_mem_cartan from
  Langlands.Representation.RealReductive.CartanRegularCurve
open private abelian_cartanRange denominator_abelian_cartanRange from
  Langlands.Representation.RealReductive.AbelianCartanWeylIntegration

variable {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem regular_in_cartan_component (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h)
    (g : R.cartanSubgroup h) : ∃ y ∈ connectedComponent g, R.IsRegular (y : G) := by
  obtain ⟨X, hX, hX0⟩ := R.exists_cartanRegularElement_mem_lieZeroGroup hI hh
  let c0 (t : ℝ) : R.zeroGroup :=
    (g : R.zeroGroup) * ⟨R.exp (t • X), hX0 t⟩
  have hc0 : Continuous c0 :=
    continuous_const.mul ((R.continuous_exp.comp (continuous_id.smul continuous_const)).subtype_mk _)
  have hmem (t : ℝ) : c0 t ∈ R.cartanSubgroup h :=
    (R.cartanSubgroup h).mul_mem g.property
      (R.mem_cartanSubgroup.mpr fun _ hY => adjoint_exp_smul_eq_self_of_mem_cartan R hh hX.1 hY t)
  let c (t : ℝ) : R.cartanSubgroup h := ⟨c0 t, hmem t⟩
  have hc : Continuous c := hc0.subtype_mk _
  have h0 : c 0 = g := by
    apply Subtype.ext
    apply Subtype.ext
    change ((g : R.zeroGroup) : G) * R.exp ((0 : ℝ) • X) = ((g : R.zeroGroup) : G)
    simp
  obtain ⟨t, ht⟩ := (R.eventually_isRegular_mul_cartanExp hh g.property hX).exists
  exact ⟨c t, h0 ▸ hc.image_connectedComponent_subset 0 ⟨t, by simp, rfl⟩, ht⟩

/-- The singular points in each Cartan subgroup are Haar null in inner type. -/
theorem ae_isRegular_cartanSubgroup_of_innerType (hI : R.IsInnerType) (hh : R.IsCartanSubalgebra h)
    (μ : Measure (R.cartanSubgroup h))
    [IsHaarMeasure μ] : ∀ᵐ γ : R.cartanSubgroup h ∂μ, R.IsRegular (γ : G) := by
  let H := R.cartanUnitsSubgroup h
  let e : R.cartanSubgroup h ≃ₜ* H := rangeHomeomorph (isClosedEmbedding_cartanUnitsHom R h)
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have : IsHaarMeasure (μ.map e) := e.isHaarMeasure_map μ
  let p := R.weylDiscriminantNumerator
  have hp : AnalyticOnNhd ℝ p.val univ :=
    analyticOnNhd_comp_of_mem_polynomialFunctions analyticOnNhd_id p.property
  have hne (z : H) : ∃ x ∈ connectedComponent z, p.val (x : Aˣ) ≠ 0 := by
    obtain ⟨x, hx, hr⟩ := R.regular_in_cartan_component hI hh (e.symm z)
    refine ⟨e x, ?_, (R.isRegular_iff_weylDiscriminantNumerator_ne_zero (x : G)).mp hr⟩
    have hc := e.continuous.image_connectedComponent_subset (e.symm z) (mem_image_of_mem e hx)
    change e x ∈ connectedComponent (e (e.symm z)) at hc
    rwa [e.apply_symm_apply] at hc
  have hae := (isExpLieAlgebra_cartanUnits R hh).ae_ne_zero_of_analytic (μ.map e) hp hne
  have hme : Measurable e := e.continuous.measurable
  filter_upwards [ae_of_ae_map hme.aemeasurable hae] with z hz
  exact (R.isRegular_iff_weylDiscriminantNumerator_ne_zero (z : G)).mpr hz

set_option maxHeartbeats 600000 in
/-- Integrability of the individual Weyl terms in the connected case. -/
theorem integrable_orbit_of_connected [ConnectedSpace G] (hI : R.IsInnerType)
    (hh : R.IsThetaStableCartan h)
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h)))
    (hc : IsCompatible (R.cartanSubgroup h) μ μH ν) (f : R.zeroGroup → ℂ) (hf : Integrable f μ) :
    (∀ᵐ s : R.cartanSubgroup h ∂μH,
        Integrable (centralizingOrbitFunction (R.cartanSubgroup h) (s : R.zeroGroup) f) ν) ∧
      Integrable (fun s : R.cartanSubgroup h =>
        |R.weylDiscriminant (s : G)| *
          ∫ q, ‖centralizingOrbitFunction (R.cartanSubgroup h) (s : R.zeroGroup) f q‖ ∂ν) μH := by
  have hC : ∀ {x y : R.zeroGroup}, x ∈ R.cartanSubgroup h → y ∈ R.cartanSubgroup h → Commute x y :=
    R.commute_of_mem_cartanSubgroup_of_connected hh.1
  let H := R.cartanSubgroup h
  let ψ := R.abelianCartanOrbit hC hh.1
  let orbit (s : H) := centralizingOrbitFunction H (s : R.zeroGroup) f
  let D (s : H) := |R.weylDiscriminant (s : G)|
  let ρ := R.cartanWeylDensity h
  let η := μH.withDensity ρ
  let m := Nat.card (R.cartanWeylGroup h)
  have : LocallyCompactSpace R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.locallyCompactSpace
  have : SecondCountableTopology R.zeroGroup := by
    have := secondCountableTopology_subgroup R.zeroGroupToUnits.range
    exact R.zeroGroupUnitsEquiv.toHomeomorph.secondCountableTopology
  have : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  have : LocallyCompactSpace (LeftQuotient H) := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) :=
    (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  have : ν.Regular := hc.regular
  have : SFinite ν := inferInstance
  have : SFinite η := inferInstanceAs (SFinite (μH.withDensity ρ))
  have hψ : Measurable ψ := (R.continuous_abelianCartanOrbit hC hh.1).measurable
  have hD : Continuous D := by
    have hden := R.isExpLieAlgebra_zeroGroupUnits.continuous_weylDenominator
      (abelian_cartanRange R hC hh.1)
    have hcont := hden.abs.comp (R.cartanRangeEquiv h).continuous
    change Continuous (fun s : H => |R.isExpLieAlgebra_zeroGroupUnits.weylDenominator
      (R.cartanLieSubmoduleInZeroGroup h) (R.cartanRangeEquiv h s)|) at hcont
    simpa only [D, denominator_abelian_cartanRange R hC hI hh.1] using hcont
  have hρ : Measurable ρ := ENNReal.measurable_ofReal.comp hD.measurable
  have hρfin : ∀ᵐ s ∂μH, ρ s < ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hρreal (s : H) : (ρ s).toReal = D s := ENNReal.toReal_ofReal (abs_nonneg _)
  have hmap : (ν.prod η).map ψ = (m : ℝ≥0∞) • μ.restrict (R.cartanRegularConjugates h) :=
    R.map_abelianCartanOrbit_eq_smul hC hI hh μ μH ν hc
  have hmapInt : Integrable f ((ν.prod η).map ψ) := by
    rw [hmap]
    exact hf.integrableOn.smul_measure (by simp)
  have hprod := (integrable_map_measure hmapInt.aestronglyMeasurable hψ.aemeasurable).mp hmapInt
  have horbit (q : LeftQuotient H) (s : H) : orbit s q = (f ∘ ψ) (q, s) := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    have hcentral : H ≤ Subgroup.centralizer {(s : R.zeroGroup)} :=
      fun _ hx => Subgroup.mem_centralizer_singleton_iff.mpr
        (hC hx s.property).eq
    exact (centralizingOrbitFunction_mk hcentral f x).trans
      (congrArg f (R.abelianCartanOrbit_mk hC hh.1 x s)).symm
  obtain ⟨hAe, hNorm⟩ := (integrable_prod_iff' hprod.aestronglyMeasurable).mp hprod
  simp_rw [← horbit] at hAe hNorm
  refine ⟨?_, ?_⟩
  · filter_upwards [(ae_withDensity_iff hρ).mp hAe, R.ae_isRegular_cartanSubgroup_of_innerType hI hh.1 μH]
      with s hs hreg
    exact hs (ne_of_gt (ENNReal.ofReal_pos.mpr (abs_pos.mpr hreg)))
  · simpa only [hρreal, smul_eq_mul] using
      (integrable_withDensity_iff_integrable_smul' hρ hρfin).mp hNorm

end RealReductiveGroup

open private RealReductiveGroup.conj_eq_of_orbit_eq from
  Langlands.Representation.RealReductive.CartanWeylFibres

/-- Weyl integration on a connected full group of inner type. -/
theorem connectedWeylIntegration : ConnectedWeylIntegrationStatement R := by
  intro hI _ h₀ r b hb μ _ μH _ _ ν hc f hf
  have hreg : ∀ᵐ x : R.zeroGroup ∂μ, R.IsRegular (x : G) := by
    borelize G
    let e := R.fullSliceEquiv h₀
    have : IsHaarMeasure (μ.map e) := e.isHaarMeasure_map μ
    exact ae_of_ae_map e.continuous.measurable.aemeasurable (R.ae_isRegular_of_innerType hI (μ.map e))
  refine ⟨fun i => R.integrable_orbit_of_connected hI (hb.1 i) μ (μH i) (ν i) (hc i) f hf, ?_⟩
  have hdis : Pairwise fun i j => Disjoint (R.cartanRegularConjugates (b i))
      (R.cartanRegularConjugates (b j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro g ⟨x, p, hp, hg⟩ ⟨y, q, _, hg'⟩
    exact hij (hb.2.1 i j (y * x⁻¹) (R.map_cartanSubgroup_of_regular_conjugate
      (hb.1 i).1 (hb.1 j).1 hp p.property q.property _
      (RealReductiveGroup.conj_eq_of_orbit_eq (hg.trans hg'.symm))))
  calc
    (∫ x, f x ∂μ) = ∫ x in ⋃ i, R.cartanRegularConjugates (b i), f x ∂μ := by
      rw [hb.2.2]
      exact integral_eq_setIntegral hreg f
    _ = ∑ i : Fin r, ∫ x in R.cartanRegularConjugates (b i), f x ∂μ :=
      integral_iUnion_fintype (fun i => R.measurableSet_cartanRegularConjugates (b i)) hdis
        (fun _ => hf.integrableOn)
    _ = _ := Finset.sum_congr rfl fun i _ => R.setIntegral_of_abelianCartan
      (R.commute_of_mem_cartanSubgroup_of_connected (hb.1 i).1) hI (hb.1 i) μ (μH i) (ν i) (hc i) f hf

end Langlands.RealReductive
