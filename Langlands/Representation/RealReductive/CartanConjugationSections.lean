import Langlands.Geometry.Manifold.LinearLieGroup.SmoothConjugationChart
import Langlands.Representation.RealReductive.CartanWeylPairingLocalization
import Langlands.Topology.FiniteFiberLocalSections

/-! # Local sections and properness of regular Cartan conjugation -/

noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration Set Filter Topology
open scoped Manifold ContDiff

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Regularity of a point in the image of the Cartan conjugation map is equivalent to
regularity of its Cartan coordinate. -/
theorem isRegular_cartanConjOrbit_iff (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (z : LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h) :
    R.IsRegular (R.cartanConjOrbit hR hh z : G) ↔ R.IsRegular (z.2 : G) := by
  obtain ⟨q, s⟩ := z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  rw [R.cartanConjOrbit_mk]
  simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
    R.isRegular_conjugate_iff (x : G)⁻¹ (s : G)

/-- Transport a section of the linear conjugation chart to the original Cartan and its
quotient. The smoothness assertion uses exponential charts on the linear realization. -/
theorem exists_cartanConjOrbit_section (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (z : LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h)
    (hz : R.IsRegular (z.2 : G)) :
    letI := R.isExpLieAlgebra_zeroGroupUnits.chartedSpace
    let g := R.cartanConjOrbit hR hh z
    ∃ s : R.zeroGroup → LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h,
      s g = z ∧ ContinuousAt s g ∧ (∀ᶠ x in 𝓝 g, R.cartanConjOrbit hR hh (s x) = x) ∧
      ContMDiffAt 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, A) ∞
        (fun x => (R.toUnits ((s (R.zeroGroupUnitsEquiv.symm x)).2 : G) : A))
        (R.zeroGroupUnitsEquiv g) := by
  let k := R.isExpLieAlgebra_zeroGroupUnits
  let := k.chartedSpace
  let e := R.zeroGroupUnitsEquiv
  let eH := R.cartanRangeEquiv h
  let eQ := R.cartanQuotientEquiv h
  let eP := eQ.prodCongr eH.toHomeomorph
  let F := R.cartanConjOrbit hR hh
  let K := R.cartanRangeSubgroup h
  let W := R.cartanLieSubmoduleInZeroGroup h
  let hA := R.isAbelianLieSubgroup_cartanRange hR hh
  obtain ⟨V, hV⟩ := W.exists_isCompl
  let p := W.projection V hV
  have hpW : ∀ X, p X ∈ W := Submodule.projection_apply_mem hV
  have hWp : ∀ X ∈ W, p X = X := fun _ hX => Submodule.projection_apply_of_mem_left hV hX
  obtain ⟨q, u⟩ := z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  let z : LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h := (Quotient.mk _ x, u)
  have hD : k.weylDenominator W (eH u) ≠ 0 := by
    exact (R.weylDenominator_cartanRangeEquiv hR hh u).symm ▸ hz
  obtain ⟨s, hs, hsc, hr, hsm⟩ :=
    k.exists_conjOrbitMap_branch (Module.finBasis ℝ R.zeroGroupLieAlgebra) hpW hWp hA (e x) (eH u) hD
  have hbase : e (F z) = (e x)⁻¹ * (eH u : R.zeroGroupToUnits.range) * e x := by
    rw [show F z = _ from R.cartanConjOrbit_mk hR hh x u, map_mul, map_mul, map_inv]
    rfl
  rw [← hbase] at hs hsc hr hsm
  have hsz : s (e (F z)) = eP z := by
    exact hs
  refine ⟨fun g => eP.symm (s (e g)), ?_, ?_, ?_, ?_⟩
  · change eP.symm (s (e (F z))) = z
    rw [hsz, eP.symm_apply_apply]
  · exact eP.symm.continuous.continuousAt.comp (hsc.comp e.continuous.continuousAt)
  · have hnear := e.continuous.continuousAt.tendsto.eventually hr
    filter_upwards [hnear] with g hg
    change conjOrbitMap K hA.mul_comm (s (e g)) = e g at hg
    change e.symm (conjOrbitMap K hA.mul_comm (eP (eP.symm (s (e g))))) = g
    rw [eP.apply_symm_apply, hg, e.symm_apply_apply]
  · have hv (u' : K) :
        (R.toUnits (eH.symm u' : G) : A) = ((u' : R.zeroGroupToUnits.range) : Aˣ).val :=
      congrArg (fun t : K => ((t : R.zeroGroupToUnits.range) : Aˣ).val) (eH.apply_symm_apply u')
    apply hsm.congr_of_eventuallyEq
    exact Eventually.of_forall fun x' => by
      change (R.toUnits (eH.symm (s (e (e.symm x'))).2 : G) : A) = _
      rw [e.apply_symm_apply, hv]

/-- The regular conjugates of a Cartan form an open set. -/
theorem isOpen_cartanRegularConjugates (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h) :
    IsOpen (R.cartanRegularConjugates h) := by
  rw [← R.image_cartanConjOrbit_regular hR hh, isOpen_iff_mem_nhds]
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨s, hsz, hsc, hse, -⟩ := R.exists_cartanConjOrbit_section hR hh z hz
  have hreg : IsOpen {w : LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h |
      R.IsRegular (w.2 : G)} :=
    R.isOpen_regularZeroGroup.preimage (continuous_subtype_val.comp continuous_snd)
  have hsreg : s (R.cartanConjOrbit hR hh z) ∈ {w | R.IsRegular (w.2 : G)} := by
    rw [hsz]
    exact hz
  filter_upwards [hsc.eventually_mem (hreg.mem_nhds hsreg), hse] with g hg he
  exact ⟨s g, hg, he⟩

/-- Over the regular conjugates, the full actual fibre is finite of the Weyl-group cardinality. -/
theorem finite_natCard_cartanConjOrbit_fiber (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) {g : R.zeroGroup} (hg : g ∈ R.cartanRegularConjugates h) :
    Finite (R.cartanConjOrbit hR hh ⁻¹' {g}) ∧
      Nat.card (R.cartanConjOrbit hR hh ⁻¹' {g}) = Nat.card (R.cartanWeylGroup h) := by
  obtain ⟨x, u, hu, rfl⟩ := hg
  have hF := R.natCard_cartanConjOrbit_regular_fibre hR hh x u hu
  have he : (R.cartanConjOrbit hR hh ⁻¹' {x⁻¹ * (u : R.zeroGroup) * x}) ≃
      {w : LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h //
        R.IsRegular (w.2 : G) ∧ R.cartanConjOrbit hR hh w = x⁻¹ * (u : R.zeroGroup) * x} :=
    Equiv.subtypeEquivRight fun w => by
      change R.cartanConjOrbit hR hh w = _ ↔ _
      exact ⟨fun hw => ⟨(R.isRegular_cartanConjOrbit_iff hR hh w).mp (by
        rw [hw, ← R.cartanConjOrbit_mk hR hh x u]
        exact (R.isRegular_cartanConjOrbit_iff hR hh _).mpr hu), hw⟩, And.right⟩
  have hc := (Nat.card_congr he).trans hF
  have := R.finite_cartanWeylGroup_of_innerType (connectedRealPointsInnerType A G R hR) hh
  exact ⟨Nat.finite_of_card_ne_zero (hc.trans_ne (Nat.card_pos.ne')), hc⟩

/-- Cartan conjugation is proper over the regular conjugates of the Cartan. -/
theorem isProperMap_cartanConjOrbit_regular (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) :
    IsProperMap ((R.cartanRegularConjugates h).restrictPreimage (R.cartanConjOrbit hR hh)) := by
  have : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.t2Space
  have : T2Space (LeftQuotient (R.cartanSubgroup h)) :=
    leftQuotient_t2Space _ (R.isClosed_cartanSubgroup h)
  refine isProperMap_restrictPreimage_of_local_sections (R.continuous_cartanConjOrbit hR hh)
    (R.isOpen_cartanRegularConjugates hR hh) (fun _ hg => R.finite_natCard_cartanConjOrbit_fiber hR hh hg) ?_
  intro z hz
  have hreg : R.IsRegular (z.2 : G) := by
    obtain ⟨x, u, hu, hu'⟩ := hz
    apply (R.isRegular_cartanConjOrbit_iff hR hh z).mp
    rw [← hu', ← R.cartanConjOrbit_mk hR hh x u]
    exact (R.isRegular_cartanConjOrbit_iff hR hh _).mpr hu
  obtain ⟨s, hs, hc, he, -⟩ := R.exists_cartanConjOrbit_section hR hh z hreg
  exact ⟨s, hs, hc, he⟩

/-- The Weyl discriminant is continuous because its polynomial numerator and its
nowhere-zero polynomial denominator are continuous. -/
theorem continuous_weylDiscriminant : Continuous R.weylDiscriminant := by
  have hv : Continuous (fun g : G => (R.toUnits g : A)) :=
    Units.continuous_val.comp R.isEmbedding.continuous
  have hn := (continuous_of_mem_polynomialFunctions R.weylDiscriminantNumerator.property).comp hv
  have hd := (continuous_of_mem_polynomialFunctions (leftDeterminantPolynomial (A := A)).property).comp hv
  have hdiv := hn.div (hd.pow (Module.finrank ℝ R.lieAlgebra))
    (fun g => pow_ne_zero _ (leftDeterminantPolynomial_ne_zero (R.toUnits g)))
  convert hdiv using 1
  funext g
  apply (eq_div_iff (pow_ne_zero _ (leftDeterminantPolynomial_ne_zero (R.toUnits g)))).2
  simpa only [Function.comp_apply, mul_comm] using (R.weylDiscriminantNumerator_apply g).symm

/-- Every regular conjugate of a regular Cartan element is regular. -/
theorem cartanRegularConjugates_subset_regular (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) :
    R.cartanRegularConjugates h ⊆ {g : R.zeroGroup | R.IsRegular (g : G)} := by
  rw [← R.image_cartanConjOrbit_regular hR hh]
  rintro _ ⟨z, hz, rfl⟩
  exact (R.isRegular_cartanConjOrbit_iff hR hh z).mpr hz

/-- The regular conjugates of a Cartan are closed within the regular locus. -/
theorem isClosed_cartanRegularConjugates_in_regular (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) :
    IsClosed (Subtype.val ⁻¹' (R.cartanRegularConjugates h) :
      Set {g : R.zeroGroup | R.IsRegular (g : G)}) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro y hy
  let k := R.fixedSubalgebra (y.val : G)
  have hk := R.isCartanSubalgebra_fixedSubalgebra_of_isRegular hR y.property
  have hyk : y.val ∈ R.cartanRegularConjugates k :=
    ⟨1, ⟨y.val, R.mem_cartanSubgroup_fixedSubalgebra y.val⟩, y.property, by simp⟩
  have hd : Disjoint (R.cartanRegularConjugates h) (R.cartanRegularConjugates k) := by
    refine R.disjoint_cartanRegularConjugates hR hh hk fun a ha => ?_
    exact hy ((cartanRegularConjugates_eq_of_map_cartanSubgroup a ha).symm ▸ hyk)
  have hnear : (Subtype.val ⁻¹' (R.cartanRegularConjugates k) :
      Set {g : R.zeroGroup | R.IsRegular (g : G)}) ∈ 𝓝 y :=
    ((R.isOpen_cartanRegularConjugates hR hk).preimage continuous_subtype_val).mem_nhds hyk
  exact mem_of_superset hnear fun _ hz hzh => Set.disjoint_left.mp hd hzh hz

/-- The saturation of a compact set of regular Cartan elements is closed in the ambient
zero group. -/
theorem isClosed_image_cartanConjOrbit_of_compact (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) {C : Set (R.cartanSubgroup h)}
    (hC : IsCompact C) (hreg : ∀ t ∈ C, R.IsRegular (t : G)) :
    IsClosed (R.cartanConjOrbit hR hh '' (Prod.snd ⁻¹' C)) := by
  have : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.t2Space
  let F := R.cartanConjOrbit hR hh
  let U := R.cartanRegularConjugates h
  let S : Set R.zeroGroup := {g | R.IsRegular (g : G)}
  let Z := F '' (Prod.snd ⁻¹' C)
  have hZU : Z ⊆ U := by
    change F '' (Prod.snd ⁻¹' C) ⊆ R.cartanRegularConjugates h
    rw [← R.image_cartanConjOrbit_regular hR hh]
    exact image_mono fun z hz => hreg z.2 hz
  have hZclosed : IsClosed (Subtype.val ⁻¹' Z : Set U) := by
    have he : (Subtype.val ⁻¹' Z : Set U) =
        U.restrictPreimage F '' ((fun z : F ⁻¹' U => z.val.2) ⁻¹' C) := by
      ext y
      exact ⟨fun ⟨z, hz, hzy⟩ =>
        ⟨⟨z, show F z ∈ U from hzy.symm ▸ y.property⟩, hz, Subtype.ext hzy⟩,
        fun ⟨z, hz, hzy⟩ => ⟨z.val, hz, congrArg Subtype.val hzy⟩⟩
    rw [he]
    exact (R.isProperMap_cartanConjOrbit_regular hR hh).isClosedMap _
      (hC.isClosed.preimage (continuous_snd.comp continuous_subtype_val))
  obtain ⟨E, hE, hEq⟩ := isClosed_induced_iff.mp hZclosed
  have hrep : Z = E ∩ U := by
    ext g
    refine ⟨fun hg => ⟨?_, hZU hg⟩, fun ⟨hg, hgu⟩ => ?_⟩
    · have hgu := hZU hg
      have hm : (⟨g, hgu⟩ : U) ∈ Subtype.val ⁻¹' Z := hg
      rw [← hEq] at hm
      exact hm
    · have hm : (⟨g, hgu⟩ : U) ∈ Subtype.val ⁻¹' E := hg
      rw [hEq] at hm
      exact hm
  have hrel : IsClosed (Subtype.val ⁻¹' Z : Set S) := by
    rw [hrep, preimage_inter]
    exact (hE.preimage continuous_subtype_val).inter
      (R.isClosed_cartanRegularConjugates_in_regular hR hh)
  obtain ⟨L, hL, hEqL⟩ := isClosed_induced_iff.mp hrel
  let D : R.zeroGroup → ℝ := fun g => R.weylDiscriminant (g : G)
  have hD : Continuous D := R.continuous_weylDiscriminant.comp continuous_subtype_val
  let B := D ⁻¹' ((fun t : R.cartanSubgroup h => D t) '' C)
  have hB : IsClosed B :=
    (hC.image (hD.comp continuous_subtype_val)).isClosed.preimage hD
  have hBS : B ⊆ S := by
    rintro g ⟨t, ht, htg⟩
    change D g ≠ 0
    rw [← htg]
    exact hreg t ht
  have hZB : Z ⊆ B := by
    rintro _ ⟨⟨q, t⟩, ht, rfl⟩
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    refine ⟨t, ht, ?_⟩
    rw [show F (Quotient.mk _ x, t) = _ from R.cartanConjOrbit_mk hR hh x t]
    simpa only [D, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      (R.weylDiscriminant_conj hR (x : G)⁻¹ (t : G)).symm
  have he : Z = L ∩ B := by
    ext g
    refine ⟨fun hg => ⟨?_, hZB hg⟩, fun ⟨hg, hgb⟩ => ?_⟩
    · have hm : (⟨g, hBS (hZB hg)⟩ : S) ∈ Subtype.val ⁻¹' Z := hg
      rw [← hEqL] at hm
      exact hm
    · have hm : (⟨g, hBS hgb⟩ : S) ∈ Subtype.val ⁻¹' L := hg
      rw [hEqL] at hm
      exact hm
  change IsClosed Z
  rw [he]
  exact hL.inter hB

end Langlands.RealReductive.RealReductiveGroup
