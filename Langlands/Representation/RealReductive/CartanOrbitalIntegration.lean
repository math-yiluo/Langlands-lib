import Langlands.Analysis.WeightedBranchPushforward
import Langlands.Representation.RealReductive.CartanOrbitalBump
import Langlands.Representation.RealReductive.CartanOrbitalContinuity
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Integrating smooth weights over Cartan conjugation fibres -/

noncomputable section

open Function Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory
  MeasureTheory.Measure Set Topology
open scoped BigOperators ENNReal

namespace Langlands.Analysis

/-- Local branch integration for a real weight supported on a set with finite fibres. -/
theorem integral_mul_finsum_eq_integral_of_locally
    {X Y : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [MeasurableSpace Y]
    (p : X → Y) (hp : Measurable p) (η : Measure X) (μ : Measure Y)
    {S : Set X} (hS : MeasurableSet S)
    (hlocal : ∀ x ∈ S, ∃ U : Set X, x ∈ U ∧ IsOpen U ∧
      MeasurableEmbedding (fun z : U => p z) ∧ (η.restrict U).map p = μ.restrict (p '' U))
    (hfin : ∀ y, Finite {x : S // p x = y}) (b : X → ℝ) (hb : ∀ x ∉ S, b x = 0)
    (F : Y → ℂ) (hM : Measurable fun x => F (p x) * (b x : ℂ))
    (hI : Integrable (fun x => F (p x) * (b x : ℂ)) η) :
    (∫ y, F y * ((∑ᶠ x : (p ⁻¹' {y}), b x.val : ℝ) : ℂ) ∂μ) =
      ∫ x, F (p x) * (b x : ℂ) ∂η := by
  classical
  let f : X → ℂ := fun x => F (p x) * (b x : ℂ)
  have hsum (y : Y) : restrictedFiberSum p S f y =
      F y * ((∑ᶠ x : (p ⁻¹' {y}), b x.val : ℝ) : ℂ) := by
    let := hfin y
    let := Fintype.ofFinite {x : S // p x = y}
    let j : {x : S // p x = y} ↪ (p ⁻¹' {y}) :=
      ⟨fun x => ⟨x.val.val, x.property⟩,
        fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun z : p ⁻¹' {y} => z.val) he))⟩
    have hs : support (fun z : p ⁻¹' {y} => b z.val) ⊆ ↑(Finset.univ.map j) := by
      intro z hz
      have hzS : z.val ∈ S := by
        by_contra hn
        exact hz (hb z.val hn)
      exact Finset.mem_map.mpr ⟨⟨⟨z.val, hzS⟩, z.property⟩, Finset.mem_univ _, Subtype.ext rfl⟩
    rw [restrictedFiberSum, tsum_fintype, finsum_eq_sum_of_support_subset _ hs, Finset.sum_map,
      Complex.ofReal_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [f, x.property]
      rfl
  obtain ⟨-, h⟩ := integrable_restrictedFiberSum_of_locally p hp η μ hS hlocal f hM hI.integrableOn
  simp_rw [hsum] at h
  exact h.trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
    simp only [f, hb x hx, Complex.ofReal_zero, mul_zero])

/-- Pull back a locally measure-preserving branch by homeomorphisms of its source and target. -/
theorem branch_preimage_of_homeomorph
    {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    [TopologicalSpace Y] [TopologicalSpace Y']
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace X'] [BorelSpace X']
    [MeasurableSpace Y] [BorelSpace Y] [MeasurableSpace Y'] [BorelSpace Y']
    (eX : X ≃ₜ X') (eY : Y ≃ₜ Y') {p : X → Y} {p' : X' → Y'}
    (hp : Measurable p) (hp' : Measurable p') (hcomm : p' ∘ eX = eY ∘ p)
    (η : Measure X) (μ : Measure Y) {U : Set X'}
    (he : MeasurableEmbedding (fun z : U => p' z.val))
    (hm : ((η.map eX).restrict U).map p' = (μ.map eY).restrict (p' '' U)) :
    MeasurableEmbedding (fun z : eX ⁻¹' U => p z.val) ∧
      (η.restrict (eX ⁻¹' U)).map p = μ.restrict (p '' (eX ⁻¹' U)) := by
  have hInv (y : U) : eX.symm y.val ∈ eX ⁻¹' U := by
    change eX (eX.symm y.val) ∈ U
    rw [eX.apply_symm_apply]
    exact y.property
  let eU : (eX ⁻¹' U : Set X) ≃ᵐ U :=
    { toFun := fun x => ⟨eX x.val, x.property⟩
      invFun := fun y => ⟨eX.symm y.val, hInv y⟩
      left_inv := fun _ => Subtype.ext (eX.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (eX.apply_symm_apply _)
      measurable_toFun := (eX.continuous.measurable.comp measurable_subtype_coe).subtype_mk
      measurable_invFun := (eX.symm.continuous.measurable.comp measurable_subtype_coe).subtype_mk }
  have hf : (fun z : eX ⁻¹' U => p z.val) =
      eY.symm ∘ (fun z : U => p' z.val) ∘ eU := by
    funext z
    change p z.val = eY.symm (p' (eX z.val))
    rw [show p' (eX z.val) = eY (p z.val) from congrFun hcomm _, eY.symm_apply_apply]
  have hEmbed : MeasurableEmbedding (eY.symm : Y' → Y) :=
    eY.symm.toMeasurableEquiv.measurableEmbedding
  refine ⟨?_, ?_⟩
  · rw [hf]
    exact hEmbed.comp (he.comp eU.measurableEmbedding)
  have himg : eY ⁻¹' (p' '' U) = p '' (eX ⁻¹' U) := by
    ext y
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, hxy⟩
      obtain ⟨z, rfl⟩ := eX.surjective x
      exact ⟨z, hx, eY.injective ((congrFun hcomm z).symm.trans hxy)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨eX z, hz, congrFun hcomm z⟩
  have hEmbed' : MeasurableEmbedding (eY : Y → Y') :=
    eY.toMeasurableEquiv.measurableEmbedding
  apply hEmbed'.map_injective
  have hY : (μ.map eY).restrict (p' '' U) = (μ.restrict (eY ⁻¹' (p' '' U))).map eY :=
    eY.toMeasurableEquiv.restrict_map μ (p' '' U)
  have hX : (η.map eX).restrict U = (η.restrict (eX ⁻¹' U)).map eX :=
    eX.toMeasurableEquiv.restrict_map η U
  rw [← himg, ← hY, Measure.map_map eY.continuous.measurable hp,
    ← hcomm, ← Measure.map_map hp' eX.continuous.measurable, ← hX]
  exact hm

end Langlands.Analysis

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  [MeasurableSpace (R.cartanSubgroup h)] [BorelSpace (R.cartanSubgroup h)]
  [MeasurableSpace (LeftQuotient (R.cartanSubgroup h))] [BorelSpace (LeftQuotient (R.cartanSubgroup h))]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
  (ν : Measure (LeftQuotient (R.cartanSubgroup h)))

/-- The local Weyl pushforward in the original group and Cartan coordinates. -/
theorem exists_cartanConjOrbit_pushforward (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)
    (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (z : LeftQuotient (R.cartanSubgroup h) × R.cartanSubgroup h) (hz : R.IsRegular (z.2 : G)) :
    let p := R.cartanConjOrbit hR hh
    ∃ U, z ∈ U ∧ IsOpen U ∧ MeasurableEmbedding (fun x : U => p x.val) ∧
      ((ν.prod (μH.withDensity (R.cartanWeylDensity h))).restrict U).map p = μ.restrict (p '' U) := by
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
  let : SecondCountableTopology Z := secondCountableTopology_subgroup Z
  let : LocallyCompactSpace Z := hZc.locallyCompactSpace
  let : LocallyCompactSpace K := hKc.locallyCompactSpace
  let : SecondCountableTopology K := TopologicalSpace.Subtype.secondCountableTopology (K : Set Z)
  let : SecondCountableTopology (LeftQuotient K) := (leftQuotient_isOpenQuotientMap K).secondCountableTopology
  let := R.secondCountableTopology_zeroGroup
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let : SecondCountableTopology (LeftQuotient H) := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let : MeasurableSpace Z := borel Z
  have : BorelSpace Z := ⟨rfl⟩
  let : MeasurableSpace K := borel K
  have : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient K) := borel (LeftQuotient K)
  have : BorelSpace (LeftQuotient K) := ⟨rfl⟩
  let k := R.isExpLieAlgebra_zeroGroupUnits
  let W := R.cartanLieSubmoduleInZeroGroup h
  let hA := R.isAbelianLieSubgroup_cartanRange hR hh
  let μ' := μ.map e
  let μH' := μH.map eH
  let ν' := ν.map eQ
  have : IsHaarMeasure μ' := e.isHaarMeasure_map μ
  have : IsHaarMeasure μH' := eH.isHaarMeasure_map μH
  have : IsMulRightInvariant μH' := isMulRightInvariant_map eH μH
  have hν' : IsCompatible K μ' μH' ν' :=
    isCompatible_map_equiv e H K eH (fun _ => rfl) eQ (R.cartanQuotientEquiv_mk h) μ μH ν hν
  have : IsMulRightInvariant μ := R.isMulRightInvariant_zeroGroup_haar
    (connectedRealPointsInnerType A G R hR) μ
  have : IsMulRightInvariant μ' := isMulRightInvariant_map e μ
  obtain ⟨V, hV⟩ := W.exists_isCompl
  let p := W.projection V hV
  have hpW : ∀ X, p X ∈ W := Submodule.projection_apply_mem hV
  have hWp : ∀ X ∈ W, p X = X := fun _ hX => Submodule.projection_apply_of_mem_left hV hX
  let Φ := conjOrbitMap K hA.mul_comm
  let ψ := R.cartanConjOrbit hR hh
  have hCom : Φ ∘ eP = e ∘ ψ := funext fun _ => (e.apply_symm_apply _).symm
  have hD (s : H) : k.weylDenominator W (eH s) = R.weylDiscriminant (s : G) :=
    R.weylDenominator_cartanRangeEquiv hR hh s
  let ρ' : K → ℝ≥0∞ := fun s => ENNReal.ofReal |k.weylDenominator W s|
  let ρ := R.cartanWeylDensity h
  have hρ' : Measurable ρ' := ENNReal.measurable_ofReal.comp (k.continuous_weylDenominator hA).abs.measurable
  have heH : Measurable eH := eH.continuous.measurable
  have hweight : (μH.withDensity ρ).map eH = μH'.withDensity ρ' := by
    ext s hs
    rw [Measure.map_apply heH hs, withDensity_apply _ (heH hs), withDensity_apply _ hs,
      setLIntegral_map hs hρ' heH]
    exact lintegral_congr fun t => by
      change ENNReal.ofReal |R.weylDiscriminant (t : G)| =
        ENNReal.ofReal |k.weylDenominator W (eH t)|
      rw [hD]
  have : IsLocallyFiniteMeasure (μH.withDensity ρ) :=
    IsLocallyFiniteMeasure.withDensity_ofReal (R.continuous_weylDiscriminant.abs.comp
      (continuous_subtype_val.comp continuous_subtype_val))
  have hprod : (ν.prod (μH.withDensity ρ)).map eP = ν'.prod (μH'.withDensity ρ') := by
    rw [← hweight]
    exact (Measure.map_prod_map ν (μH.withDensity ρ) eQ.continuous.measurable heH).symm
  obtain ⟨x, hx⟩ := (leftQuotient_isOpenQuotientMap K).surjective (eP z).1
  have hd : k.weylDenominator W (eH z.2) ≠ 0 := (hD z.2).symm ▸ hz
  obtain ⟨U, hU, hUo, hUe, hUm⟩ := k.exists_conjOrbitMap_pushforward μ' μH' ν' hKc hν'
    (Module.finBasis ℝ R.zeroGroupLieAlgebra) (fun X => hWp _ (hpW X)) hpW hWp hA x (eH z.2) hd
  have hUz : eP z ∈ U := by
    have heq : eP z = (leftQuotientMap K x, eH z.2) := Prod.ext hx.symm rfl
    exact heq.symm ▸ hU
  rw [← hprod] at hUm
  have h := Langlands.Analysis.branch_preimage_of_homeomorph eP e.toHomeomorph
    (R.continuous_cartanConjOrbit hR hh).measurable (continuous_conjOrbitMap K hA.mul_comm).measurable
    hCom _ _ hUe hUm
  exact ⟨eP ⁻¹' U, hUz, hUo.preimage eP.continuous, h.1, h.2⟩

/-- Pairing a Cartan fibre sum with a continuous compactly supported test integrates the
orbital integrals of the test against the discriminant-weighted Cartan trace. -/
theorem integral_mul_cartanFiberSum [SFinite ν] [IsFiniteMeasureOnCompacts ν]
    (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)
    (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    {b : A → ℝ} (hb : Continuous b)
    (hc : HasCompactSupport (fun t : R.cartanSubgroup h => b (R.toUnits (t : G) : A)))
    (hreg : ∀ t ∈ tsupport (fun t : R.cartanSubgroup h => b (R.toUnits (t : G) : A)),
      R.IsRegular (t : G)) {F : R.zeroGroup → ℂ} (hF : Continuous F) (hFc : HasCompactSupport F) :
    (∫ g, F g * (R.cartanFiberSum hR hh b g : ℂ) ∂μ) =
      ∫ t : R.cartanSubgroup h, ((b (R.toUnits (t : G) : A) * |R.weylDiscriminant (t : G)| : ℝ) : ℂ) *
        (∫ q, F (R.cartanConjOrbit hR hh (q, t)) ∂ν) ∂μH := by
  let H := R.cartanSubgroup h
  let Q := LeftQuotient H
  let := R.secondCountableTopology_zeroGroup
  let : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.t2Space
  let : T2Space Q := leftQuotient_t2Space _ (R.isClosed_cartanSubgroup h)
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let : SecondCountableTopology Q := (leftQuotient_isOpenQuotientMap H).secondCountableTopology
  let p := R.cartanConjOrbit hR hh
  let c : H → ℝ := fun t => b (R.toUnits (t : G) : A)
  let d : H → ℝ := fun t => |R.weylDiscriminant (t : G)|
  let η := ν.prod (μH.withDensity (R.cartanWeylDensity h))
  let S : Set (Q × H) := {z | R.IsRegular (z.2 : G)}
  let f := fun z : Q × H => F (p z) * (c z.2 : ℂ)
  have hd : Continuous d := R.continuous_weylDiscriminant.abs.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  let : LocallyCompactSpace R.zeroGroup := R.locallyCompactSpace_zeroGroup
  let : LocallyCompactSpace H := (R.isClosed_cartanSubgroup h).locallyCompactSpace
  have : IsLocallyFiniteMeasure (μH.withDensity (R.cartanWeylDensity h)) :=
    IsLocallyFiniteMeasure.withDensity_ofReal hd
  have hcc : Continuous c := hb.comp
    (Units.continuous_val.comp (R.isEmbedding.continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)))
  have hp := R.continuous_cartanConjOrbit hR hh
  have hf : Continuous f := (hF.comp hp).mul ((Complex.continuous_ofReal.comp hcc).comp continuous_snd)
  obtain ⟨B, hB, hBC⟩ := R.exists_isCompact_cartanConjOrbit_support hR hh hc hreg hFc
  have hfc : HasCompactSupport f := (hB.prod hc).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun z hz => by
      have hFz : p z ∈ tsupport F := subset_tsupport _ (fun he => hz (by simp [f, he]))
      have hcz : z.2 ∈ tsupport c := subset_tsupport _ (fun he => hz (by simp [f, he]))
      exact ⟨hBC z.2 hcz z.1 hFz, hcz⟩) (hB.prod hc).isClosed)
  have hfI : Integrable f η := hf.integrable_of_hasCompactSupport hfc
  have hS : MeasurableSet S :=
    (R.isOpen_regularZeroGroup.preimage (continuous_subtype_val.comp continuous_snd)).measurableSet
  have hfin (g : R.zeroGroup) : Finite {z : S // p z = g} := by
    rcases isEmpty_or_nonempty {z : S // p z = g} with h | ⟨⟨z⟩⟩
    · let : Fintype {z : S // p z = g} := Fintype.ofIsEmpty
      infer_instance
    have hg : g ∈ R.cartanRegularConjugates h := by
      rw [← R.image_cartanConjOrbit_regular hR hh]
      exact ⟨z.val.val, z.val.property, z.property⟩
    have := (R.finite_natCard_cartanConjOrbit_fiber hR hh hg).1
    exact Finite.of_injective (fun z : {z : S // p z = g} => (⟨z.val.val, z.property⟩ : p ⁻¹' {g}))
      (fun _ _ heq => Subtype.ext (Subtype.ext (congrArg (fun z : p ⁻¹' {g} => z.val) heq)))
  have hzero (z : Q × H) (hz : z ∉ S) : c z.2 = 0 := by
    by_contra hn
    exact hz (hreg z.2 (subset_tsupport _ hn))
  have hbranch (z : Q × H) (hz : z ∈ S) :=
    R.exists_cartanConjOrbit_pushforward μ μH ν hν hR hh z hz
  calc
    _ = ∫ z, f z ∂η := Langlands.Analysis.integral_mul_finsum_eq_integral_of_locally p hp.measurable
      η μ hS hbranch hfin (c ∘ Prod.snd) hzero F hf.measurable hfI
    _ = ∫ t, (∫ q, F (p (q, t)) ∂ν) * (c t : ℂ) ∂μH.withDensity (R.cartanWeylDensity h) := by
      rw [integral_prod_symm f hfI]
      simp only [f, integral_mul_const]
      rfl
    _ = _ := by
      have hdM : Measurable (R.cartanWeylDensity h) := ENNReal.measurable_ofReal.comp hd.measurable
      have hdTop : ∀ᵐ t ∂μH, R.cartanWeylDensity h t < ∞ :=
        Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul hdM hdTop]
      congr 1
      funext t
      rw [Complex.real_smul, cartanWeylDensity, ENNReal.toReal_ofReal (abs_nonneg _), Complex.ofReal_mul]
      change (d t : ℂ) * ((∫ q, F (p (q, t)) ∂ν) * (c t : ℂ)) = _
      ring

end Langlands.RealReductive.RealReductiveGroup
