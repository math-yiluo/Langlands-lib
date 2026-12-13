import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Representation.RealReductive.CartanOrbitalIntegration
import Langlands.Representation.RealReductive.CompactCartanDiscriminant
import Langlands.Representation.RealReductive.CompactCartanOrbitalFibres
import Langlands.Representation.RealReductive.Induction

/-! # Integrating Cartan fibre sums on the maximal compact subgroup -/

noncomputable section

open Function Langlands.LinearLieGroup Langlands.QuotientIntegration MeasureTheory
  MeasureTheory.Measure Set Topology
open scoped ENNReal

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}
  [MeasurableSpace (R.cartanSubgroup h)] [BorelSpace (R.cartanSubgroup h)]

/-- For a compact Cartan, the compact integral uses the compact Weyl denominator
and the reciprocal mass of the supplied Cartan Haar measure. -/
theorem integral_maximalCompact_mul_cartanFiberSum
    (hTop : R.zeroGroup = ⊤) (hR : R.IsConnectedRealPoints) (hh : R.IsCompactCartan h)
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    {b : A → ℝ} (hb : Continuous b)
    (hreg : ∀ t : R.cartanSubgroup h, b (R.toUnits (t : G) : A) ≠ 0 → R.IsRegular (t : G))
    {φ : G → ℂ} (hφ : Continuous (fun k : R.maximalCompact => φ k))
    (hφInv : ∀ k x : R.maximalCompact, φ ((k : G) * x * (k : G)⁻¹) = φ x) :
    (∫ k : R.maximalCompact, φ k *
      (R.cartanFiberSum hR hh.1 b ⟨k, R.maximalCompact_le_zeroGroup k.property⟩ : ℂ)
      ∂R.maximalCompactHaar) =
      ((μH univ).toReal : ℂ)⁻¹ * ∫ t : R.cartanSubgroup h,
        ((b (R.toUnits (t : G) : A) * |R.compactCartanDenominator hh t| : ℝ) : ℂ) * φ t ∂μH := by
  let K := R.compactToUnits.range
  let J := R.compactCartanRange hh
  let Q := LeftQuotient J
  let eK := R.compactUnitsEquiv
  let eH := R.compactCartanRangeEquiv hh
  have hK := R.isCompact_compactToUnits_range
  have hJ := R.isClosed_compactCartanRange hh
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : CompactSpace J := isCompact_iff_compactSpace.mp hJ.isCompact
  let qJ := leftQuotient_isOpenQuotientMap J
  let : CompactSpace Q := ⟨by
    rw [← qJ.surjective.range_eq, ← image_univ]
    exact isCompact_univ.image qJ.continuous⟩
  let : SecondCountableTopology K := secondCountableTopology_subgroup K
  let : SecondCountableTopology J := TopologicalSpace.Subtype.secondCountableTopology (J : Set K)
  let : SecondCountableTopology Q := qJ.secondCountableTopology
  let : T2Space Q := leftQuotient_t2Space J hJ
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace J := borel J
  let : BorelSpace J := ⟨rfl⟩
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let μK : Measure K := R.maximalCompactHaar.map eK
  let μJ : Measure J := μH.map eH
  let : IsHaarMeasure μK := eK.isHaarMeasure_map _
  let : IsHaarMeasure μJ := eH.isHaarMeasure_map _
  let : IsMulRightInvariant μK := isMulRightInvariant_map eK _
  let : IsMulRightInvariant μJ := isMulRightInvariant_map eH _
  obtain ⟨ν, hν⟩ := compatibleMeasureExists J hJ μK μJ
  let : ν.Regular := hν.regular
  let p := R.compactCartanConjOrbit hR hh
  let kLie := R.isExpLieAlgebra_compactUnits
  let W := R.cartanLieSubmoduleInCompact h
  let hA := R.isAbelianLieSubgroup_compactCartanRange hR hh
  let D : J → ℝ := fun s => kLie.weylDenominator W (s : K)
  let d : J → ℝ≥0∞ := fun s => ENNReal.ofReal |D s|
  let w : J → ℝ := fun s => b (((s : K) : Aˣ) : A)
  let η := ν.prod (μJ.withDensity d)
  let T : K → ℂ := fun k => φ (eK.symm k)
  let f : Q × J → ℂ := fun z => T (p z) * (w z.2 : ℂ)
  let S : Set (Q × J) := {z | R.IsRegular (eH.symm z.2 : G)}
  have hp : Continuous p := continuous_conjOrbitMap J hA.mul_comm
  have hw : Continuous w := hb.comp (Units.continuous_val.comp
    (continuous_subtype_val.comp continuous_subtype_val))
  have hd : Continuous fun s : J => |D s| := (kLie.continuous_weylDenominator hA).abs
  let : IsLocallyFiniteMeasure (μJ.withDensity d) := IsLocallyFiniteMeasure.withDensity_ofReal hd
  have hf : Continuous f := ((hφ.comp eK.symm.continuous).comp hp).mul
    ((Complex.continuous_ofReal.comp hw).comp continuous_snd)
  have hfI : Integrable f η := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS : MeasurableSet S := (R.isOpen_regularZeroGroup.preimage
    ((continuous_subtype_val.comp eH.symm.continuous).comp continuous_snd)).measurableSet
  have hwH (t : R.cartanSubgroup h) : w (eH t) = b (R.toUnits (t : G) : A) := rfl
  have hD (t : R.cartanSubgroup h) : D (eH t) = R.compactCartanDenominator hh t := rfl
  have hzero (z : Q × J) (hz : z ∉ S) : w z.2 = 0 := by
    by_contra hn
    apply hz
    apply hreg
    rw [← hwH, eH.apply_symm_apply]
    exact hn
  have hfin (y : K) : Finite {z : S // p z = y} := by
    obtain ⟨k, rfl⟩ := eK.surjective y
    rcases isEmpty_or_nonempty {z : S // p z = eK k} with hEmpty | ⟨⟨z⟩⟩
    · infer_instance
    let x : p ⁻¹' {eK k} := ⟨z.val, z.property⟩
    have hk : R.IsRegular (k : G) :=
      (R.isRegular_compactCartanConjOrbit_iff hR hh k x).mpr z.val.property
    have := R.finite_compactCartanConjOrbit_fibre hR hh k hk
    exact Finite.of_injective (fun z : {z : S // p z = eK k} => (⟨z.val, z.property⟩ : p ⁻¹' {eK k}))
      (fun _ _ he => Subtype.ext (Subtype.ext (congrArg (fun x : p ⁻¹' {eK k} => x.val) he)))
  have hbranch (z : Q × J) (hz : z ∈ S) :
      ∃ U, z ∈ U ∧ IsOpen U ∧ MeasurableEmbedding (fun x : U => p x.val) ∧
        (η.restrict U).map p = μK.restrict (p '' U) := by
    obtain ⟨q, s⟩ := z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨t, rfl⟩ := eH.surjective s
    have ht : R.IsRegular (t : G) := by
      change R.IsRegular (eH.symm (eH t) : G) at hz
      rwa [eH.symm_apply_apply] at hz
    have he : D (eH t) ≠ 0 := by
      intro hn
      apply ht
      rw [R.weylDiscriminant_eq_compactCartanDenominator_mul hTop hR hh, ← hD, hn, zero_mul]
    obtain ⟨V, hV⟩ := W.exists_isCompl
    let P := W.projection V hV
    have hPW : ∀ X, P X ∈ W := Submodule.projection_apply_mem hV
    have hWP : ∀ X ∈ W, P X = X := fun _ hX => Submodule.projection_apply_of_mem_left hV hX
    exact kLie.exists_conjOrbitMap_pushforward μK μJ ν hJ hν
      (Module.finBasis ℝ R.compactLieAlgebra) (fun X => hWP _ (hPW X)) hPW hWP hA x (eH t) he
  have hT (q : Q) (s : J) : T (p (q, s)) = T s := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    change φ (eK.symm (x⁻¹ * (s : K) * x)) = φ (eK.symm (s : K))
    rw [map_mul, map_mul, map_inv]
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
      hφInv (eK.symm x)⁻¹ (eK.symm (s : K))
  have hTH (t : R.cartanSubgroup h) : T (eH t : K) = φ t := by
    change φ (eK.symm (eK (R.cartanSubgroupToMaximalCompact hh t))) = _
    rw [eK.symm_apply_apply]
    rfl
  have hMass : ((ν univ).toReal : ℂ) = ((μH univ).toReal : ℂ)⁻¹ := by
    have hJu : μJ univ = μH univ := by
      change (μH.map eH) univ = _
      have he : Measurable (eH : R.cartanSubgroup h → J) := eH.continuous.measurable
      rw [Measure.map_apply he MeasurableSet.univ, preimage_univ]
    have hKu : μK univ = 1 := by
      change (R.maximalCompactHaar.map eK) univ = _
      have he : Measurable (eK : R.maximalCompact → K) := eK.continuous.measurable
      rw [Measure.map_apply he MeasurableSet.univ, preimage_univ, measure_univ]
    have hq (q : Q) : quotientAverage J μJ (fun _ => (1 : ℂ)) q = ((μJ univ).toReal : ℂ) := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rw [quotientAverage_mk, integral_const, measureReal_def, Complex.real_smul, mul_one]
    have hm := hν.integral_formula (fun _ => (1 : ℂ)) continuous_const
      (HasCompactSupport.of_compactSpace _)
    simp only [hq, integral_const, measureReal_def, Complex.real_smul, hJu, hKu, ENNReal.toReal_one,
      Complex.ofReal_one, mul_one] at hm
    exact eq_inv_of_mul_eq_one_left hm
  let B : K → ℂ := fun y => T y * ((∑ᶠ z : (p ⁻¹' {y}), w z.val.2 : ℝ) : ℂ)
  calc
    _ = ∫ k, B (eK k) ∂R.maximalCompactHaar := by
      apply integral_congr_ae (ae_of_all _ fun k => ?_)
      dsimp only [B, T]
      rw [eK.symm_apply_apply, R.cartanFiberSum_eq_compact_finsum hR hh b hreg]
    _ = ∫ y, B y ∂μK := (integral_map_equiv eK.toHomeomorph.toMeasurableEquiv _).symm
    _ = ∫ z, f z ∂η := Langlands.Analysis.integral_mul_finsum_eq_integral_of_locally p hp.measurable
      η μK hS hbranch hfin (w ∘ Prod.snd) hzero T hf.measurable hfI
    _ = ∫ s, (ν univ).toReal • (T s * (w s : ℂ)) ∂μJ.withDensity d := by
      rw [integral_prod_symm f hfI]
      simp only [f, hT, integral_const, measureReal_def]
    _ = ∫ s, ((ν univ).toReal : ℂ) * (((w s * |D s| : ℝ) : ℂ) * T s) ∂μJ := by
      have hdM : Measurable d := ENNReal.measurable_ofReal.comp hd.measurable
      have hdTop : ∀ᵐ s ∂μJ, d s < ∞ :=
        Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
      rw [integral_withDensity_eq_integral_toReal_smul hdM hdTop]
      congr 1
      funext s
      simp only [d, ENNReal.toReal_ofReal (abs_nonneg _), Complex.real_smul, Complex.ofReal_mul]
      ring
    _ = _ := by
      rw [integral_const_mul, hMass]
      congr 1
      calc
        _ = ∫ t : R.cartanSubgroup h, ((w (eH t) * |D (eH t)| : ℝ) : ℂ) * T (eH t) ∂μH :=
          integral_map_equiv eH.toHomeomorph.toMeasurableEquiv _
        _ = _ := by simp only [hwH, hD, hTH]

end Langlands.RealReductive.RealReductiveGroup
