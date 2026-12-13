import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Representation.RealReductive.CartanOrbitalIntegration
import Langlands.Representation.RealReductive.EllipticCompactFibres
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

set_option maxHeartbeats 900000 in
/-- The full discriminant gives a bounded multiple of compact Haar measure
when testing against nonnegative continuous class functions. -/
theorem exists_elliptic_integral_le (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant] :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ φ : R.maximalCompact → ℝ, Continuous φ → (∀ k, 0 ≤ φ k) →
      (∀ k x, φ (k⁻¹ * x * k) = φ x) →
      (∫ t : R.cartanSubgroup h, |R.weylDiscriminant (t : G)| * φ (R.ellipticToK hR hh t) ∂μH) ≤
        B * ∫ k, φ k ∂R.maximalCompactHaar := by
  classical
  let K := R.compactToUnits.range
  let J := R.ellipticRange hR hh
  let Q := LeftQuotient J
  let eK := R.compactUnitsEquiv
  let eH := R.ellipticRangeEquiv hR hh
  have hK := R.isCompact_compactToUnits_range
  have hJ := R.isClosed_ellipticRange hR hh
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
  let p := R.ellipticConjOrbit hR hh
  let kLie := R.isExpLieAlgebra_compactUnits
  let W := R.cartanLieSubmoduleInCompact h
  let hA := R.isAbelianLieSubgroup_ellipticRange hR hh
  let D : J → ℝ := fun s => kLie.weylDenominator W (s : K)
  let d : J → ℝ≥0∞ := fun s => ENNReal.ofReal |D s|
  let w : J → ℝ := fun s => |R.zeroPolarDet (R.ellipticToK hR hh (eH.symm s))⁻¹|
  have hw : Continuous w := (R.continuous_zeroPolarDet.comp
    ((R.continuous_ellipticToK hR hh).comp eH.symm.continuous).inv).abs
  obtain ⟨C,hC⟩ := (isCompact_range hw).bddAbove
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (Set.mem_range_self (1 : J)))
  let n := Nat.card (R.cartanWeylGroup h)
  have hm : 0 < (ν univ).toReal := by
    have hq := hν.integral_formula (fun _ => (1 : ℂ)) continuous_const
      (HasCompactSupport.of_compactSpace _)
    have hKu : μK univ = 1 := by
      change (R.maximalCompactHaar.map eK) univ = _
      exact (Measure.map_apply eK.continuous.measurable MeasurableSet.univ).trans
        (by rw [preimage_univ, measure_univ])
    have hq' (q : Q) : quotientAverage J μJ (fun _ => (1 : ℂ)) q = ((μJ univ).toReal : ℂ) := by
      obtain ⟨x, rfl⟩ := Quotient.exists_rep q
      rw [quotientAverage_mk, integral_const, measureReal_def, Complex.real_smul, mul_one]
    simp only [hq', integral_const, measureReal_def, Complex.real_smul, hKu, ENNReal.toReal_one,
      Complex.ofReal_one, mul_one] at hq
    refine lt_of_le_of_ne ENNReal.toReal_nonneg fun he => ?_
    simp [← he] at hq
  refine ⟨((ν univ).toReal)⁻¹ * (n * C), by positivity, fun φ hφ hφ0 hφInv => ?_⟩
  let η := ν.prod (μJ.withDensity d)
  let T : K → ℝ := fun k => φ (eK.symm k)
  let f : Q × J → ℝ := fun z => w z.2 * T (p z)
  let S : Set (Q × J) := {z | R.IsRegular (eH.symm z.2 : G)}
  have hp : Continuous p := continuous_conjOrbitMap J hA.mul_comm
  have hd : Continuous fun s : J => |D s| := (kLie.continuous_weylDenominator hA).abs
  let : IsLocallyFiniteMeasure (μJ.withDensity d) := IsLocallyFiniteMeasure.withDensity_ofReal hd
  have hf : Continuous f := (hw.comp continuous_snd).mul ((hφ.comp eK.symm.continuous).comp hp)
  have hfI : Integrable f η := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hS : MeasurableSet S := (R.isOpen_regularZeroGroup.preimage
    ((continuous_subtype_val.comp eH.symm.continuous).comp continuous_snd)).measurableSet
  have hD (t : R.cartanSubgroup h) : D (eH t) = R.ellipticCompactDenominator hR hh t := rfl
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
      rw [R.weylDiscriminant_eq_ellipticCompactDenominator_mul hR hh, ← hD, hn, zero_mul]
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
    exact hφInv _ _
  have hTH (t : R.cartanSubgroup h) : T (eH t : K) = φ (R.ellipticToK hR hh t) := by
    change φ (eK.symm (eK (R.ellipticToK hR hh t))) = _
    rw [eK.symm_apply_apply]
  obtain ⟨hI, heq⟩ := Langlands.Analysis.integrable_restrictedFiberSum_of_locally p hp.measurable
    η μK hS hbranch f hf.measurable hfI.integrableOn
  have hle : (∫ z in S, f z ∂η) ≤ (n * C) * ∫ k, φ k ∂R.maximalCompactHaar := by
    have hTK : (∫ k, φ k ∂R.maximalCompactHaar) = ∫ y, T y ∂μK := by
      rw [show (∫ y, T y ∂μK) = ∫ k, T (eK k) ∂R.maximalCompactHaar from
        integral_map_equiv eK.toHomeomorph.toMeasurableEquiv _]
      simp only [T, eK.symm_apply_apply]
    rw [← heq, hTK, ← integral_const_mul]
    have hTI : Integrable T μK := (hφ.comp eK.symm.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    refine integral_mono hI (hTI.const_mul _) fun y => ?_
    let F := {z : S // p z = y}
    obtain ⟨hfinite,hn⟩ := R.ellipticFibre_bound hR hh y
    let : Finite F := hfinite
    let : Fintype F := Fintype.ofFinite F
    change (∑' z : F, f z.val) ≤ n * C * T y
    rw [tsum_fintype]
    have hn' : (Fintype.card F : ℝ) ≤ n := by
      exact_mod_cast (Nat.card_eq_fintype_card (α := F) ▸ (show Nat.card F ≤ n from hn) : Fintype.card F ≤ n)
    calc
      _ ≤ ∑ _z : F, C * T y := Finset.sum_le_sum fun z _ => by
        change w z.val.val.2 * T (p z.val.val) ≤ C * T y
        rw [z.property]
        exact mul_le_mul_of_nonneg_right (hC (mem_range_self _)) (hφ0 _)
      _ = Fintype.card F * C * T y := by simp [mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn' hC0) (hφ0 _)
  have hprod : (∫ z in S, f z ∂η) = (ν univ).toReal *
      (∫ t : R.cartanSubgroup h, |R.weylDiscriminant (t : G)| * φ (R.ellipticToK hR hh t) ∂μH) := by
    rw [← integral_indicator hS, integral_prod_symm _ (hfI.indicator hS)]
    have hdM : Measurable d := ENNReal.measurable_ofReal.comp hd.measurable
    have hdTop : ∀ᵐ s ∂μJ, d s < ∞ := Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
    rw [integral_withDensity_eq_integral_toReal_smul hdM hdTop, ← integral_const_mul]
    refine (integral_map_equiv eH.toHomeomorph.toMeasurableEquiv _).trans ?_
    apply integral_congr_ae (ae_of_all _ fun t => ?_)
    rw [show eH.toHomeomorph.toMeasurableEquiv t = eH t from rfl]
    have hiff (q : Q) : (q,eH t) ∈ S ↔ R.IsRegular (t : G) := by
      change R.IsRegular (eH.symm (eH t) : G) ↔ _
      rw [eH.symm_apply_apply]
    by_cases ht : R.IsRegular (t : G)
    · simp only [indicator, hiff, ht, ite_true, f, hT, hTH, integral_const, measureReal_def,
        d, ENNReal.toReal_ofReal (abs_nonneg _), hD, smul_eq_mul, w, eH.symm_apply_apply,
        R.weylDiscriminant_eq_ellipticCompactDenominator_mul hR hh, abs_mul]
      ring
    · have hzero : R.weylDiscriminant (t : G) = 0 := not_ne_iff.mp ht
      simp only [indicator, hiff, ht, ite_false, integral_zero, smul_zero, hzero, abs_zero, zero_mul, mul_zero]
  rw [hprod] at hle
  rw [mul_assoc, le_inv_mul_iff₀ hm]
  exact hle

end Langlands.RealReductive.RealReductiveGroup
