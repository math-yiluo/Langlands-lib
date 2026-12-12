import Langlands.Representation.RealReductive.CartanOrbitalWeightMajorants
import Langlands.Representation.RealReductive.CartanRootMultiplicity
import Langlands.Representation.RealReductive.CartanWeylIntegral
import Langlands.Representation.RealReductive.CompactCartanInvariantIntegralStatement
import Langlands.Representation.RealReductive.RhoCoverExponentialDerivatives
import Langlands.Representation.RealReductive.RhoCoverHaar
import Langlands.Representation.RealReductive.SchwartzWeightMajorants

/-! # Absolute convergence on the regular compact Cartan from the constant estimate -/

set_option autoImplicit false

noncomputable section

open private cartanIntegral from Langlands.Representation.RealReductive.CartanWeylIntegral
open private norm_realRootSign from Langlands.Representation.RealReductive.CartanOrbitalWeightMajorants
open private norm_sphericalXiWeight from Langlands.Representation.RealReductive.CartanCharacterWeightIntegrability

namespace Langlands.RealReductive

open Filter Set MeasureTheory MeasureTheory.Measure
  Langlands.LinearLieGroup Langlands.QuotientIntegration RealReductiveGroup
open scoped ContDiff ENNReal Manifold NNReal _root_.Topology

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (h →ₗ[ℝ] ℂ)}

private theorem centralizingOrbitFunction_eq_comp_cartanConjOrbit (hR : R.IsConnectedRealPoints)
    (hh : R.IsCartanSubalgebra h) (s : R.cartanSubgroup h) (f : R.zeroGroup → ℂ) :
    centralizingOrbitFunction (R.cartanSubgroup h) (s : R.zeroGroup) f =
      fun q => f (R.cartanConjOrbit hR hh (q, s)) := by
  have hc : R.cartanSubgroup h ≤ Subgroup.centralizer {(s : R.zeroGroup)} :=
    fun _ hz => Subgroup.mem_centralizer_singleton_iff.mpr
      (R.commute_of_mem_cartanSubgroup hR hh hz s.2).eq
  funext q
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  rw [centralizingOrbitFunction_mk hc, R.cartanConjOrbit_mk]

private theorem continuous_weylDenominator_cover :
    Continuous (R.weylDenominator h P) := by
  unfold weylDenominator
  apply (Units.continuous_val.comp (continuous_snd.comp continuous_subtype_val)).mul
  refine continuous_finsetProd _ fun α _ => continuous_const.sub ?_
  exact Units.continuous_val.comp ((R.continuous_cartanRootCharacter h α).comp
    (continuous_rhoCoverProjection P)).inv

/-- The order-zero estimate for the constant invariant integral controls the
absolute orbital integral of the spherical weight on the regular compact
Cartan. -/
theorem exists_integrable_sphericalXiWeight_compactCartan
    (hconstant : CompactCartanInvariantIntegralStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h))) (hν : IsCompatible (R.cartanSubgroup h) μ μH ν) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ x : R.rhoCover h P, x ∈ R.rhoCoverRegularSet h P →
      Integrable (centralizingOrbitFunction (R.cartanSubgroup h) (x.val.1 : R.zeroGroup)
        (R.sphericalXiWeight d r)) ν := by
  let H := R.cartanSubgroup h
  let Q := LeftQuotient H
  let π := R.rhoCoverProjection h P
  let S := R.rhoCoverRegularSet h P
  let D (x : R.rhoCover h P) := ‖R.weylDenominator h P x‖
  let ψ := R.cartanConjOrbit hR hh.1.1
  have hcψ : Continuous ψ := R.continuous_cartanConjOrbit hR hh.1.1
  have hD : Continuous D := continuous_weylDenominator_cover.norm
  have hreg (x : R.rhoCover h P) (hx : x ∈ S) : R.IsRegular (x.val.1 : G) :=
    R.isRegular_of_mem_rhoCoverRegularSet hR hh.1 hP
      (fun _ hα => R.finrank_cartanRootSpace_eq_one hh.1 hα) hx
  have hpositive (x : R.rhoCover h P) (hx : x ∈ S) : 0 < D x :=
    norm_pos_iff.mpr (R.weylDenominator_ne_zero_of_isRegular hR hh.1 hP x (hreg x hx))
  obtain ⟨hsmooth, hbound, _⟩ := hconstant A G R hR h hh P hP d μ μH ν hν
  obtain ⟨C, n, left, right, s, hC⟩ := hbound [] 0 le_rfl
  obtain ⟨r, f, B, hr, hmono, hf₀, hdom, hf, hB⟩ := R.exists_sphericalXiWeight_majorants
    (connectedRealPointsInnerType A G R hR) d μ left right s
  let b : ℝ≥0 := C * ∑ i, B i
  let W := R.sphericalXiWeight d r
  let O (s : H) (q : Q) := ‖W (ψ (q, s))‖ₑ
  let O' (j : ℕ) (s : H) (q : Q) := (f j (ψ (q, s)) : ℂ)
  let Good := {s : H | ∀ j, Integrable (O' j s) ν}
  have hGoodAe : ∀ᵐ s ∂μH, s ∈ Good := by
    apply ae_all_iff.mpr
    intro j
    have hfi : Integrable (fun g => (f j g : ℂ)) μ :=
      (Complex.continuous_ofReal.comp (hf j).1).integrable_of_hasCompactSupport
        ((hf j).2.1.comp_left Complex.ofReal_zero)
    have hae := (cartanIntegral R hR hh.1 μ μH ν hν _ hfi).1.1
    simpa only [O', ψ, centralizingOrbitFunction_eq_comp_cartanConjOrbit hR hh.1.1] using hae
  have hDense : Dense (π ⁻¹' Good) :=
    (μH.dense_of_ae hGoodAe).preimage (isOpenMap_rhoCoverProjection P)
  have hDomOrbit (s : H) (q : Q) : O s q ≤ ⨆ j, ENNReal.ofReal ‖O' j s q‖ := by
    simpa only [O, O', Complex.norm_real, Real.norm_of_nonneg (hf₀ _ _)] using hdom (ψ (q, s))
  have hMonoOrbit (s : H) (q : Q) :
      Monotone (fun j => ENNReal.ofReal ‖O' j s q‖) := by
    intro i j hij
    simp only [O', Complex.norm_real, Real.norm_of_nonneg (hf₀ _ _)]
    exact ENNReal.ofReal_le_ofReal (hmono hij (ψ (q, s)))
  have hGoodBound (x : R.rhoCover h P) (hx : x ∈ S) (hxG : π x ∈ Good) :
      ENNReal.ofReal (D x) * (∫⁻ q, O (π x) q ∂ν) ≤ (b : ℝ≥0∞) := by
    have hFi (j : ℕ) : Integrable (O' j (π x)) ν := hxG j
    have hbound' (j : ℕ) :
        ENNReal.ofReal (D x * ∫ q, ‖O' j (π x) q‖ ∂ν) ≤ (b : ℝ≥0∞) := by
      obtain ⟨E, hE, hEx⟩ := hsmooth _ (hf j).2.2
      have hEq : ‖E x‖ = D x * ∫ q, ‖O' j (π x) q‖ ∂ν := by
        rw [hEx x hx, invariantIntegral, norm_mul, norm_mul,
          norm_realRootSign (Φ := P) hR hh.1 x.val.1 (hreg x hx), one_mul]
        change D x * ‖∫ q, centralizingOrbitFunction H (x.val.1 : R.zeroGroup)
          (fun g => (f j g : ℂ)) q ∂ν‖ = _
        rw [centralizingOrbitFunction_eq_comp_cartanConjOrbit hR hh.1.1]
        change D x * ‖∫ q, O' j (π x) q ∂ν‖ = _
        have hcast : (∫ q, O' j (π x) q ∂ν) = ((∫ q, ‖O' j (π x) q‖ ∂ν : ℝ) : ℂ) := by
          rw [← integral_complex_ofReal]
          exact integral_congr_ae (ae_of_all _ fun q => by
            simp only [O', Complex.norm_real, Real.norm_of_nonneg (hf₀ _ _)])
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      rw [← hEq]
      have hPoint : ENNReal.ofReal ‖E x‖ ≤ R.rhoCoverSchwartzSeminorm h P S [] 0 E := by
        unfold rhoCoverSchwartzSeminorm
        refine le_iSup_of_le x (le_iSup_of_le hx ?_)
        simp [rhoCoverIteratedDerivative]
      refine hPoint.trans ((hC _ (hf j).2.2 E hE hEx).trans ?_)
      dsimp only [b]
      push_cast
      gcongr with i
      exact hB j i
    calc
      _ ≤ ENNReal.ofReal (D x) * ∫⁻ q, ⨆ j, ENNReal.ofReal ‖O' j (π x) q‖ ∂ν :=
        mul_le_mul_of_nonneg_left (lintegral_mono (hDomOrbit _)) bot_le
      _ = ⨆ j, ENNReal.ofReal (D x * ∫ q, ‖O' j (π x) q‖ ∂ν) := by
        rw [lintegral_iSup' (fun j => (hFi j).norm.aemeasurable.ennreal_ofReal)
          (ae_of_all _ (hMonoOrbit (π x))), ENNReal.mul_iSup]
        congr 1
        funext j
        rw [ENNReal.ofReal_mul (norm_nonneg _), ofReal_integral_eq_lintegral_ofReal (hFi j).norm]
        exact ae_of_all _ fun _ => norm_nonneg _
      _ ≤ _ := iSup_le hbound'
  refine ⟨r, hr, fun x hx => ?_⟩
  let : SecondCountableTopology R.zeroGroup := by
    have := secondCountableTopology_subgroup R.zeroGroupToUnits.range
    exact R.zeroGroupUnitsEquiv.toHomeomorph.secondCountableTopology
  let : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set R.zeroGroup)
  let : SecondCountableTopology ℂˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology (R.rhoCover h P) :=
    TopologicalSpace.Subtype.secondCountableTopology (R.rhoCover h P : Set (H × ℂˣ))
  have hxcl : x ∈ closure (π ⁻¹' Good ∩ S) := by
    refine mem_closure_iff.mpr fun U hU hxU => ?_
    obtain ⟨y, ⟨hyU, hyS⟩, hyG⟩ := hDense.inter_open_nonempty (U ∩ S)
      (hU.inter isOpen_rhoCoverRegularSet) ⟨x, hxU, hx⟩
    exact ⟨y, hyU, hyG, hyS⟩
  obtain ⟨xj, hxj, hlim⟩ := mem_closure_iff_seq_limit.mp hxcl
  have hW : Continuous W := R.continuous_sphericalXiWeight d r
  let F (x : R.rhoCover h P) (q : Q) := ENNReal.ofReal (D x * ‖W (ψ (q, π x))‖)
  have hF (x : R.rhoCover h P) : Continuous (F x) :=
    ENNReal.continuous_ofReal.comp (continuous_const.mul
      ((hW.comp (hcψ.comp (continuous_id.prodMk continuous_const))).norm))
  have hF' (q : Q) : Continuous (fun x => F x q) :=
    ENNReal.continuous_ofReal.comp (hD.mul ((hW.comp (hcψ.comp
      (continuous_const.prodMk (continuous_rhoCoverProjection P)))).norm))
  have heqF (x : R.rhoCover h P) :
      (∫⁻ q, F x q ∂ν) = ENNReal.ofReal (D x) * (∫⁻ q, O (π x) q ∂ν) := by
    simp only [F, O, ENNReal.ofReal_mul (show 0 ≤ D x from norm_nonneg _), ofReal_norm]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hFin : ENNReal.ofReal (D x) * (∫⁻ q, O (π x) q ∂ν) ≤ (b : ℝ≥0∞) := by
    rw [← heqF]
    calc
      _ = ∫⁻ q, Filter.liminf (fun j => F (xj j) q) atTop ∂ν := by
        congr 1
        funext q
        exact ((hF' q).continuousAt.tendsto.comp hlim).liminf_eq.symm
      _ ≤ Filter.liminf (fun j => ∫⁻ q, F (xj j) q ∂ν) atTop :=
        lintegral_liminf_le fun j => (hF (xj j)).measurable
      _ ≤ (b : ℝ≥0∞) := by
        have hseq : (fun j => ∫⁻ q, F (xj j) q ∂ν) ≤ᶠ[atTop] (fun _ => (b : ℝ≥0∞)) :=
          Eventually.of_forall fun j => by
            change (∫⁻ q, F (xj j) q ∂ν) ≤ (b : ℝ≥0∞)
            rw [heqF]
            exact hGoodBound (xj j) (hxj j).2 (hxj j).1
        simpa using Filter.liminf_le_liminf hseq
  rw [centralizingOrbitFunction_eq_comp_cartanConjOrbit hR hh.1.1]
  refine ⟨(hW.comp (hcψ.comp (continuous_id.prodMk continuous_const))).aestronglyMeasurable,
    hasFiniteIntegral_iff_enorm.mpr ?_⟩
  change (∫⁻ q, O (π x) q ∂ν) < ⊤
  by_contra! hTop
  rw [top_le_iff.mp hTop, ENNReal.mul_top (ENNReal.ofReal_ne_zero_iff.mpr (hpositive x hx))] at hFin
  exact ENNReal.coe_ne_top (top_le_iff.mp hFin)

/-- Every Schwartz function has an absolutely convergent orbital integral at
regular points of the compact Cartan under the constant estimate. -/
theorem integrable_schwartzOrbit_compactCartan
    (hconstant : CompactCartanInvariantIntegralStatement.{u, v})
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h) (hP : R.IsCartanPositiveSystem h P)
    (d : R.IwasawaCoordinates) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure] [IsMulRightInvariant μH]
    (ν : Measure (LeftQuotient (R.cartanSubgroup h))) (hν : IsCompatible (R.cartanSubgroup h) μ μH ν)
    (f : schwartzSubmodule d) (x : R.rhoCover h P) (hx : x ∈ R.rhoCoverRegularSet h P) :
    Integrable (centralizingOrbitFunction (R.cartanSubgroup h) (x.val.1 : R.zeroGroup) f.val) ν := by
  obtain ⟨r, hr, hW⟩ := exists_integrable_sphericalXiWeight_compactCartan hconstant hR hh hP d μ μH ν hν
  let ψ := R.cartanConjOrbit hR hh.1.1
  have hψ : Continuous (fun q => ψ (q, x.val.1)) :=
    (R.continuous_cartanConjOrbit hR hh.1.1).comp (continuous_id.prodMk continuous_const)
  have hf : Continuous f.val := by
    let hI := connectedRealPointsInnerType A G R hR
    let Z := R.zeroReductive hI
    let := Z.expChartedSpace
    exact (show ContMDiff 𝓘(ℝ, Z.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f.val from fun g =>
      Z.contMDiffAt_iff_contDiffAt_mul_exp.mpr (f.property.1 g)).continuous
  let c := (schwartzDerivativeSeminorm d [] [] r f.val).toReal
  have hνf := (f.property.2 [] [] r hr).ne
  have hnorm (g : R.zeroGroup) : ‖f.val g‖ ≤ c * ‖R.sphericalXiWeight d r g‖ := by
    rw [norm_sphericalXiWeight]
    exact HarishChandraSchwartz.norm_le_of_nu (fun g : R.zeroGroup => sphericalXi_pos d (g : G))
      (fun g => R.cartanLength_nonneg (g : G)) hνf g
  have hw := hW x hx
  rw [centralizingOrbitFunction_eq_comp_cartanConjOrbit hR hh.1.1] at hw ⊢
  exact (hw.norm.const_mul c).mono' (hf.comp hψ).aestronglyMeasurable
    (ae_of_all _ fun q => hnorm (ψ (q, x.val.1)))

end Langlands.RealReductive
