import Langlands.Representation.RealReductive.AdmissibleFiniteVectorsSmoothProof
import Langlands.Representation.RealReductive.BiKFiniteTrace
import Langlands.Representation.RealReductive.CasimirMultiplierTrace
import Langlands.Representation.RealReductive.DiscreteSeriesInfinitesimalCharacterReductionProof
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.IwasawaCoordinatesExistence
import Langlands.Representation.RealReductive.RegularizedMeasureOrbitalReductionStatement
import Langlands.Representation.RealReductive.SliceSchwartzTest
import Langlands.Representation.RealReductive.SubgroupTraceTransport

/-!
# Proof of the reduction for orbital integrals of functions with the traces of a central
measure on `K`

`RegularizedMeasureOrbitalReductionStatement` holds (`regularizedMeasureOrbitalReduction`).
A test function `f` with the traces of the measure `φ dk` on `K` and the regularizations
`f_j = f_{α_j}`, `g_j = (φ dk)_{α_j}` by Casimir multipliers have the same traces on the
irreducible tempered representations, so by the separation statement the regular orbital
integrals of `f_j − g_j` vanish. Against the smooth invariant approximations `ϕ_n` of a regular
orbital integral, `∫ f_j ϕ_n = ∫ g_j ϕ_n`; letting `j → ∞` gives `∫ f ϕ_n = ∫_K φ ϕ_n dk`, and
letting `n → ∞` gives the orbital integrals of `f`.
-/

noncomputable section

namespace Langlands.RealReductive

open MeasureTheory Langlands.Analysis.OperatorIdeals
open scoped Manifold ContDiff _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-! ### Traces through a multiplier of a test function -/

/-- **Traces through a multiplier.** Let `f'` be continuous with compact support on `G`. If
`π(f')` maps every Harish-Chandra vector `x` to `t • π(f) x`, and `π(f)` is trace class with
trace `c`, then `π(f')` is trace class with trace `t * c`. -/
theorem hasTraceOn_top_of_multiplier (R : RealReductiveGroup 𝔸 G)
    (V : HilbertRepresentation.{v, w} G) [MeasurableSpace (⊤ : Subgroup G)]
    [BorelSpace (⊤ : Subgroup G)] (μ : Measure (⊤ : Subgroup G)) [IsFiniteMeasureOnCompacts μ]
    {f f' : G → ℂ} (hf' : Continuous f') (hfc' : HasCompactSupport f') (t : ℂ)
    (hM : ∀ T T' : V.Space →L[ℂ] V.Space, HasIntegratedOperator V.action ⊤ μ f T →
      HasIntegratedOperator V.action ⊤ μ f' T' →
      ∀ x : harishChandraSpace R V.toFrechet,
        T' (x : V.toFrechet.Space) = t • T (x : V.toFrechet.Space))
    {c : ℂ} (hc : HasTraceOn V.action ⊤ μ f c) :
    HasTraceOn V.action ⊤ μ f' (t * c) := by
  obtain ⟨S, hS, rfl, hSint⟩ := hc
  obtain ⟨hf'', hfc''⟩ := continuous_hasCompactSupport_top hf' hfc'
  obtain ⟨T, hT⟩ := exists_hasIntegratedOperator V.action V.continuous_action ⊤ μ hf'' hfc''
  have heq : Set.EqOn (T : V.Space → V.Space) (t • S : V.Space →L[ℂ] V.Space)
      (harishChandraSpace R V.toFrechet : Set V.toFrechet.Space) := fun x hx =>
    hM S T hSint hT ⟨x, hx⟩
  have hTS : T = t • S :=
    DFunLike.coe_injective (Continuous.ext_on (dense_harishChandraSpace R V.toFrechet)
      T.continuous (t • S).continuous heq)
  refine ⟨T, ?_, ?_, hT⟩
  · rw [hTS]
    exact isTraceClass_smul t S hS
  · rw [hTS]
    exact operatorTrace_smul t S hS

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

/-! ### Groups with `⁰G = G` -/

/-- For `G` of inner type with `⁰G = G`, the split component `A_G` is trivial: `⁰G × A_G ≃ G`
by multiplication, and `a ∈ A_G` is also in `⁰G`. -/
theorem splitComponent_coe_eq_one (hzero : R.zeroGroup = ⊤) (hR : R.IsInnerType)
    (a : R.splitComponent) : (a : G) = 1 := by
  obtain ⟨e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
  let a₀ : R.zeroGroup := ⟨(a : G), hzero.symm ▸ Subgroup.mem_top (a : G)⟩
  have h : e (a₀, 1) = e (1, a) := by simp [he, a₀]
  have ha : (1 : R.splitComponent) = a := congrArg Prod.snd (e.injective h)
  exact (congrArg Subtype.val ha).symm

/-- For `G` of inner type with `⁰G = G`, every smooth compactly supported function on `G` is a
test function for the trivial character of `A_G`. -/
theorem mem_testFunction_one (hzero : R.zeroGroup = ⊤) (hR : R.IsInnerType) {f : G → ℂ}
    (hf : letI := moduleNormedRing 𝔸
      letI := moduleNormedAlgebra 𝔸
      letI := R.expChartedSpace
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f)
    (hfc : HasCompactSupport f) : f ∈ TestFunction R 1 := by
  rw [mem_testFunction]
  refine ⟨hf, hfc.comp_homeomorph (R.fullSliceEquiv hzero).toHomeomorph, fun a g => ?_⟩
  rw [R.splitComponent_coe_eq_one hzero hR a, one_mul, MonoidHom.one_apply, Units.val_one,
    one_mul]

/-- With `⁰G = G`, integrals over `⊤` for the image of a measure `μ` on `⁰G` are integrals
over `⁰G` for `μ`. -/
theorem integral_top_map (hzero : R.zeroGroup = ⊤) [MeasurableSpace (⊤ : Subgroup G)]
    [BorelSpace (⊤ : Subgroup G)] (μ : Measure R.zeroGroup) (F : G → ℂ) :
    ∫ g : (⊤ : Subgroup G), F g ∂(μ.map (Subgroup.continuousMulEquivOfEq hzero)) =
      ∫ x : R.zeroGroup, F x ∂μ := by
  let e' : R.zeroGroup ≃ᵐ (⊤ : Subgroup G) :=
    (Subgroup.continuousMulEquivOfEq hzero).toHomeomorph.toMeasurableEquiv
  have hmap : μ.map (Subgroup.continuousMulEquivOfEq hzero) = μ.map e' := rfl
  rw [hmap, integral_map_equiv e']
  rfl

/-- With `⁰G = G`, a continuous function on `G` with compact support times a continuous function
is integrable on `⁰G` for a measure finite on compact sets. -/
theorem integrable_mul_of_hasCompactSupport (hzero : R.zeroGroup = ⊤)
    (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ] {F ϕ : G → ℂ} (hF : Continuous F)
    (hFc : HasCompactSupport F) (hϕ : Continuous ϕ) :
    Integrable (fun x : R.zeroGroup => F x * ϕ x) μ := by
  have hc : HasCompactSupport fun x : R.zeroGroup => F x :=
    hFc.comp_homeomorph (R.fullSliceEquiv hzero).toHomeomorph
  exact ((hF.comp continuous_subtype_val).mul (hϕ.comp continuous_subtype_val)).integrable_of_hasCompactSupport
    hc.mul_right

end RealReductiveGroup

/-! ### The reduction -/

/-- **`RegularizedMeasureOrbitalReductionStatement` holds.** -/
theorem regularizedMeasureOrbitalReduction (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    RegularizedMeasureOrbitalReductionStatement.{u, v, w} R := by
  intro hTOS hL hA hR hconn hzero hell φ hφc hφconj hφfin μ hμ f hfs hfc hfbi htr
  have hI : R.IsInnerType := connectedRealPointsInnerType 𝔸 G R hR
  have := hμ
  let e : R.zeroGroup ≃ₜ* (⊤ : Subgroup G) := Subgroup.continuousMulEquivOfEq hzero
  have he : ∀ x : R.zeroGroup, ((e x : (⊤ : Subgroup G)) : G) = x := fun _ => rfl
  let μ' : Measure (⊤ : Subgroup G) := μ.map e
  obtain ⟨B, N, Y, s', hB, hΩ, hLμ⟩ := hL hI
  obtain ⟨M, M', α, hM1, hL1, hL2⟩ := hLμ μ' inferInstance
  have hfmem : f ∈ R.biKFiniteTestFunctions :=
    ⟨R.mem_smoothTestFunctions.mpr ⟨hfs, hfc⟩, _, hfbi, fun p => Submodule.subset_span ⟨p, rfl⟩⟩
  let fB : R.biKFiniteTestFunctions := ⟨f, hfmem⟩
  have hφK : R.IsKFiniteDensity φ := ⟨hφc, hφfin⟩
  let a : R.kFiniteDistributionAlgebra :=
    ⟨R.densityOperator φ, R.densityOperator_mem_kFiniteDistributionAlgebra hφK⟩
  let fj : ℕ → G → ℂ := fun j => (M' (α j) fB : G → ℂ)
  let gj : ℕ → G → ℂ := fun j => (M (α j) a : G → ℂ)
  have hfj : ∀ j, Continuous (fj j) ∧ HasCompactSupport (fj j) := fun j =>
    continuous_hasCompactSupport_of_mem_smoothTestFunctions R (M' (α j) fB).2.1
  have hgj : ∀ j, Continuous (gj j) ∧ HasCompactSupport (gj j) := fun j =>
    continuous_hasCompactSupport_of_mem_smoothTestFunctions R (M (α j) a).2.1
  have hfjs := fun j => (R.mem_smoothTestFunctions.mp (M' (α j) fB).2.1).1
  have hgjs := fun j => (R.mem_smoothTestFunctions.mp (M (α j) a).2.1).1
  -- the regular orbital integrals of `f_j - g_j` vanish
  have hsep : ∀ j, ∀ δ : R.zeroGroup, R.IsRegular (δ : G) → ∀ m' : OrbitalMeasureData μ δ,
      orbitalIntegralOn m' (fun x : R.zeroGroup => (fj j - gj j) x) = 0 := by
    intro j
    obtain ⟨coordinates⟩ := R.nonempty_iwasawaCoordinates_of_jointEigenspaces
    have hFt : fj j ∈ TestFunction R 1 := R.mem_testFunction_one hzero hI (hfjs j) (hfj j).2
    have hGt : gj j ∈ TestFunction R 1 := R.mem_testFunction_one hzero hI (hgjs j) (hgj j).2
    have hdiff : fj j - gj j ∈ TestFunction R 1 := (TestFunction R 1).sub_mem hFt hGt
    refine hTOS hR coordinates μ hμ 1 continuous_const (fun x : R.zeroGroup => (fj j - gj j) x)
      (R.schwartzSpace_restrict_testFunction hI coordinates hdiff) ?_
    intro τ Θ hτ htemp _ hΘ
    have hscalar : ∀ (b : R.splitComponent) (x : τ.Space),
        τ.action (b : G) x = ((1 : R.splitComponent →* ℂˣ) b : ℂ) • x := fun b x => by
      rw [R.splitComponent_coe_eq_one hzero hI b, map_one, MonoidHom.one_apply, Units.val_one,
        one_smul]
      rfl
    have hadm := isAdmissibleLC_of_isUnitaryOnZeroGroup R hI τ hτ htemp.1 1 hscalar
    have hHC := isHarishChandraModuleOf_harishChandra R τ.toFrechet
    have hirr := (isTopologicallyIrreducibleLC_iff_isIrreducibleGKModule hadm hHC).1 hτ
    obtain ⟨χ, hχ⟩ :=
      exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible R hI hHC hirr hadm
    obtain ⟨c, hcK, hcG⟩ := htr τ hadm _ _ hHC (GKModule.hasFiniteLength_of_isIrreducible hirr)
    have hcG' : HasTraceOn τ.action ⊤ μ' f c := hcG.map_equiv e he
    let t := (α j).transform (χ ⟨R.casimir Y s', hΩ⟩)
    have hF : HasTraceOn τ.action ⊤ μ' (fj j) (t * c) :=
      hasTraceOn_top_of_multiplier R τ μ' (hfj j).1 (hfj j).2 t
        (fun T T' hT hT' x => (hM1 τ hadm _ _ hHC χ hχ (α j)).2 fB T T' hT hT' x) hcG'
    have hG : HasTraceOn τ.action ⊤ μ' (gj j) (t * c) :=
      hasTraceOn_top_of_densityOperator R τ μ' (hgj j).1 (hgj j).2 hφc t
        (fun T hT x y hxy => (hM1 τ hadm _ _ hHC χ hχ (α j)).1 a T hT x y hxy) hcK
    have hF0 : HasTraceOn τ.action R.zeroGroup μ (fj j) (t * c) := hF.of_map_equiv e he
    have hG0 : HasTraceOn τ.action R.zeroGroup μ (gj j) (t * c) := hG.of_map_equiv e he
    have e1 : (∫ g : R.zeroGroup, fj j g * Θ g ∂μ) = t * c := (hΘ.2.2 _ hFt).eq hF0
    have e2 : (∫ g : R.zeroGroup, gj j g * Θ g ∂μ) = t * c := (hΘ.2.2 _ hGt).eq hG0
    have hint := (hΘ.2.1 _ hFt).sub (hΘ.2.1 _ hGt)
    have hfun : (fun g : R.zeroGroup => (fj j - gj j) (g : G) * Θ g) =
        fun g : R.zeroGroup => fj j (g : G) * Θ g - gj j (g : G) * Θ g := by
      funext g
      simp only [Pi.sub_apply, sub_mul]
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hint
    · rw [hfun, integral_sub (hΘ.2.1 _ hFt) (hΘ.2.1 _ hGt), e1, e2, sub_self]
  -- integrals against the approximations
  have hkey : ∀ ϕ : G → ℂ,
      (letI := moduleNormedRing 𝔸
       letI := moduleNormedAlgebra 𝔸
       letI := R.expChartedSpace
       ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ ϕ) →
      (∀ j, ∫ x : R.zeroGroup, (fj j - gj j) x * ϕ x ∂μ = 0) →
      ∫ x : R.zeroGroup, f x * ϕ x ∂μ = ∫ k, φ k * ϕ k ∂R.maximalCompactHaar := by
    intro ϕ hϕ hzeroj
    have hϕc : Continuous ϕ := by
      let := moduleNormedRing 𝔸
      let := moduleNormedAlgebra 𝔸
      let := R.expChartedSpace
      exact hϕ.continuous
    have hu : Filter.Tendsto (fun j => ∫ x : R.zeroGroup, fj j x * ϕ x ∂μ) Filter.atTop
        (𝓝 (∫ x : R.zeroGroup, f x * ϕ x ∂μ)) := by
      convert hL2 fB ϕ hϕ using 2
      · exact (R.integral_top_map hzero μ fun y => fj _ y * ϕ y).symm
      · exact (R.integral_top_map hzero μ fun y => f y * ϕ y).symm
    have hv : Filter.Tendsto (fun j => ∫ x : R.zeroGroup, gj j x * ϕ x ∂μ) Filter.atTop
        (𝓝 (∫ k, φ k * ϕ k ∂R.maximalCompactHaar)) := by
      convert hL1 φ hφK a rfl ϕ hϕ using 2
      exact (R.integral_top_map hzero μ fun y => gj _ y * ϕ y).symm
    have huv : (fun j => ∫ x : R.zeroGroup, fj j x * ϕ x ∂μ) =
        fun j => ∫ x : R.zeroGroup, gj j x * ϕ x ∂μ := by
      funext j
      have h := hzeroj j
      have hfun : (fun x : R.zeroGroup => (fj j - gj j) (x : G) * ϕ x) =
          fun x : R.zeroGroup => fj j (x : G) * ϕ x - gj j (x : G) * ϕ x := by
        funext x
        simp only [Pi.sub_apply, sub_mul]
      rw [hfun, integral_sub (R.integrable_mul_of_hasCompactSupport hzero μ (hfj j).1 (hfj j).2 hϕc)
        (R.integrable_mul_of_hasCompactSupport hzero μ (hgj j).1 (hgj j).2 hϕc)] at h
      exact sub_eq_zero.mp h
    rw [huv] at hu
    exact tendsto_nhds_unique hu hv
  -- the two conclusions
  have happrox : ∀ (γ : R.zeroGroup), R.IsRegular (γ : G) → ∀ m : OrbitalMeasureData μ γ,
      ∃ ϕ : ℕ → G → ℂ,
        (∀ n, ∫ x : R.zeroGroup, f x * ϕ n x ∂μ = ∫ k, φ k * ϕ n k ∂R.maximalCompactHaar) ∧
        Filter.Tendsto (fun n => ∫ x : R.zeroGroup, f x * ϕ n x ∂μ) Filter.atTop
          (𝓝 (orbitalIntegralOn m (fun x : R.zeroGroup => f x))) ∧
        (¬ R.IsEllipticRegular (γ : G) →
          Filter.Tendsto (fun n => ∫ k, φ k * ϕ n k ∂R.maximalCompactHaar) Filter.atTop
            (𝓝 0)) ∧
        ∀ k : R.maximalCompact, (k : G) = γ →
          Filter.Tendsto (fun n =>
            (((m.centralizer Set.univ).toReal *
                LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
                  (R.maximalCompactAdjoint k).toLinearMap ∘ₗ
                    (R.pSpace.subtype ∘ₗ
                      Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
                        R.isCompl_realKAlgebra_pSpace.symm)) : ℝ) : ℂ) *
              ∫ k', φ k' * ϕ n k' ∂R.maximalCompactHaar) Filter.atTop (𝓝 (φ k)) := by
    intro γ hγ m
    obtain ⟨ϕ, hϕs, hi, hii, hiii⟩ := hA hR hconn hzero hell μ hμ γ hγ m
    refine ⟨ϕ, fun n => hkey (ϕ n) (hϕs n) fun j => ?_, hii f hfs hfc,
      (hiii φ hφc hφconj).1, (hiii φ hφc hφconj).2⟩
    have hsub : (fj j - gj j) ∈ TestFunction R 1 :=
      (TestFunction R 1).sub_mem (R.mem_testFunction_one hzero hI (hfjs j) (hfj j).2)
        (R.mem_testFunction_one hzero hI (hgjs j) (hgj j).2)
    exact hi (fj j - gj j) hsub.1 ((hfj j).2.sub (hgj j).2) (hsep j) n
  refine ⟨fun γ hγ hne m => ?_, fun γ k hk hγ m => ?_⟩
  · obtain ⟨ϕ, hkeyn, hlim, hne0, -⟩ := happrox γ hγ m
    have hlim' := hlim
    simp only [hkeyn] at hlim'
    exact tendsto_nhds_unique hlim' (hne0 hne)
  · obtain ⟨ϕ, hkeyn, hlim, -, hell'⟩ := happrox γ hγ.1 m
    have h1 := (hlim.const_mul ((((m.centralizer Set.univ).toReal *
        LinearMap.det ((1 : Module.End ℝ R.lieAlgebra) -
          (R.maximalCompactAdjoint k).toLinearMap ∘ₗ
            (R.pSpace.subtype ∘ₗ
              Submodule.projectionOnto R.pSpace R.realKAlgebra.toSubmodule
                R.isCompl_realKAlgebra_pSpace.symm)) : ℝ) : ℂ)))
    simp only [hkeyn] at h1
    exact tendsto_nhds_unique h1 (hell' k hk)

end Langlands.RealReductive
