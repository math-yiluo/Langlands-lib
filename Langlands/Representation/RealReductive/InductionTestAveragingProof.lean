import Langlands.Representation.RealReductive.InductionTestAveragingStatement
import Langlands.Analysis.CompactTestCompleteness

/-! # Test function averaging and the closed graph theorem -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open TopologicalSpace MeasureTheory Langlands.LinearLieGroup Set Langlands.Analysis
open scoped Distributions ContDiff

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (μ : Measure P.inducingSubgroup) [IsFiniteMeasureOnCompacts μ]
  (v : σ.Space) {Ω : Opens 𝔸} (hΩ : (Ω : Set 𝔸) ⊆ range (Units.val : 𝔸ˣ → 𝔸))

include hΩ

/-- Integrability of the complex test average. -/
theorem integrable_testAverage (φ : 𝓓(Ω, ℂ)) (g : G) :
    Integrable (fun s : P.inducingSubgroup =>
      φ (R.toUnits (g * s) : 𝔸) • P.inducingRep σ ν s v) μ := by
  have _ := R.t2Space
  have _ := R.secondCountableTopology
  have _ : SecondCountableTopology P.inducingSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSubgroup : Set G)
  have hK := R.isCompact_preimage_coe_toUnits φ.hasCompactSupport (φ.tsupport_subset.trans hΩ)
  have hc : Continuous (fun s : P.inducingSubgroup => φ (R.toUnits (g * s) : 𝔸)) :=
    φ.continuous.comp (continuous_coe_toUnits.comp (continuous_const.mul continuous_subtype_val))
  apply (hc.smul (P.continuous_inducingRep_apply_const σ ν v)).integrable_of_hasCompactSupport
  refine HasCompactSupport.intro (P.isCompact_preimage_inducingSubgroup
    ((Homeomorph.mulLeft g).isCompact_preimage.mpr hK)) fun s hs => ?_
  change φ (R.toUnits (g * s) : 𝔸) • P.inducingRep σ ν s v = 0
  rw [image_eq_zero_of_notMem_tsupport (show (R.toUnits (g * s) : 𝔸) ∉ tsupport φ from hs),
    zero_smul]

private theorem continuous_testAverage (K : Compacts 𝔸) (hK : (K : Set 𝔸) ⊆ Ω) (g : G) :
    Continuous fun φ : 𝓓_{K}(𝔸, ℂ) => ∫ s : P.inducingSubgroup,
      φ (R.toUnits (g * s) : 𝔸) • P.inducingRep σ ν s v ∂μ := by
  have _ := R.t2Space
  have _ := R.secondCountableTopology
  have _ : SecondCountableTopology P.inducingSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.inducingSubgroup : Set G)
  have hk := R.isCompact_preimage_coe_toUnits K.isCompact (hK.trans hΩ)
  have hS := P.isCompact_preimage_inducingSubgroup
    ((Homeomorph.mulLeft g).isCompact_preimage.mpr hk)
  let f (φ : 𝓓_{K}(𝔸, ℂ)) (s : P.inducingSubgroup) := φ (R.toUnits (g * s) : 𝔸)
  have hf : Continuous f.uncurry := continuous_fst.eval (continuous_coe_toUnits.comp
    (continuous_const.mul (continuous_subtype_val.comp continuous_snd)))
  have hg := (P.continuous_inducingRep_apply_const σ ν v).continuousOn.integrableOn_compact
    (μ := μ) hS
  refine continuousOn_univ.mp (continuousOn_integral_bilinear_of_locally_integrable_of_compact_support
    (ContinuousLinearMap.lsmul ℂ ℂ (E := σ.Space)).flip (f := f) hS hf.continuousOn ?_ hg)
  intro φ s _ hs
  change φ (R.toUnits (g * s) : 𝔸) = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hs (φ.tsupport_subset h))

variable [μ.IsMulLeftInvariant]

private theorem testAverage_mem (φ : 𝓓(Ω, ℂ)) :
    (fun g : G => ∫ s : P.inducingSubgroup, φ (R.toUnits (g * s) : 𝔸) • P.inducingRep σ ν s v ∂μ) ∈
      P.normalizedInductionSmooth σ ν := by
  let a := TestFunction.postcompCLM Complex.reCLM φ
  let b := TestFunction.postcompCLM Complex.imCLM φ
  have h (p : 𝓓(Ω, ℝ)) := P.averagedSection_mem σ ν μ v p.contDiff p.hasCompactSupport
    (p.tsupport_subset.trans hΩ)
  have hi (p : 𝓓(Ω, ℝ)) (g : G) := P.integrable_averaged μ p.contDiff p.hasCompactSupport
    (p.tsupport_subset.trans hΩ) (P.continuous_inducingRep_apply_const σ ν v) g
  have he : (fun g : G => ∫ s : P.inducingSubgroup,
      φ (R.toUnits (g * s) : 𝔸) • P.inducingRep σ ν s v ∂μ) =
      P.averagedSection σ ν μ a v + Complex.I • P.averagedSection σ ν μ b v := by
    ext g
    rw [Pi.add_apply, Pi.smul_apply, averagedSection_apply, averagedSection_apply,
      ← integral_smul]
    erw [← integral_add (hi a g) ((hi b g).smul Complex.I)]
    apply integral_congr_ae
    filter_upwards with s
    rw [toUnits_mul_coe]
    let y : 𝔸 := (R.toUnits g : 𝔸) * (R.toUnits (s : G) : 𝔸)
    have e : φ y = (a y : ℂ) + Complex.I * (b y : ℂ) := by
      change φ y = ↑(φ y).re + Complex.I * ↑(φ y).im
      rw [mul_comm, Complex.re_add_im]
    change φ y • P.inducingRep σ ν s v = a y • P.inducingRep σ ν s v +
      Complex.I • b y • P.inducingRep σ ν s v
    rw [e, add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  rw [he]
  exact (P.normalizedInductionSmooth σ ν).add_mem (h a)
    ((P.normalizedInductionSmooth σ ν).smul_mem _ (h b))

omit hΩ [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] in
private theorem continuous_testLift {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup W] [Module ℂ W] [TopologicalSpace W] [T2Space W]
    {Γ : TopologicalSpace.Opens E} (π : FrechetRepresentation G)
    (j : π.Space →L[ℂ] W) (hj : Function.Injective j)
    (A : 𝓓(Γ, ℂ) →ₗ[ℂ] π.Space)
    (hc : ∀ (K : Compacts E) (hK : (K : Set E) ⊆ Γ),
      Continuous (fun φ : 𝓓_{K}(E, ℂ) => j (A (TestFunction.ofSupportedIn hK φ)))) :
    Continuous A := by
  let : IsScalarTower ℝ ℂ π.Space := IsScalarTower.restrictScalars ..
  let : ContinuousSMul ℝ π.Space :=
    ⟨(Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd⟩
  apply (TestFunction.continuous_iff_continuous_comp A).mpr
  intro K hK
  let : CompleteSpace 𝓓_{K}(E, ℂ) := completeSpace_compactSmoothTests K
  let : BaireSpace 𝓓_{K}(E, ℂ) := baireSpace_compactSmoothTests K
  let : FirstCountableTopology 𝓓_{K}(E, ℂ) :=
    (ContDiffMapSupportedIn.isUniformEmbedding_pi_structureMapCLM ℝ
      (E := E) (F := ℂ) (n := ⊤) (K := K)).isEmbedding.isInducing.firstCountableTopology
  let M : 𝓓_{K}(E, ℂ) →L[ℂ] W :=
    ⟨j.toLinearMap.comp (A.comp (TestFunction.ofSupportedInCLM ℂ hK).toLinearMap), hc K hK⟩
  obtain ⟨N, hN⟩ := frechetClosedGraphLift M j hj
    (fun φ => ⟨A (TestFunction.ofSupportedIn hK φ), rfl⟩)
  exact N.continuous.congr (fun φ => hj (hN φ))

omit hΩ in
/-- Complex test averaging is continuous into the smooth section space. -/
theorem inductionTestAveraging : InductionTestAveraging.{u,v,b} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ _ _ R P σ ν hσ μ _ _ v Ω hΩ
  let π := P.smoothInductionFrechet σ ν hσ
  let f (a : 𝓓(Ω, ℂ)) (g : G) (s : P.inducingSubgroup) :=
    a (R.toUnits (g * s) : 𝔸) • P.inducingRep σ ν s v
  let A : 𝓓(Ω, ℂ) →ₗ[ℂ] π.Space :=
    { toFun := fun φ => ⟨_, P.testAverage_mem σ ν μ v hΩ φ⟩
      map_add' := by
        intro φ ψ
        apply Subtype.ext; funext g
        change (∫ s, f (φ + ψ) g s ∂μ) = (∫ s, f φ g s ∂μ) + ∫ s, f ψ g s ∂μ
        erw [← integral_add (P.integrable_testAverage σ ν μ v hΩ φ g)
          (P.integrable_testAverage σ ν μ v hΩ ψ g)]
        apply integral_congr_ae
        filter_upwards with s
        exact add_smul (φ (R.toUnits (g * s) : 𝔸)) (ψ (R.toUnits (g * s) : 𝔸))
          (P.inducingRep σ ν s v)
      map_smul' := by
        intro c φ
        apply Subtype.ext; funext g
        change (∫ s, f (c • φ) g s ∂μ) = c • ∫ s, f φ g s ∂μ
        rw [← integral_smul]
        apply integral_congr_ae
        filter_upwards with s
        exact mul_smul c (φ (R.toUnits (g * s) : 𝔸)) (P.inducingRep σ ν s v) }
  let : TopologicalSpace ↥(P.normalizedInductionSmooth σ ν) := P.smoothInductionTopology σ ν
  let j : π.Space →L[ℂ] (R.maximalCompact → σ.Space) :=
    { toFun := fun f k => f.val k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      cont := continuous_pi fun k => (P.continuous_normalizedInductionCompactRestriction σ ν).eval
        (continuous_const (y := k)) }
  have hj : Function.Injective j := fun _ _ h =>
    P.injective_normalizedInductionCompactRestriction σ ν (ContinuousMap.ext (congrFun h))
  refine ⟨⟨A, continuous_testLift π j hj A ?_⟩, fun _ _ => rfl⟩
  intro K hK
  exact continuous_pi fun k => P.continuous_testAverage σ ν μ v hΩ K hK k

end Langlands.RealReductive.ParabolicPair
