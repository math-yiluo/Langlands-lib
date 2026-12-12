import Langlands.Representation.Archimedean.CompactSupportIntegratedAction
import Langlands.Representation.RealReductive.CasimirMultiplierSubtractionStatement
import Langlands.Representation.RealReductive.FiniteDimensionalHarishChandraAction
import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra
import Langlands.Representation.RealReductive.ScalarCharacterTestSeparationProof

/-! # Proof of subtraction of regularizations by Casimir multipliers -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory
open scoped CompactlySupported

set_option autoImplicit false

universe u v w

private theorem profile_support_compact (α : CasimirMultiplier) : HasCompactSupport α.profile :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal α.support_profile_subset isClosed_Icc)

private def profileDifference (α β : CasimirMultiplier) : CasimirMultiplier where
  profile := α.profile - β.profile
  radius := max α.radius β.radius
  radius_nonneg := α.radius_nonneg.trans (le_max_left _ _)
  contDiff_profile := α.contDiff_profile.sub β.contDiff_profile
  profile_neg x := by simp only [Pi.sub_apply, α.profile_neg, β.profile_neg]
  support_profile_subset := by
    intro x hx
    by_contra hout
    have hα := Set.Icc_subset_Icc (neg_le_neg (le_max_left α.radius β.radius))
      (le_max_left α.radius β.radius)
    have hβ := Set.Icc_subset_Icc (neg_le_neg (le_max_right α.radius β.radius))
      (le_max_right α.radius β.radius)
    have hα0 : α.profile x = 0 := by
      by_contra hn
      exact hout (hα (α.support_profile_subset hn))
    have hβ0 : β.profile x = 0 := by
      by_contra hn
      exact hout (hβ (β.support_profile_subset hn))
    exact hx (sub_eq_zero.mpr (hα0.trans hβ0.symm))

private theorem profileDifference_transform (α β : CasimirMultiplier) (z : ℂ) :
    (profileDifference α β).transform z = α.transform z - β.transform z := by
  let E (x : ℝ) : ℂ := Complex.exp (z ^ (1 / 2 : ℂ) * x)
  have hE : Continuous E := Complex.continuous_exp.comp
    (continuous_const.mul Complex.continuous_ofReal)
  have hInt (η : CasimirMultiplier) : Integrable (fun x => η.profile x * E x) :=
    (η.contDiff_profile.continuous.mul hE).integrable_of_hasCompactSupport
      (profile_support_compact η).mul_right
  simpa only [CasimirMultiplier.transform, profileDifference, Pi.sub_apply, sub_mul, E] using
    integral_sub (hInt α) (hInt β)

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (⊤ : Subgroup G)]
  [BorelSpace (⊤ : Subgroup G)]

/-- Scalar-character integrated actions make the regularization respect profile subtraction. -/
theorem casimirMultiplierSubtraction (R : RealReductiveGroup 𝔸 G) :
    CasimirMultiplierSubtractionStatement.{u, v, w} R := by
  intro hCenter adj hFaithful μ hμ Ω f hf hc hF α β
  let : μ.IsHaarMeasure := hμ
  let γ := profileDifference α β
  have hγ : ∀ z, γ.transform z = α.transform z - β.transform z := profileDifference_transform α β
  refine ⟨γ, rfl, hγ, ?_⟩
  apply sub_eq_zero.mp
  apply scalarCharacterTestSeparation.{u, v, w} R hCenter adj hFaithful μ hμ
    (f γ - (f α - f β)) ((hf γ).sub ((hf α).sub (hf β)))
    ((hc γ).sub ((hc α).sub (hc β)))
  intro V hFd χ hχ x
  obtain ⟨y, hy⟩ := hF V hFd χ hχ x
  let A (η : CasimirMultiplier) (g : (⊤ : Subgroup G)) : V.Space := f η g • V.action g x
  have hV : Continuous (fun g : (⊤ : Subgroup G) => V.action g x) :=
    V.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
  have hA (η : CasimirMultiplier) : Integrable (A η) μ := by
    have hs : HasCompactSupport (fun g : (⊤ : Subgroup G) => f η g.val) :=
      (hc η).comp_isClosedEmbedding
        (IsClosed.isClosedEmbedding_subtypeVal
          (show IsClosed ((⊤ : Subgroup G) : Set G) from isClosed_univ))
    exact (((hf η).comp continuous_subtype_val).smul hV).integrable_of_hasCompactSupport
      hs.smul_right
  calc
    _ = ∫ g : (⊤ : Subgroup G), A γ g - (A α g - A β g) ∂μ := by simp only [A, Pi.sub_apply, sub_smul]
    _ = (∫ g, A γ g ∂μ) - ((∫ g, A α g ∂μ) - ∫ g, A β g ∂μ) :=
      (integral_sub (hA γ) ((hA α).sub (hA β))).trans
        (congrArg (fun z => (∫ g, A γ g ∂μ) - z) (integral_sub (hA α) (hA β)))
    _ = 0 := by
      change (∫ g : (⊤ : Subgroup G), f γ g • V.action g x ∂μ) -
        ((∫ g : (⊤ : Subgroup G), f α g • V.action g x ∂μ) -
          ∫ g : (⊤ : Subgroup G), f β g • V.action g x ∂μ) = 0
      rw [hy γ, hy α, hy β, hγ, sub_smul, sub_self]

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

set_option maxHeartbeats 600000 in
/-- The multiplier action on scalar-character Harish-Chandra vectors gives subtraction
for regularizations of a compact density. -/
theorem casimirMultiplierDensitySubtraction
    {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)]
    (hCenter : ∀ (k : R.maximalCompact), ∀ z ∈ R.envelopingCenter,
      R.envelopingAdjoint (k : G) z = z)
    (adj : G → G)
    (hMatrix : ∃ (ι : Type w) (hFin : Fintype ι) (hEq : DecidableEq ι),
      letI := hFin
      letI := hEq
      ∃ ρ : G →* Matrix ι ι ℂ,
        Continuous ρ ∧ Function.Injective ρ ∧ ∀ g, ρ (adj g) = star (ρ g))
    (μ : Measure (⊤ : Subgroup G)) (hμ : μ.IsHaarMeasure) (Ω : R.envelopingCenter)
    (h : G → ℂ) (hh : Continuous (fun k : R.maximalCompact => h k))
    (f : CasimirMultiplier → R.biKFiniteTestFunctions)
    (hScalar : ∀ (V : HilbertRepresentation.{v, w} G), IsAdmissibleLC V.action R.maximalCompact →
      ∀ χ : R.envelopingCenter →ₐ[ℂ] ℂ,
        HasSpecifiedInfinitesimalCharacter R (harishChandraLieAction R V.toFrechet) χ →
        ∀ α (T : V.Space →L[ℂ] V.Space),
          HasIntegratedOperator V.action ⊤ μ (f α : G → ℂ) T →
          ∀ (x : harishChandraSpace R V.toFrechet) (y : V.Space),
            R.IsDistributionActionValue V.action (R.densityOperator h) (x : V.toFrechet.Space) y →
              T (x : V.toFrechet.Space) = α.transform (χ Ω) • y)
    (α β : CasimirMultiplier) :
    ∃ γ : CasimirMultiplier, γ.radius = max α.radius β.radius ∧
      (∀ z, γ.transform z = α.transform z - β.transform z) ∧
      (f γ : G → ℂ) = (f α : G → ℂ) - (f β : G → ℂ) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let : μ.IsHaarMeasure := hμ
  have hTest (η : CasimirMultiplier) :
      Continuous (f η : G → ℂ) ∧ HasCompactSupport (f η : G → ℂ) := by
    obtain ⟨hs, hc⟩ := R.mem_smoothTestFunctions.mp (f η).property.1
    exact ⟨hs.continuous, hc⟩
  refine casimirMultiplierSubtraction.{u, v, w} R hCenter adj hMatrix μ hμ Ω
    (fun η => (f η : G → ℂ)) (fun η => (hTest η).1) (fun η => (hTest η).2) ?_ α β
  intro V hFd χ hχ x
  let : FiniteDimensional ℂ V.Space := hFd
  let : CompactSpace R.maximalCompact := R.compactSpace_maximalCompact
  have integrated (H : Subgroup G) [MeasurableSpace H] [BorelSpace H]
      (ν : Measure H) [IsFiniteMeasureOnCompacts ν] (q : G → ℂ)
      (hq : Continuous (fun k : H => q k)) (hqc : HasCompactSupport (fun k : H => q k)) :
      ∃ T : V.Space →L[ℂ] V.Space, HasIntegratedOperator V.action H ν q T := by
    let ρ := V.action.comp H.subtype
    have hρ : IsContinuousRepresentation ρ :=
      V.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
    let ψ : C_c(H, ℂ) := ⟨⟨_, hq⟩, hqc⟩
    exact ⟨integratedCompactSupportAction ρ hρ ν ψ, fun z =>
      ⟨integrable_compactSupport_action ρ hρ ν ψ z,
        integratedCompactSupportAction_apply ρ hρ ν ψ z⟩⟩
  obtain ⟨S, hS⟩ := integrated R.maximalCompact R.maximalCompactHaar h hh
    (HasCompactSupport.of_compactSpace _)
  let xK := (R.finiteDimensionalHarishChandraEquiv V).symm x
  have hx : (xK : V.toFrechet.Space) = x :=
    (R.finiteDimensionalHarishChandraEquiv V).apply_symm_apply x
  refine ⟨S x, fun η => ?_⟩
  obtain ⟨T, hT⟩ := integrated ⊤ μ (f η) ((hTest η).1.comp continuous_subtype_val)
    ((hTest η).2.comp_isClosedEmbedding isClosed_univ.isClosedEmbedding_subtypeVal)
  have hAdm : IsAdmissibleLC V.action R.maximalCompact := fun _ _ _ => inferInstance
  rw [← (hT x).2]
  exact hx ▸ hScalar V hAdm χ hχ η T hT xK (S x)
    (hx.symm ▸ R.isDistributionActionValue_densityOperator V.action hh hS x)

end Langlands.RealReductive
