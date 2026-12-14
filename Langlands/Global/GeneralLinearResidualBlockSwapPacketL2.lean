import Langlands.Global.GeneralLinearResidualBlockSwapSourceGram
import Langlands.Global.AdelicCompactHeightWavePacketLinear

/-! # The norm-one packet map for two-block cuspidal sections -/
noncomputable section

open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) I

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "E" => blockSwapLineCoordinates F r t
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B


local notation "S" => smoothHeightProfiles
local notation "Q₁" => NormOneRationalQuotient F G

/-- The incomplete Eisenstein series of the inducing section times a
compact profile of the centred first-block height. -/
def blockSwapProfilePeriodization (φ : A → ℂ) (f : S) : A → ℂ :=
  parabolicRationalPeriodization ((fam).p I)
    (fun g => φ g * f.val ((hI₀).mellinHeightCoordinates E g))

set_option maxHeartbeats 1300000 in
/-- Far to the right, the compact packet agrees pointwise with the same
periodization for all shifts. -/
theorem blockSwapProfilePeriodization_eq_packet {φ : A → ℂ} {σ : H}
    (hm : (hI₀).HasCompactHeightMajorant φ E σ) (f : S) (g : A) :
    blockSwapProfilePeriodization F r t φ f g = (hI₀).compactHeightWavePacket φ E σ f.val g := by
  let : Countable (rationalSubgroup F G) := EisensteinConstantTerm.countable_rationalSubgroup_ambient
  let : Countable (ParabolicRationalCosets F ((fam).p I)) := inferInstance
  obtain ⟨hb, he⟩ := (hI₀).mellinWeightedSection_compactHeight φ E σ f.property.1 f.property.2
  obtain ⟨u, hu, hbound⟩ := hm {g} isCompact_singleton
  have hsum : Summable (fun a => ‖(hI₀).eisensteinTerm φ (realToComplexParameter P (E σ)) g a‖) :=
    hu.of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hbound a g (Set.mem_singleton g))
  rw [IsIwasawaCompact.compactHeightWavePacket,
    (hI₀).shiftedEisensteinWavePacket_eq_tsum_mellinWeightedSection φ _ _ _ _ hb g hsum]
  simp_rw [he]
  rfl

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
/-- For either order of the ranks, the incomplete series gives a single
linear map of profiles into the norm-one `L²` space. Its diagonal inner
products are the Gram integrals on every sufficiently far right contour. -/
theorem exists_blockSwapPacketL2 [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)]
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) (φ : A → ℂ)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I φ)
    (hc : (fam).IsCuspidalAlong I φ)
    (hsp : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) φ) :
    ∃ (U : S →ₗ[ℂ] Lp ℂ 2 dG) (R : ℝ),
      (∀ f, U f =ᵐ[dG] fun q : Q₁ => blockSwapProfilePeriodization F r t φ f q.out.val) ∧
      ∀ σ : H, R < σ 0 → ∀ f : S,
        (∀ g, blockSwapProfilePeriodization F r t φ f g = (hI₀).compactHeightWavePacket φ E σ f.val g) ∧
        ⟪U f, U f⟫_ℂ = ∫ q, blockSwapSourceGram F r t φ σ f.val q ∂dG := by
  let : Countable (rationalSubgroup F G) := EisensteinConstantTerm.countable_rationalSubgroup_ambient
  let : Countable (ParabolicRationalCosets F ((fam).p I)) := inferInstance
  let : Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
    ((fam).rootPresentation I).mono_groupHom_f
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  obtain ⟨R₀, hR₀⟩ := (fam).exists_shiftedEisensteinMajorants I hI₀ std (by omega) hρ hφ.1 hφ.2.2.2.2
  obtain ⟨R₁, hR₁⟩ := exists_isRegularParameter_blockSwapLineFamilyParameter F r t R₀
  have hmaj (σ : H) (hσ : R₁ < σ 0) : (hI₀).HasCompactHeightMajorant φ E σ := by
    have hreg := hR₁ (σ 0 : ℂ) (by simpa using hσ)
    have he : realToComplexParameter P (E σ) = (σ 0 : ℂ) • blockSwapLineFamilyParameter F r t := by
      simpa using blockSwapLineCoordinates_vertical F r t σ 0
    rw [← he] at hreg
    exact (hR₀ _ hreg).1
  obtain ⟨_, _, _, _, _, _, R₂, _, _, _, _, _, _, hg⟩ := exists_blockSwapSourceGram F r t B rfl hs
    φ hφ hc hsp (GeneralLinearStandardFamily.relativeSimpleRootsEquivFinOne F B rfl)
  let σ₀ : H := fun _ => max R₁ R₂ + 1
  have h₁ : R₁ < σ₀ 0 := (le_max_left R₁ R₂).trans_lt (lt_add_one _)
  have h₂ : R₂ < σ₀ 0 := (le_max_right R₁ R₂).trans_lt (lt_add_one _)
  have hinv (f : S) : IsLeftInvariantUnder F G (rationalSubgroup F G)
      ((hI₀).compactHeightWavePacket φ E σ₀ f.val) :=
    (hI₀).shiftedEisensteinWavePacket_leftRationalInvariant ((fam).iU I) ((fam).l I)
      hφ.1 ((fam).isUnipotentRadical I) ((fam).isCompatible I).levi _ _ _ _
  obtain ⟨U, hU, hpair⟩ := (hI₀).exists_compactHeightPacketL2 φ E σ₀ hφ.2.1.1
    (hmaj σ₀ h₁) hinv (fun f => (hg σ₀ h₂ f).1)
  have h₀ := blockSwapProfilePeriodization_eq_packet F r t (hmaj σ₀ h₁)
  refine ⟨U, R₁, fun f => (hU f).trans (Filter.Eventually.of_forall fun q => (h₀ f q.out.val).symm), ?_⟩
  intro σ hσ f
  have he := blockSwapProfilePeriodization_eq_packet F r t (hmaj σ hσ) f
  refine ⟨he, (hpair f f).trans (integral_congr_ae (Filter.Eventually.of_forall fun q => ?_))⟩
  simp only [blockSwapSourceGram, blockSwapSourcePacket, ← he, ← h₀]

end Langlands.Global.GeneralLinearResidual
