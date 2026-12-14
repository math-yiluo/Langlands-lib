import Langlands.Global.GeneralLinearResidualBlockSwapPacketDetection
import Langlands.Global.AdelicCompactHeightWavePacketHecke

/-! # Hecke translation of two-block incomplete Eisenstein series -/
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
open Langlands.Unramified

set_option maxHeartbeats 1500000 in
theorem exists_blockSwapCompactHeightMajorant [Fintype (relativeWeylGroup (fam).i)]
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) (φ : A → ℂ)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I φ) :
    ∃ R : ℝ, ∀ σ : H, R < σ 0 → (hI₀).HasCompactHeightMajorant φ E σ := by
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
  exact ⟨R₁, hmaj⟩

set_option maxHeartbeats 1200000 in
theorem blockSwapProfilePeriodization_invariant [Fintype (relativeWeylGroup (fam).i)]
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) (φ : A → ℂ)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I φ) (f : S) :
    IsLeftInvariantUnder F G (rationalSubgroup F G) (blockSwapProfilePeriodization F r t φ f) := by
  obtain ⟨R, hR⟩ := exists_blockSwapCompactHeightMajorant F r t hs φ hφ
  let σ : H := fun _ => R + 1
  have he := blockSwapProfilePeriodization_eq_packet F r t (hR σ (lt_add_one _)) f
  rw [funext he]
  exact (hI₀).shiftedEisensteinWavePacket_leftRationalInvariant ((fam).iU I) ((fam).l I)
    hφ.1 ((fam).isUnipotentRadical I) ((fam).isCompatible I).levi _ _ _ _

variable (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ)
    {p : ℕ} [Fact p.Prime] (k : PadicField p) (j : Fin ((r + t + 1) + 2))
    {Idx : Type*} (s : Finset Idx) (w : Idx → ℂ) (u : Idx → AdelicGroupPoints F (groupScheme (Fin (r + t + 2)) (CommRingCat.of F)))

/-- The expected local scalar for a finite sum of translates on a two-block
inducing section along the right half of the spectral line. -/
def HasBlockSwapSectionHeckeScalar (φ : A → ℂ) : Prop :=
  ∃ R : ℝ, ∀ z : ℂ, R < z.re → ∀ g,
    finiteRightTranslateSum s w u ((hI₀).parameterTwist φ (z • blockSwapLineFamilyParameter F r t)) g =
      standardHeckeScalar k (twoBlockLineEigenvalues r t a q z) j *
        (hI₀).parameterTwist φ (z • blockSwapLineFamilyParameter F r t) g

set_option maxHeartbeats 1900000 in
/-- The translated periodization minus its proposed eigenvalue multiple is
the periodization of the Hecke difference profile. -/
theorem blockSwapProfilePeriodization_difference [Fintype (relativeWeylGroup (fam).i)]
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) (φ : A → ℂ)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I φ)
    (hsec : HasBlockSwapSectionHeckeScalar F r t a q k j s w u φ)
    (Λ₀ : Eigenvalues ((r + t + 1) + 1)) (f : S) (g : A) :
    blockSwapProfilePeriodization F r t φ (twoBlockProfileDifference r t a q k Λ₀ j f) g =
      finiteRightTranslateSum s w u (blockSwapProfilePeriodization F r t φ f) g -
      standardHeckeScalar k Λ₀ j * blockSwapProfilePeriodization F r t φ f g := by
  obtain ⟨R, hR⟩ := exists_blockSwapCompactHeightMajorant F r t hs φ hφ
  obtain ⟨R', hR'⟩ := hsec
  let σ : H := fun _ => max R R' + 1
  have hm := hR σ ((le_max_left R R').trans_lt (lt_add_one _))
  let z (x : H) := (σ 0 : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I
  have hz (x : H) : R' < (z x).re := by
    simpa [z] using (show R' < σ 0 from (le_max_right R R').trans_lt (lt_add_one _))
  have he := blockSwapProfilePeriodization_eq_packet F r t hm
  rw [he, funext (he f)]
  refine (hI₀).compactHeightWavePacket_difference φ E σ s w u hφ.2.1.1 hm
    (fun x => standardHeckeScalar k (twoBlockLineEigenvalues r t a q (z x)) j)
    (standardHeckeScalar k Λ₀ j) ?_ f _ ?_ g
  · intro x y
    rw [blockSwapLineCoordinates_vertical F r t]
    exact hR' _ (hz x) y
  · intro x
    rw [compactHeightSpectralCoefficient_one, compactHeightSpectralCoefficient_one]
    exact heightProfileEval_twoBlockProfileDifference r t a q k Λ₀ j f (z x)

end Langlands.Global.GeneralLinearResidual
