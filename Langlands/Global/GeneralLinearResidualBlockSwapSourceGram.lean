import Langlands.Global.GeneralLinearResidualBlockSwapGramScale
import Langlands.Global.GeneralLinearStandardFamilyCompact

/-! # The unshifted Gram expansion for a two-block packet paired with itself -/

noncomputable section

open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate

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
variable (shape : Langlands.GeneralLinear.BlockShape (r + t + 2))
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N shape
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "Q" => StandardParabolicFamily.P (family F N) J

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N B))
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "E" => blockSwapLineCoordinates F r t
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B

open GeneralLinearStandardFamily (isMaximalCompactSubgroup_levi relativeSimpleRootsEquivFinOne)

/-- The diagonal packet product on norm-one quotient representatives. -/
def blockSwapSourceGram (φ : A → ℂ) (σ : H) (f : V[1] → ℂ) (q : NormOneRationalQuotient F G) : ℂ :=
  let U := blockSwapSourcePacket F r t hI₀ φ σ f q
  U * conj U

/-- An unshifted Weyl summand with the target shape given separately so
that the indexing data can be transported across an equality of shapes. -/
def blockSwapSourceGramTerm
    (n : normalizerPoints (fam).i) (c : (fam).M J ⟶ (fam).M I) (ret : Q ⟶ (fam).M J)
    (φ : A → ℂ) (σ : H) (roots : Fin 1 ≃ (fam).relativeSimpleRoots J) (cJ : ℂ)
    (source target : V[1] → ℂ) (k : K) (x : H) : ℂ :=
  let param := realToComplexParameter P (E σ) + imaginaryParameter F P (((2 * Real.pi) • E) x)
  let op := (hI₀).intertwiningOperator (isIwasawaCompact_p_blockIndex F N shape)
    ((fam).iU I) ((fam).l I) ((fam).iU J) c ret n.val φ param
  conj (compactHeightSpectralCoefficient source σ x) *
    ((cJ * compactHeightLaplace target (fun j => -conj (complexParameterPairing F Q
      (weylParameter ((fam).l I) c ret param) ((fam).relativeCoroot J (roots j))))) *
      conj ((fam).inducingLeviPairingAt J op φ k.val))

set_option maxHeartbeats 2100000 in
set_option maxRecDepth 4096 in
/-- Both packets use the same section, shift and profile. A single scale
accounts for the target coordinate in every Weyl summand. -/
theorem exists_blockSwapSourceGram [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)] (hC : shape = B)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) (φ : A → ℂ)
    (hφ : (fam).IsAutomorphicOn hs Kinf std I φ)
    (hc : (fam).IsCuspidalAlong I φ)
    (hsp : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) φ)
    (roots : Fin 1 ≃ (fam).relativeSimpleRoots J) :
    ∃ (b : ℕ) (e : Fin b ≃ (fam).LeviMatchingWeylIndex I J)
      (n : Fin b → normalizerPoints (fam).i) (c : Fin b → ((fam).M J ⟶ (fam).M I))
      (ret : Fin b → (Q ⟶ (fam).M J)) (a R : ℝ) (cJ : ℝ≥0),
      a ≠ 0 ∧ 0 < cJ ∧
      (∀ w, (e w).val = (QuotientGroup.mk (n w) : relativeWeylGroup (fam).i)) ∧
      (∀ w, IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) (n w).val (c w)) ∧
      (∀ w, (fam).l J ≫ ret w = 𝟙 ((fam).M J)) ∧
      ∀ σ : H, R < σ 0 → ∀ f : smoothHeightProfiles,
        Integrable (blockSwapSourceGram F r t φ σ f.val) dG ∧
        (∫ q, blockSwapSourceGram F r t φ σ f.val q ∂dG) =
          ∫ k, ∑ w, ∫ x, blockSwapSourceGramTerm F r t shape (n w) (c w) (ret w) φ σ roots
            (cJ : ℂ) f.val (rescaleHeightProfile a f.val) k x ∂volume ∂dK := by
  subst shape
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let : ∀ L, Mono (CommGroupScheme.groupHom ((fam).f L)).hom.hom.left :=
    fun L => ((fam).rootPresentation L).mono_groupHom_f
  obtain ⟨eJ, xJ, b, n, c, ret, RI, RJ, cJ, hrel, hdual, ⟨e, hn⟩, hw, hr, hcJ, hgram⟩ :=
    (fam).exists_integral_compactHeightWavePacketGram_coordinates I I
      (isIwasawaCompact_p F N (fam).bot) (standardCompactPoints_isMaximalCompact F N)
      (isMaximalCompactSubgroup_levi F N) std (by omega) hs hρ φ φ hφ hφ hc hc hsp hsp E roots
  have hb := exists_relativeParabolicSplitPoint_characterLog_ne_zero F (fam) I eJ xJ xJ.surjective hdual
  have he := (fam).exists_eq_of_relativeSplitDual I roots eJ xJ xJ.surjective hrel hdual
    (E 1) (blockSwapLineCoordinates_mem_relative F r t 1)
  obtain ⟨a, ha, heq, hpack⟩ := exists_blockSwapSourcePacket_chart F r t eJ hb he hI₀ φ
  obtain ⟨rI, hi⟩ := exists_isRegularParameter_blockSwapLineFamilyParameter F r t RI
  obtain ⟨rJ, hj⟩ := exists_isRegularParameter_blockSwapLineFamilyParameter F r t RJ
  refine ⟨b, e, n, c, ret, a, max rI rJ, cJ, ha, hcJ, hn, hw, hr, ?_⟩
  intro σ hσ f
  obtain ⟨hiσ, hjσ⟩ := max_lt_iff.mp hσ
  have hregI := hi (σ 0 : ℂ) (by simpa using hiσ)
  have hregJ := hj (σ 0 : ℂ) (by simpa using hjσ)
  have hv : realToComplexParameter P (E σ) = (σ 0 : ℂ) • blockSwapLineFamilyParameter F r t := by
    simpa using blockSwapLineCoordinates_vertical F r t σ 0
  rw [← hv] at hregI hregJ
  have ht : E σ = eJ (a • σ) := by rw [heq, LinearMap.smul_apply, map_smul]
  rw [ht] at hregJ
  have hm := hgram σ (a • σ) hregI hregJ f.property.1 f.property.2
    (contDiff_rescaleHeightProfile a f.property.1) (hasCompactSupport_rescaleHeightProfile ha f.property.2)
  have hprod : (fun q : NormOneRationalQuotient F G =>
      (hI₀).compactHeightWavePacket φ eJ (a • σ) (rescaleHeightProfile a f.val) q.out.val *
        conj ((hI₀).compactHeightWavePacket φ E σ f.val q.out.val)) =
      blockSwapSourceGram F r t φ σ f.val := by
    funext q
    rw [hpack]
    rfl
  rw [← hprod]
  exact hm

end Langlands.Global.GeneralLinearResidual
