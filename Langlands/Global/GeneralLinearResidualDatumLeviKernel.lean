import Langlands.Global.GeneralLinearResidualDatumLeviSlice
import Langlands.Global.GeneralLinearResidualDatumPermutationConvergence
import Langlands.Global.AdelicIntertwiningLeviKernel
import Langlands.Global.AdelicIntertwiningLeviHaarBalance

/-! # Compact coefficient tests for normalized permutation operators -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.GeneralLinear (BlockShape permutationInversions mem_permutationInversions_iff
  permutationInversions_adjacentSwap)
open GeneralLinearStandardFamily StandardParabolicFamily
open AdelicBlockEisensteinGeometry
open Langlands.Automorphic.GroupSchemeFunctions

section Permutation
variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _
private local instance : ∀ I, Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  fun I => ((fam).rootPresentation I).mono_groupHom_f
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
local notation "Ad" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F n
local notation "ρ" => MatrixRepresentation.standard (Fin n) 𝕜

variable (w : Equiv.Perm (Fin B.length))
local notation "T" => B.permute w.symm
local notation "I'" => blockIndex F n T
local notation "u₀" => StandardParabolicFamily.iU (fam) J
local notation "p₀" => StandardParabolicFamily.p (fam) J
local notation "v₀" => StandardParabolicFamily.iU (fam) I'
local notation "q₀" => StandardParabolicFamily.p (fam) I'
local notation "w₀" => Subtype.val (datumBlockNormalizer B F w.symm)
local notation "wₐ" => innerAdelicPoint F G w₀
local notation "Γ" => intertwiningRationalSubgroup F p₀ u₀ (v₀ ≫ q₀) wₐ
local notation "μ" => intertwiningMeasure F p₀ u₀ (v₀ ≫ q₀) wₐ
local notation "M₁" => StandardParabolicFamily.M (fam) I'
local notation "M₀" => StandardParabolicFamily.M (fam) J
local notation "hK" => isIwasawaCompact_p F n J
local notation "hK'" => isIwasawaCompact_p F n I'
open MeasureTheory _root_.Topology Automorphic Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre)
attribute [local instance] blockCompactMeasurableSpace blockCompactBorelSpace
  blockCompactSecondCountable levelGroup levelMeasurable levelBorel
private local instance : IsClosedImmersion (v₀ ≫ q₀).hom.hom.left := (fam).closedU I'

/-- A majorant on the rational quotient uniform for right arguments in each compact set. -/
def datumPermutationDominated (φ : Ad → ℂ) (s : Fin B.length → ℂ) : Prop :=
  ∀ C : Set Ad, IsCompact C → ∃ b : LeftCosetSpace Γ → ℝ, Integrable b μ ∧
    ∀ x g, g ∈ C → ‖(hK).intertwiningIntegrand u₀ (v₀ ≫ q₀) w₀ φ (datumBlockParameter F B s) g x‖ ≤ b x

/-- On sufficiently regular parameters one can take a singleton spectral compact
set in the uniform convergence theorem. -/
theorem exists_datumPermutationDominated {φ : Ad → ℂ} (hφ : φ ∈ datumAutomorphicSpace F B) :
    ∃ R : ℝ, ∀ s, ((fam).rootPresentation J).IsRegularParameter
      ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1 (fam).maximalSplit.isSplitSubtorus.1
      R (datumBlockParameter F B s) → datumPermutationDominated F B w φ s := by
  let hs := (isConnectedReductive_generalLinear F (Fin n)).smoothDimension_spec
  have hρ : IsClosedSubgroup ρ := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let hA := ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
  let hT := (fam).maximalSplit.isSplitSubtorus.1
  obtain ⟨R, hR⟩ := intertwiningAbsoluteConvergence F G ((fam).P J) M₀ ((fam).U J) ((fam).P I') M₁
    ((fam).U I') ((fam).A J) p₀ u₀ ((fam).l J) ((fam).a J) ((fam).rootPresentation J) hA hT
    q₀ v₀ ((fam).l I') w₀ (datumBlockConjugation F B w) (fam).connectedReductive
    ((fam).isUnipotentRadical J) ((fam).isCompatible I').parabolic ((fam).isUnipotentRadical I')
    ((fam).isCompatible I').levi ((fam).isIso_subgroupMultiplication_levi_radical I')
    (datumBlockConjugation_spec F B w) K₀ hK ρ hs (adelicDifferentialCommutator_of_smooth F G hs)
    φ (standardCompactPoints_isMaximalCompact F n) hρ hφ
  obtain ⟨m, ⟨e⟩⟩ := exists_complexParameterEquiv (fam).connectedReductive ((fam).isCompatible J).parabolic
  refine ⟨R, fun s hreg C hC => ?_⟩
  let t := e.symm (datumBlockParameter F B s)
  obtain ⟨b, hb, hbd⟩ := hR C hC m e {t} isCompact_singleton (by
    rintro z (rfl : z = t)
    simpa only [t, LinearEquiv.apply_symm_apply] using hreg)
  exact ⟨b, hb, fun x g hg => by
    simpa only [t, LinearEquiv.apply_symm_apply] using hbd x g hg t (Set.mem_singleton _)⟩

variable [CompactSpace (AdeleQuotient F)] {r : ℕ}

/-- A continuous one-block family of Levi points transports the translated
coefficient condition on the input to compact tests on the output. -/
theorem datumPermutationOperator_hasCoefficientTests
    {S : CuspidalOperatorRealization F r} (hS : IsTrivialOnSplitCentre S)
    {φ : Ad → ℂ} (hφ : φ ∈ datumAutomorphicSpace F B)
    {s : Fin B.length → ℂ} (hdom : datumPermutationDominated F B w φ s)
    (g : Ad) (j : AdelicGL F (r + 1) → AdelicGroupPoints F M₁) (hj : Continuous j)
    (hcoeff : ∀ y : Ad, (fun z => datumLeviSlice F B φ y
      (AdelicGroupPoints.map F M₁ M₀ (datumBlockConjugation F B w) (j z))) ∈
        translatedCoefficientSpan S) :
    HasCoefficientTests S (fun z => datumLeviSlice F T (datumPermutationOperator F B w φ s) g (j z)) := by
  let hU := (fam).isUnipotentRadical J
  let hV := (fam).isUnipotentRadical I'
  let : Smooth ((fam).U I').X.hom := hV.1.smooth
  let : LocallyOfFiniteType ((fam).U I').X.hom := inferInstance
  let : IsAffineHom ((fam).U I').X.hom := isAffineHom_of_isAffine _
  let hi := hU.1.isClosedSubgroup.comp ((fam).isCompatible J).parabolic.isClosedSubgroup
  let hw := datumBlockConjugation_spec F B w
  have hbal := intertwiningLeviHaarBalance_of_parabolics (fam).connectedReductive
    ((fam).isCompatible J).parabolic hU ((fam).isCompatible J).levi
    ((fam).isCompatible I').parabolic hV ((fam).isCompatible I').levi hw
  have hrad : IsLeftInvariantUnder F G (parabolicUnipotentImage F p₀ u₀) φ :=
    fun y hy => hφ.1 y (Subgroup.mem_sup_left hy)
  let lam := datumBlockParameter F B s
  let c := datumBlockConjugation F B w
  let a := (hK').heightPower (-weylParameter ((fam).l J) c (datumBlockRetraction F T) lam) g
  let u (x : LeftCosetSpace Γ) (z : AdelicGL F (r + 1)) :=
    (hK).intertwiningLeviKernel u₀ v₀ w₀ ((fam).l J) c φ lam g (j z) x
  have he : (fun z => datumLeviSlice F T (datumPermutationOperator F B w φ s) g (j z)) =
      a • (fun z => ∫ x, u x z ∂μ) := by
    funext z
    exact (hK).intertwiningOperator_normalized_levi u₀ v₀ hw hU.1.isNormal hV.1.isNormal hi
      hV.1.isUnipotent hK' (datumBlockRetraction_spec F T) hV.1.smooth hV.1.connectedSpace
      hU.1.isUnipotent hφ.2.1.1 hrad (j z) lam g (hbal (j z))
  rw [he]
  let : IsLocallyFiniteMeasure μ := isLocallyFiniteMeasure_intertwiningMeasure p₀ u₀ (v₀ ≫ q₀) w₀
    hV.1.smooth hV.1.connectedSpace hV.1.isUnipotent
  let V := AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (v₀ ≫ q₀))
  let : PolishSpace V := (AdelicSubgroupPoints.isClosed_adelicPoints_range F G (v₀ ≫ q₀)).polishSpace
  let : SecondCountableTopology (LeftCosetSpace Γ) :=
    (LeftCosetSpace.isOpenQuotientMap_mk Γ).secondCountableTopology
  refine HasCoefficientTests.smul a (HasCoefficientTests.integral hS μ u ?_ ?_)
  · intro x
    let y := wₐ⁻¹ * (x.out : V).val * g
    have ht : u x = (hK).heightPower lam y • (fun z => datumLeviSlice F B φ y
        (AdelicGroupPoints.map F M₁ M₀ c (j z))) := by
      funext z
      exact mul_comm _ _
    rw [ht]
    exact Submodule.smul_mem _ _ (hcoeff y)
  · intro L _ β _ b
    let ν := (Langlands.Analysis.compactProbabilityHaar L).prod
      (Langlands.Analysis.compactProbabilityHaar (standardInfiniteCompact F (r + 1)))
    have : IsProbabilityMeasure ν := by unfold ν; infer_instance
    have : IsFiniteMeasure ν := inferInstance
    have : IsLocallyFiniteMeasure ν := IsFiniteMeasure.toIsLocallyFiniteMeasure ν
    exact (hK).intertwiningLeviKernelCompactTests_explicit u₀ v₀ w₀ hw hU hV hi φ lam
      hφ.2.1.1 hrad hbal hdom (↥L × ↥(standardInfiniteCompact F (r + 1))) ν
      (fun l => j (b * levelCompactPoint L l))
      (hj.comp (continuous_const.mul (continuous_levelCompactPoint L))) g (fun l => β l.2)
      (β.continuous.comp continuous_snd) (HasCompactSupport.of_compactSpace _)

end Permutation
end Langlands.Global.GeneralLinearResidual
