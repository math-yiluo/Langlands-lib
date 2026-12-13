import Langlands.Global.GeneralLinearResidualBlockSwapCompactPairing
import Langlands.Global.AdelicIntertwiningImaginaryLineBound
import Langlands.Global.AdelicIntertwiningInvertedRootReduction
import Langlands.Global.LocalWavePacketParabolicIsoTransport
import Langlands.Global.Factors.CuspidalPairSchemeAutomorphy
import Langlands.Global.Factors.CuspidalPairSquareIntegrableTwistProof

/-! # The imaginary boundary of the two-block Gram contour -/
noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p_blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K₀
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "M" => StandardParabolicFamily.M (family F N) J
local notation "Q₁" => NormOneRationalQuotient F M
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dK" => compactHaarProbability F G K₀
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N C))
local notation "O" => blockSwapIntertwiningOperatorOnLine F r t

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
attribute [local instance] squareTwistParabolicAffine squareTwistParabolicFiniteType
  squareTwistLeviAffine squareTwistLeviFiniteType

open AdelicBlockParabolic
open GeneralLinearStandardFamily (parabolicIso parabolicIso_hom_comp leviIso leviIso_hom_comp
  range_iU_comp_p_blockIndex isMaximalCompactSubgroup_levi_blockIndex relativeBlockParameter)

local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "w" => blockSwapPoint (F := F) (hab_blockSwap r t)
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "v" => blockSwapLineFamilyParameter F r t
local notation "res" => StandardParabolicFamily.normOneInducedRestriction (family F N) J (K := K₀)

private local instance : Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f

/-- The real character parameter for a point of height `y` on the imaginary axis. -/
def blockSwapLineImaginaryCoordinate (y : ℝ) : RealCharacterParameter F P :=
  y • relativeBlockParameter F B (firstBlock r t)

omit [NumberField F] in
theorem imaginaryParameter_blockSwapLineImaginaryCoordinate (z : ℂ) (hz : z.re = 0) :
    imaginaryParameter F P (blockSwapLineImaginaryCoordinate F r t z.im) = z • v := by
  rw [blockSwapLineImaginaryCoordinate, imaginaryParameter_eq_I_smul, map_smul,
    realToComplexParameter_relativeBlockParameter_firstBlock F r t,
    RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm Complex.I]
  have he := Complex.re_add_im z
  rw [hz, Complex.ofReal_zero, zero_add] at he
  exact congrArg (fun c : ℂ => c • v) he

set_option maxHeartbeats 1300000 in
theorem isTransverseRegularParameterLine_blockSwap [Fintype (relativeWeylGroup (fam).i)] :
    IsTransverseRegularParameterLine ((fam).rootPresentation I)
      ((fam).isCompatible I).splitComponent.isCentralSplitTorus.1.1
      (fam).maximalSplit.isSplitSubtorus.1 v := by
  refine ⟨?_, exists_isRegularParameter_blockSwapLineFamilyParameter F r t⟩
  intro β hβ hzero
  obtain ⟨σ, hσ⟩ := exists_isRegularParameter_blockSwapLineFamilyParameter F r t 0
  let z : ℂ := ↑(σ + 1)
  have hpos := hσ z (by simp [z]) β hβ
  let : ∀ L : StandardIndex F G (fam).i (fam).ν,
      Mono (CommGroupScheme.groupHom ((fam).f L)).hom.hom.left :=
    fun L => ((fam).rootPresentation L).mono_groupHom_f
  have hre := (fam).re_rootFunctional I β (z • v)
  rw [map_smul, hzero, smul_zero, Complex.zero_re] at hre
  exact (ne_of_lt hpos) hre

local notation "q" => blockParabolicHom (Fin N) 𝕜 (blockShapeWeight B)
local notation "u" => blockUnipotentInclusion F B
local notation "l" => blockLeviInclusion F B

omit [NumberField F] in
private theorem blockSwap_radical_eq :
    SubgroupFunctor.range ((fam).iU I ≫ (fam).p I) = SubgroupFunctor.range (u ≫ q) := by
  rw [range_iU_comp_p_blockIndex, blockUnipotentInclusion_comp,
    (isRepresentedBy_blockUnipotent (Fin N) 𝕜 _).2, blockUnipotent_blockShapeWeight]

omit [NumberField F] in
private theorem blockSwap_levi_eq : (leviIso F B).hom ≫ l = (fam).l I ≫ (parabolicIso F B).hom := by
  let e := q
  let : Mono e.hom.hom := Over.mono_of_mono_left _
  let : Mono e := (Grp.forget _).mono_of_mono_map (f := e) (by change Mono e.hom.hom; infer_instance)
  apply (cancel_mono e).mp
  simp only [e, Category.assoc, parabolicIso_hom_comp, leviIso_hom_comp]

section Source
variable [CompactSpace (AdeleQuotient F)] {T : Automorphic.CuspidalOperatorRealization F r}
  {T' : Automorphic.CuspidalOperatorRealization F t}

set_option maxHeartbeats 1600000 in
/-- A section of a cuspidal pair is automorphic for the standard family. -/
theorem isAutomorphicOn_blockSwapSchemeSection {φ : AdelicGL F N → ℂ}
    (hφ : IsSection T T' φ) {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) :
    (fam).IsAutomorphicOn hs Kinf std I (blockSwapSchemeSection F r t φ) := by
  have hL : SubgroupFunctor.range ((fam).l I ≫ (fam).p I) = SubgroupFunctor.range (l ≫ q) := by
    rw [← leviIso_hom_comp F B]
    exact le_antisymm (SubgroupFunctor.range_le_of_factor (leviIso F B).hom rfl)
      (SubgroupFunctor.range_le_of_factor (leviIso F B).inv (Iso.inv_hom_id_assoc _ _))
  unfold StandardParabolicFamily.IsAutomorphicOn
  rw [parabolicQuotientSubgroup_eq_of_range_eq (blockSwap_radical_eq F r t) hL]
  exact isAutomorphicFunctionOn_of_isSection hφ hs (adelicDifferentialCommutator_of_smooth F G hs)

set_option maxHeartbeats 2600000 in
/-- The source section on the standard family is an imaginary twist of a
square-integrable inducing section. -/
theorem exists_blockSwapSchemeSection_twist (hT : HasUnitaryCentralCharacter T)
    (hT' : HasUnitaryCentralCharacter T') {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) :
    ∃ (y : RealCharacterParameter F P) (ψ : A → ℂ),
      (∀ g, blockSwapSchemeSection F r t φ g = ψ g *
        (isIwasawaCompact_p_blockIndex F N B).heightPower (imaginaryParameter F P y) g) ∧
      IsSquareIntegrableInducedForm K₀ (isIwasawaCompact_p_blockIndex F N B).isCompact std hs
        (adelicDifferentialCommutator_of_smooth F G hs) ((fam).p I) ((fam).iU I) ((fam).l I) ψ := by
  obtain ⟨y, ψ, htw, hψ⟩ := cuspidalPairSquareIntegrableTwist F r t T T' hT hT' φ hφ
  refine ⟨realCharacterParameterPullback (parabolicIso F B).hom y, ψ, ?_, ?_⟩
  · intro g
    rw [← parameterRestrict_imaginaryParameter,
      (isIwasawaCompact_blockParabolic F B).heightPower_restrict_of_comp_eq
        (isIwasawaCompact_p_blockIndex F N B) _ (parabolicIso_hom_comp F B)]
    exact htw g
  · exact IsSquareIntegrableInducedForm.of_iso (parabolicIso F B) (parabolicIso_hom_comp F B)
      (leviIso F B) (blockSwap_levi_eq F r t) (isIwasawaCompact_p_blockIndex F N B).isCompact
      (blockSwap_radical_eq F r t) (hψ hs (adelicDifferentialCommutator_of_smooth F G hs))

end Source

local notation "leviMap" => AdelicGroupPoints.map F M G
  (StandardParabolicFamily.l (family F N) J ≫ StandardParabolicFamily.p (family F N) J)

set_option maxHeartbeats 2300000 in
/-- The target test has a square-integrable restriction, using cuspidality
on the Levi and the compact-slice estimate with weight zero. -/
theorem memLp_blockSwapTest_of_cuspidal [Fintype (relativeWeylGroup (fam).i)]
    {n d : ℕ} (rho : MatrixRepresentation G (Fin n)) (hn : 0 < n)
    (hs : SmoothOfRelativeDimension d (G).X.hom) (hρ : IsClosedSubgroup rho)
    {test : A → ℂ} (ht : (fam).IsAutomorphicOn hs Kinf rho J test)
    (hc : (fam).IsCuspidalAlong J test) : MemLp (res test) 2 ((dK).prod dM) := by
  let : IsFiniteMeasure dM :=
    connectedReductiveFiniteVolume F M ((fam).isCompatible J).levi.isConnectedReductive
  let hK := standardCompactPoints_isMaximalCompact F N
  have hSlice (k : K₀) := (fam).isLeviCuspForm_inducingCompactSlice J hK rho hs hρ ht hc k
  obtain ⟨S, _, hS⟩ := (fam).exists_uniformWeightedBound_of_cuspidalCompactSlices J hK
    (isMaximalCompactSubgroup_levi_blockIndex F N C) rho hn hs test ht hSlice 0
  let H (k : K₀) (m : normOneSubgroup F M) := test (leviMap m.val * k.val)
  let Γ := rationalNormOneSubgroup F M
  have hi (k : K₀) : ∀ b ∈ Γ, ∀ m, H k (b * m) = H k m := by
    intro b hb m
    obtain ⟨a, ha⟩ := hb
    have he : rational F M a = b.val := congrArg Subtype.val ha
    exact (hSlice k).1.1 b.val ⟨a, he⟩ m.val
  have hcont : Continuous (fun x : K₀ × Q₁ => H x.1 x.2.out) := by
    refine LeftCosetSpace.continuous_out_of_invariant Γ H ?_ hi
    exact ht.2.1.1.comp (((leviMap).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).mul (continuous_subtype_val.comp continuous_fst))
  have he : res test = fun x : K₀ × Q₁ => H x.1 x.2.out := by
    funext x
    simp only [H, map_comp_apply_of_hom, StandardParabolicFamily.normOneInducedRestriction]
  rw [he]
  refine MemLp.of_bound hcont.aestronglyMeasurable S (ae_of_all _ ?_)
  rintro ⟨k, x⟩
  obtain ⟨m, hm, hbound⟩ := hS x
  change ‖H k x.out‖ ≤ S
  rw [← hm, InducedInnerProductSesquilinear.out_mk_apply Γ (H k) (hi k)]
  simpa only [Real.rpow_zero, mul_one] using hbound k

set_option maxHeartbeats 3000000 in
/-- For a pair of cuspidal sections with unitary central characters on the
source blocks and a cuspidal target test, the compactly averaged block-swap
pairing has bounded holomorphic values along the imaginary axis. -/
theorem blockSwapCompactLeviPairingOnLine_hasBoundedImaginaryContinuation
    [CompactSpace (AdeleQuotient F)] [Fintype (relativeWeylGroup (fam).i)]
    {T : Automorphic.CuspidalOperatorRealization F r}
    {T' : Automorphic.CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    {test : A → ℂ} (ht : (fam).IsAutomorphicOn hs Kinf std J test)
    (hc : (fam).IsCuspidalAlong J test) :
    HasBoundedImaginaryContinuation (blockSwapCompactLeviPairingOnLine F r t φ test) := by
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  obtain ⟨c, ret, hw, hret, hop⟩ := exists_blockSwapIntertwiningOperatorOnLine_eq_family F r t
  obtain ⟨y, ψ, htw, hψ⟩ := exists_blockSwapSchemeSection_twist F r t hT hT' hφ hs
  have hb := (fam).hasBoundedImaginaryContinuation_inducingLeviPairingAt I J
    (isIwasawaCompact_p_blockIndex F N B) (isIwasawaCompact_p_blockIndex F N C)
    ret w c hret hw std hs (adelicDifferentialCommutator_of_smooth F G hs)
    (standardCompactPoints_isMaximalCompact F N) hρ hψ
    (isAutomorphicOn_blockSwapSchemeSection F r t hφ hs) y htw
    (memLp_blockSwapTest_of_cuspidal F r t std (by omega) hs hρ ht hc)
    v (isTransverseRegularParameterLine_blockSwap F r t)
    (fun z hz => ⟨_, imaginaryParameter_blockSwapLineImaginaryCoordinate F r t z hz⟩)
  simp only [hop] at hb
  exact hb

end Langlands.Global.GeneralLinearResidual
