import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCValueTensor
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitCompactTensor
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CompactProductCoefficientComparison

/-! # Lower coefficients of chart tensors of a continued compact c-value -/

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 400000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

universe u uV uG uI

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.WeakExpansion

open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar RationalPointFamily
open UnramifiedOperatorFamily

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : T.toGrp ⟶ G} {ν : cocharacterLattice T}

attribute [local instance] targetsAmbientAffine targetsLeviAffineHom targetsLeviAffine
  targetsLeviFiniteType

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I I' : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice T} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {ζ' : cocharacterLattice T} (hζ' : IsStandardCocharacter i ν (rootSet i ν I') ζ')

set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "M₀" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "ν₀" => fun a => (rationalNormCharacters M₀ a).toMul
set_option hygiene false in
local notation "νM" => leviRationalNormCharacters i ν I
set_option hygiene false in
local notation "eM" => leviRationalPointHomeomorph i ν I
set_option hygiene false in
local notation "Φ" => unramifiedCharactersHomeomorph eM ν₀
set_option hygiene false in
local notation "X" => unramifiedCharacters ν₀

local instance cValueCoefficientPointTopology : TopologicalSpace (rationalPoints M₀) :=
  rationalPointTopology F (M₀).X

variable (n : normalizerPoints i)
  (hn : conjugatedLevi i ν (rootSet i ν I) n ≤ standardLevi i ν (rootSet i ν I'))
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  (PM : LowerDensityPackage hG hi hν I I' hζ n hn π hRefl hCST)

set_option hygiene false in
local notation "K'" => lowerK hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "hK'" => lowerK_isCompact hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "hPK'" => lowerPackage_iwasawa hG hi hν I I' hζ n hn hRefl hCST π PM
set_option hygiene false in
local notation "D" => cDomain hG hi hν I I' hζ hζ' n hn K hK π.obj
set_option hygiene false in
local notation "Ω" => (Φ ⁻¹' interior D : Set X)
set_option hygiene false in
local notation "Ωᵛ" => (Inv.inv ⁻¹' Ω : Set X)
set_option hygiene false in
local notation "α₊" => outerCentralizer_pos hG hi hν I' hζ'
set_option hygiene false in
local notation "α₋" => outerCentralizer_neg hG hi hν I' hζ'
set_option hygiene false in
local notation "D₊" => cFactorConvergenceRegion hG hi hν I I' hζ n hn ζ' α₊ K hK π.obj
set_option hygiene false in
local notation "D₋" => cFactorConvergenceRegion hG hi hν I I' hζ n hn (-ζ') α₋ K hK π.obj.contragredient
set_option hygiene false in
local notation "source" => (cCompactSourceChart hG hi hν I K hK hPK π.obj).symm.toLinearMap
set_option hygiene false in
local notation "target" => cCompactTargetMap hG hi hν I I' hζ (ζ' := ζ') n hn K hK π.obj K' hK' hPK'
set_option hygiene false in
local notation "CE" => CExtensionAt hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM


attribute [local instance] DynamicInducedOrbit.dynamicInducedOrbitMeasurableSpace
  DynamicInducedOrbit.dynamicInducedOrbitBorelSpace
  DynamicInducedOrbit.dynamicInducedOrbitParabolicLocallyCompact

set_option hygiene false in
local notation "𝐋" => lowerAmbient i ν (rootSet i ν I')
set_option hygiene false in
local notation "χs" => lowerCocharacter i ν (rootSet i ν I') ζ n
set_option hygiene false in
local notation "eₛ" => lowerLeviConjugation i ν (rootSet i ν I) (rootSet i ν I') hG hi hν
  (rootSet_subset i ν I) ζ hζ n hn
set_option hygiene false in
local notation "Aₛ" => SmoothRep.pullback (eₛ).symm π.obj
set_option hygiene false in
local notation "dM" => isSemidirectDecomposition_standard hG hi hν (rootSet_subset i ν I)
set_option hygiene false in
local notation "dL" => decomposition χs
set_option hygiene false in
local notation "uL" => radical_isClosed χs
set_option hygiene false in
local notation "pL" => parabolic_isClosed χs
set_option hygiene false in
local notation "rL" => projection_continuous χs
set_option hygiene false in
local notation "cL" => DynamicInducedOrbit.leviNormCharacters_continuous χs
set_option hygiene false in
local notation "νL" => leviNormCharacters χs
set_option hygiene false in
local notation "σ" => lowerUnramifiedCharacterConjugation hG hi hν I I' hζ n hn
set_option hygiene false in
local notation "λγ" => ((RationalDynamicSource.gammaReal (CommGroupScheme.groupHom ζ' ≫ i) K hK : ℂ)⁻¹)
set_option hygiene false in
local notation "CS" => CompactInductionPicture dM K π.obj
set_option hygiene false in
local notation "CSᵛ" => CompactInductionPicture dM K π.obj.contragredient
set_option hygiene false in
local notation "CT" => CompactInductionPicture dL K' (Aₛ)
set_option hygiene false in
local notation "CTᵛ" => CompactInductionPicture dL K' (SmoothRep.pullback (eₛ).symm π.obj.contragredient)
set_option hygiene false in
local notation "dbase" => SmoothRep.equivOfIso (contragredientPullbackIso (eₛ).symm π.obj).symm
set_option hygiene false in
local notation "δ" => compactInductionPictureEquiv dL K' dbase
set_option hygiene false in
local notation "chartS" => cCompactSourceChart hG hi hν I K hK hPK π.obj
set_option hygiene false in
local notation "κT(" w ")" => unramifiedNormalizedInductionCompactEquiv dL K' uL pL hK' hPK' νL cL rL w (Aₛ)
set_option hygiene false in
local notation "κTᵛ(" w ")" => normalizedDualCompactEquiv νL dL K' uL pL hK' hPK' cL rL (Aₛ) w
set_option hygiene false in
local notation "Bₛ(" w ")" => (Aₛ).twist (w).val.toMonoidHom (unramifiedCharacter_isOpen_ker νL w)
set_option hygiene false in
local notation "lowerCoeff" => lowerCompactCoefficient hG hi hν I I' hζ n hn hRefl hCST π PM

include hG hi hν in
/-- The interior of the joint convergence domain lies in the positive convergence region. -/
theorem cValueCoefficient_subset_pos : Ω ⊆ D₊ :=
  fun _ hx => (interior_subset hx).1

/-- The inverse of the interior of the joint convergence domain lies in the negative
convergence region. -/
theorem cValueCoefficient_subset_neg : Ωᵛ ⊆ D₋ := by
  intro x hx
  have h := cFactorDualConvergence hG hi hν I I' hζ hζ' n hn K hK π.obj
    x⁻¹ (interior_subset hx)
  simpa only [inv_inv] using h

set_option hygiene false in
local notation "chartT" => normalizedCompactProductChart νL dL K' uL pL hK' hPK' cL rL (Aₛ)
set_option hygiene false in
local notation "z₁(" z ")" => (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "hM'" => lowerAmbient_isConnectedReductive hG hi hν I'

/-- **The lower coefficient of a c-value on a chart tensor.** Let `C` be a regular extension at a
unitary character `z` whose value is `target ∘ (P ⊗ Q) ∘ source` for two linear maps `P` and `Q`
between the compact pictures. Then the lower coefficient at `m` of the value of `C` on the source
chart of `a ⊗ b` is the inverse source gamma times the compact integral over `K'` of the pairing
of the extended lower dual section of `δ (Q b)` at `k` with the extended lower section of `P a`
at `k m`. -/
def CValueChartCoefficientStatement : Prop :=
  ∀ (z : unitaryUnramifiedCharacters νM) (C : CE z) (P : CS →ₗ[ℂ] CT) (Q : CSᵛ →ₗ[ℂ] CTᵛ),
    C.value = target ∘ₗ TensorProduct.map P Q ∘ₗ source →
    ∀ (a : CS) (b : CSᵛ) (m : RationalPoint F 𝐋.X),
    lowerCoeff z (C.value (chartS (a ⊗ₜ[ℂ] b))) m =
      λγ * ∫ k : K', smoothDualPairing (Bₛ(σ z₁(z))).representation
        (Induction.eval (parabolic χs)
          (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient)
          ((κTᵛ(σ z₁(z))).symm (δ (Q b))) k)
        (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z))))
          ((κT(σ z₁(z))).symm (P a))
          ((k : RationalPoint F 𝐋.X) * m))
        ∂CompactInduction.measure K' hK'

/-- A linear map into locally constant functions commutes with scalars pointwise. -/
theorem linearMap_locallyConstant_smul_apply {E Y : Type*} [AddCommGroup E] [Module ℂ E]
    [TopologicalSpace Y] (f : E →ₗ[ℂ] LocallyConstant Y ℂ) (c : ℂ) (t : E) (y : Y) :
    f (c • t) y = c * f t y := by
  rw [map_smul, LocallyConstant.smul_apply, smul_eq_mul]

/-- If the value of a regular extension is `target ∘ (P ⊗ Q) ∘ source`, its value on the source
chart of a pure tensor is the target map of the tensor of the images. -/
theorem cValue_chartS_tmul (z : unitaryUnramifiedCharacters νM) (C : CE z)
    (P : CS →ₗ[ℂ] CT) (Q : CSᵛ →ₗ[ℂ] CTᵛ)
    (hC : C.value = target ∘ₗ TensorProduct.map P Q ∘ₗ source) (a : CS) (b : CSᵛ) :
    C.value (chartS (a ⊗ₜ[ℂ] b)) = target (P a ⊗ₜ[ℂ] Q b) := by
  have h := LinearMap.congr_fun hC (chartS (a ⊗ₜ[ℂ] b))
  refine h.trans ((LinearMap.comp_apply _ _ _).trans
    (congrArg target ((LinearMap.comp_apply _ _ _).trans ?_)))
  refine (congrArg (TensorProduct.map P Q) ((chartS).symm_apply_apply (a ⊗ₜ[ℂ] b))).trans ?_
  exact TensorProduct.map_tmul _ _ _ _

/-- Proof of `CValueChartCoefficientStatement`. -/
theorem cValueChartCoefficient :
    CValueChartCoefficientStatement hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM := by
  intro z C P Q hC a b m
  have hA : (Bₛ(σ z₁(z))).IsAdmissible :=
    (SmoothRep.isAdmissible_twist_iff _ _ _).mpr
      ((lowerRepresentation hG hi hν I I' hζ n hn π).property.2)
  have h₃ := coefficientMap_comp_compactProductChart νL dL K' uL pL hK' hPK' cL rL
    (fun g => RationalPointFamily.rationalReductiveUnimodularity F 𝐋 hM' standardCocharacter g)
    (DynamicInducedOrbit.parabolic_modularCharacter_eq hM' χs) (Aₛ) (σ z₁(z)) 1 hA
    (P a) (δ (Q b)) m
  refine (congrArg (fun t => lowerCoeff z t m)
    ((cValue_chartS_tmul hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM z C P Q hC
      a b).trans
    (cCompactTargetMap_tmul hG hi hν I I' hζ (ζ' := ζ') n hn K hK π.obj K' hK' hPK'
      (P a) (Q b)))).trans ?_
  refine (linearMap_locallyConstant_smul_apply (lowerCoeff z) _ _ m).trans ?_
  refine congrArg (fun t : ℂ => λγ * t) ?_
  unfold lowerCompactCoefficient
  with_reducible_and_instances exact h₃

end Langlands.HarishChandraSchwartz.WeakExpansion
