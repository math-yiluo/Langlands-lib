import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionCValueTensor
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitCompactTensor
import Langlands.Representation.Plancherel.CompactProductChartCoefficient

/-! # Lower coefficients of a continued compact c-value -/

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

namespace Langlands.Plancherel

section ComposedChartCoefficient

open Induction

variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {P M U : Subgroup G} {I : Type uI} (ν : I → (M →* ℝ≥0ˣ))
  (h : IsSemidirectDecomposition P M U) (K : OpenSubgroup G)
  (hU : IsClosed (U : Set G)) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  (hν : ∀ i, Continuous (ν i)) (hr : Continuous h.projection)
  [LocallyCompactSpace P]
  (hG : ∀ g : G, Measure.modularCharacter g = 1)
  (hδ : ∀ q : P, Measure.modularCharacter q =
    (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0))
  (A : SmoothRep.{0, uG, uV} ℂ M)

/-- `coefficientMap_compactProductChart` for the coefficient map composed with the inverse
compact picture, as a single linear map applied to the chart of `a ⊗ b`. -/
theorem coefficientMap_comp_compactProductChart (z w : unramifiedCharacters ν)
    (hA : (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)).IsAdmissible)
    (a : CompactInductionPicture h K A) (b : CompactInductionPicture h K A.contragredient)
    (x : G) :
    (CompactInduction.coefficientMap h hU
        (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)) K hK hP hr
        (compactFactorization_mem K hPK) hG hδ hA ∘ₗ
      (productInducedCompactEquiv ν h K hP hK hν hr hU hPK z A).symm.toLinearEquiv.toLinearMap)
        (normalizedCompactProductChart ν h K hU hP hK hPK hν hr A w (a ⊗ₜ[ℂ] b)) x =
      ∫ k : K, smoothDualPairing
          (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)).representation
        (Induction.eval P (inducingRepresentation h hU
            (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)).contragredient)
          ((normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A z).symm b) k)
        (Induction.eval P (inducingRepresentation h hU
            (A.twist z.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)))
          ((unramifiedNormalizedInductionCompactEquiv h K hU hP hK hPK ν hν hr z A).symm a)
          ((k : G) * x))
        ∂CompactInduction.measure K hK :=
  coefficientMap_compactProductChart ν h K hU hP hK hPK hν hr hG hδ A z w hA a b x

local notation "Bz(" z ")" => A.twist (z).val.toMonoidHom (unramifiedCharacter_isOpen_ker ν z)
local notation "κc(" z ")" => unramifiedNormalizedInductionCompactEquiv h K hU hP hK hPK ν hν hr z A
local notation "κcᵛ(" z ")" => normalizedDualCompactEquiv ν h K hU hP hK hPK hν hr A z
local notation "κc₂(" z ")" => productInducedCompactEquiv ν h K hP hK hν hr hU hPK z A
local notation "chartc" => normalizedCompactProductChart ν h K hU hP hK hPK hν hr A
local notation "Ec(" z "," hA ")" => CompactInduction.integralDualEquiv h hU hP hr K hK
  (compactFactorization_mem K hPK) hG hδ (Bz(z)) hA

/-- The compact picture of the product-induced function whose coefficient tensor is `v ⊗ ℓ` is
the fixed compact product chart of the compact pictures of `v` and of the integral dual of `ℓ`.
The chart may be taken at any parameter `w`. -/
theorem productInducedCompactEquiv_coefficientTensorEquiv_symm_tmul
    (z w : unramifiedCharacters ν) (hA : (Bz(z)).IsAdmissible)
    (v : (normalizedInductionFunctor h hU).obj (Bz(z)))
    (ℓ : SmoothDual ((normalizedInductionFunctor h hU).obj (Bz(z))).representation) :
    κc₂(z) ((CompactInduction.coefficientTensorEquiv h hU (Bz(z)) K hK hP hr
        (compactFactorization_mem K hPK) hG hδ hA).symm (v ⊗ₜ[ℂ] ℓ)) =
      chartc w (κc(z) v ⊗ₜ[ℂ] κcᵛ(z) (Ec(z, hA) ℓ)) := by
  let : CompactSpace (Induction.LeftQuotient P) :=
    compactSpace_leftQuotient_of_compact_representatives P hK (compactFactorization_mem K hPK)
  have h₁ : (CompactInduction.coefficientTensorEquiv h hU (Bz(z)) K hK hP hr
      (compactFactorization_mem K hPK) hG hδ hA).symm (v ⊗ₜ[ℂ] ℓ) =
      normalizedProductInductionTensorEquiv h h hU hU (Bz(z)) (Bz(z)).contragredient
        (v ⊗ₜ[ℂ] Ec(z, hA) ℓ) := rfl
  have h₂ : chartc z (κc(z) v ⊗ₜ[ℂ] κcᵛ(z) (Ec(z, hA) ℓ)) =
      κc₂(z) (normalizedProductInductionTensorEquiv h h hU hU (Bz(z)) (Bz(z)).contragredient
        ((κc(z)).toLinearEquiv.symm (κc(z) v) ⊗ₜ[ℂ]
          (κcᵛ(z)).symm (κcᵛ(z) (Ec(z, hA) ℓ)))) := rfl
  have hv : (κc(z)).toLinearEquiv.symm (κc(z) v) = v := (κc(z)).toLinearEquiv.symm_apply_apply v
  have hℓ : (κcᵛ(z)).symm (κcᵛ(z) (Ec(z, hA) ℓ)) = Ec(z, hA) ℓ :=
    (κcᵛ(z)).symm_apply_apply _
  refine (congrArg (κc₂(z)) h₁).trans ?_
  refine (congrArg (fun t => κc₂(z) (normalizedProductInductionTensorEquiv h h hU hU (Bz(z))
    (Bz(z)).contragredient t)) (congrArg₂ (fun x y => x ⊗ₜ[ℂ] y) hv hℓ)).symm.trans ?_
  exact h₂.symm.trans
    (LinearEquiv.congr_fun (normalizedCompactProductChart_eq ν h K hU hP hK hPK hν hr A z w) _)

end ComposedChartCoefficient

end Langlands.Plancherel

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
local notation "F₊" => cFactorOnCompact hG hi hν I I' hζ n hn ζ' α₊ K hK hPK hCST π.obj K' hK' hPK'
set_option hygiene false in
local notation "F₋" => cFactorOnCompact hG hi hν I I' hζ n hn (-ζ') α₋ K hK hPK hCST π.obj.contragredient K' hK' hPK'
set_option hygiene false in
local notation "source" => (cCompactSourceChart hG hi hν I K hK hPK π.obj).symm.toLinearMap
set_option hygiene false in
local notation "target" => cCompactTargetMap hG hi hν I I' hζ (ζ' := ζ') n hn K hK π.obj K' hK' hPK'
set_option hygiene false in
local notation "CF" => lowerCompactCFamily hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM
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
local notation "uM" => isClosed_standardUnipotentPoints i ν (rootSet i ν I)
set_option hygiene false in
local notation "pM" => isClosed_standardParabolicPoints_rootSet hG hi hν I
set_option hygiene false in
local notation "fM" => factorization_subtype (exists_standardParabolicPoints_rootSet_mul hG hi hν I hPK)
set_option hygiene false in
local notation "rM" => continuous_projection_standard hG hi hν (rootSet_subset i ν I) _
set_option hygiene false in
local notation "cM" => continuous_leviRationalNormCharacters i ν I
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

variable (p : RationalOperatorContinuationData Ω
    (fun z : Ω => F₊ ⟨z.val, cValueCoefficient_subset_pos hG hi hν I I' hζ hζ' n hn K hK π
      z.property⟩))
  (q : RationalOperatorContinuationData Ωᵛ
    (fun z : Ωᵛ => F₋ ⟨z.val, cValueCoefficient_subset_neg hG hi hν I I' hζ hζ' n hn K hK π
      z.property⟩))

set_option hygiene false in
local notation "chartT" => normalizedCompactProductChart νL dL K' uL pL hK' hPK' cL rL (Aₛ)
set_option hygiene false in
local notation "z₁(" z ")" => (⟨(z).val, (z).property.1⟩ : unramifiedCharacters νM)
set_option hygiene false in
local notation "xz(" z ")" => (Φ).symm z₁(z)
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

set_option maxHeartbeats 400000 in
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

set_option maxHeartbeats 3000000 in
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
  -- The lower coefficient is by definition the composed coefficient map of `h₃`.
  have e₃ : lowerCoeff z _ m = _ := h₃
  refine (congrArg (fun t => lowerCoeff z t m)
    ((cValue_chartS_tmul hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM z C P Q hC
      a b).trans
    (cCompactTargetMap_tmul hG hi hν I I' hζ (ζ' := ζ') n hn K hK π.obj K' hK' hPK'
      (P a) (Q b)))).trans ?_
  refine (linearMap_locallyConstant_smul_apply (lowerCoeff z) _ _ m).trans ?_
  exact congrArg (fun t => λγ * t) e₃

set_option hygiene false in
local notation "twistRep" χ => unitaryOrbitTwistRepresentative νM π χ
set_option hygiene false in
local notation "induced" χ => (normalizedInductionFunctor dM uM).obj (twistRep χ).val.obj
set_option hygiene false in
local notation "compactTensor" χ => rationalCompactCoefficientTensorEquiv hG hi hν I hK hPK π χ
set_option hygiene false in
local notation "zι(" z ")" => unitaryUnramifiedInclusion νM z
set_option hygiene false in
local notation "κS(" w ")" => unramifiedNormalizedInductionCompactEquiv dM K uM pM hK fM νM cM rM w π.obj
set_option hygiene false in
local notation "κSᵛ(" w ")" => normalizedDualCompactEquiv νM dM K uM pM hK fM cM rM π.obj w
set_option hygiene false in
local notation "hGM" => fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG
  standardCocharacter g
set_option hygiene false in
local notation "hδM" => modularCharacter_standardParabolicPoints hG hi hν I rfl (rootSet_subset i ν I)
set_option hygiene false in
local notation "Eᵢ(" z ")" => CompactInduction.integralDualEquiv dM uM pM rM K hK
  (compactFactorization_mem K fM) hGM hδM (twistRep z).val.obj (twistRep z).val.property.2

set_option maxHeartbeats 1600000 in
/-- The inverse of the compact coefficient tensor equivalence sends `v ⊗ ℓ` to the source chart
of the compact pictures of `v` and of the integral dual of `ℓ`. -/
theorem compactTensor_symm_tmul (z : unitaryUnramifiedCharacters νM) (v : induced z)
    (ℓ : SmoothDual (induced z).representation) :
    haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
    (compactTensor z).symm (v ⊗ₜ[ℂ] ℓ) = chartS (κS(zι(z)) v ⊗ₜ[ℂ] κSᵛ(zι(z)) (Eᵢ(z) ℓ)) := by
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  exact productInducedCompactEquiv_coefficientTensorEquiv_symm_tmul νM dM K uM pM hK fM cM rM
    hGM hδM π.obj (zι(z)) 1 (twistRep z).val.property.2 v ℓ

/-- **The lower coefficient of a c-value on a coefficient tensor.** Let `C` be a regular extension
at a unitary character `z` whose value is `target ∘ (P ⊗ Q) ∘ source`. Then the lower coefficient
at `m` of the value of `C` on the compact picture of `v ⊗ ℓ` is the inverse source gamma times the
compact integral over `K'` of the pairing of the extended lower dual section of `δ (Q b)` at `k`
with the extended lower section of `P a` at `k m`, where `a` is the compact picture of `v` and `b`
is the compact picture of the integral dual of `ℓ`. -/
def CValueTensorCoefficientStatement : Prop :=
  haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  ∀ (z : unitaryUnramifiedCharacters νM) (C : CE z) (P : CS →ₗ[ℂ] CT) (Q : CSᵛ →ₗ[ℂ] CTᵛ),
    C.value = target ∘ₗ TensorProduct.map P Q ∘ₗ source →
    ∀ (v : induced z) (ℓ : SmoothDual (induced z).representation) (m : RationalPoint F 𝐋.X),
    lowerCoeff z (C.value ((compactTensor z).symm (v ⊗ₜ[ℂ] ℓ))) m =
      λγ * ∫ k : K', smoothDualPairing (Bₛ(σ z₁(z))).representation
        (Induction.eval (parabolic χs)
          (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient)
          ((κTᵛ(σ z₁(z))).symm (δ (Q (κSᵛ(zι(z)) (Eᵢ(z) ℓ))))) k)
        (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z))))
          ((κT(σ z₁(z))).symm (P (κS(zι(z)) v)))
          ((k : RationalPoint F 𝐋.X) * m))
        ∂CompactInduction.measure K' hK'

set_option maxHeartbeats 1600000 in
/-- Proof of `CValueTensorCoefficientStatement`. -/
theorem cValueTensorCoefficient :
    CValueTensorCoefficientStatement hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM := by
  have := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
  intro z C P Q hC v ℓ m
  have hc := compactTensor_symm_tmul hG hi hν I K hK hPK π z v ℓ
  have h := cValueChartCoefficient hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM z C P Q hC
    (κS(zι(z)) v) (κSᵛ(zι(z)) (Eᵢ(z) ℓ)) m
  exact (congrArg (fun t => lowerCoeff z (C.value t) m) hc).trans h

set_option maxHeartbeats 1600000 in
/-- **The coefficient-tensor form for whole-operator continuations.** If both signed compact
factors have whole-operator continuations `p` on the transported interior of the joint domain and
`q` on its inverse, regular at the transported parameter of `z` and at its inverse, the formula of
`CValueTensorCoefficientStatement` holds with the two continued operators. -/
theorem cValueTensorCoefficient_of_continuations (z : unitaryUnramifiedCharacters νM) (C : CE z)
    (hp : xz(z) ∈ p.regularRegion) (hq : (xz(z))⁻¹ ∈ q.regularRegion)
    (v : induced z) (ℓ : SmoothDual (induced z).representation) (m : RationalPoint F 𝐋.X) :
    haveI := locallyCompactSpace_standardParabolicPoints_rootSet hG hi hν I
    lowerCoeff z (C.value ((compactTensor z).symm (v ⊗ₜ[ℂ] ℓ))) m =
      λγ * ∫ k : K', smoothDualPairing (Bₛ(σ z₁(z))).representation
        (Induction.eval (parabolic χs)
          (inducingRepresentation dL uL (Bₛ(σ z₁(z))).contragredient)
          ((κTᵛ(σ z₁(z))).symm
            (δ (q.continuedOperator ⟨(xz(z))⁻¹, hq⟩ (κSᵛ(zι(z)) (Eᵢ(z) ℓ))))) k)
        (Induction.eval (parabolic χs) (inducingRepresentation dL uL (Bₛ(σ z₁(z))))
          ((κT(σ z₁(z))).symm (p.continuedOperator ⟨xz(z), hp⟩ (κS(zι(z)) v)))
          ((k : RationalPoint F 𝐋.X) * m))
        ∂CompactInduction.measure K' hK' :=
  cValueTensorCoefficient hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM z C _ _
    (cExtensionAt_value_eq_signedTensor hG hi hν I I' hζ hζ' n hn K hK hRefl hCST hPK π PM p q C
      hp hq) v ℓ m

end Langlands.HarishChandraSchwartz.WeakExpansion
