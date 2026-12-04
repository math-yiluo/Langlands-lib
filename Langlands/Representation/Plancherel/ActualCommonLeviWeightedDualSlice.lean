import Langlands.Representation.Plancherel.ActualCommonLeviCoherenceReduction
import Langlands.Representation.Plancherel.ActualCommonLeviNonvanishing
import Langlands.Representation.Plancherel.ActualCommonLeviV3GermProof
import Langlands.Representation.Plancherel.FiniteSmoothFamilyLocal

/-! # The weighted dual operator from the regular normalized tensor -/

noncomputable section

set_option maxRecDepth 8192
set_option quotPrecheck false

universe u uV uJ

open AlgebraicGeometry CategoryTheory MeasureTheory Topology
open scoped CategoryTheory.MonObj TensorProduct ContDiff
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.ActualCommonLeviV3

open Aubert.General Induction StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact DynamicCommonLeviContinuation
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviRationalTensor
open ActualCommonLeviCoherence (continuous_unitaryParameter)
open UnramifiedOperatorFamily

section Slice

variable {V₀ W₀ V₁ W₁ : Type*} [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup W₀] [Module ℂ W₀]
  [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup W₁] [Module ℂ W₁]

/-- Apply the tensor operator with fixed first input, then evaluate the
first output by a scalar functional. -/
def sliceFirstFactor (v : V₀) (ℓ : V₁ →ₗ[ℂ] ℂ)
    (T : V₀ ⊗[ℂ] W₀ →ₗ[ℂ] V₁ ⊗[ℂ] W₁) : W₀ →ₗ[ℂ] W₁ :=
  ((TensorProduct.lid ℂ W₁).toLinearMap.comp (TensorProduct.map ℓ LinearMap.id)).comp
    (T.comp (TensorProduct.mk ℂ V₀ W₀ v))

@[simp]
theorem sliceFirstFactor_tensorMap (v : V₀) (ℓ : V₁ →ₗ[ℂ] ℂ)
    (f : V₀ →ₗ[ℂ] V₁) (g : W₀ →ₗ[ℂ] W₁) :
    sliceFirstFactor v ℓ (TensorProduct.map f g) = ℓ (f v) • g := by
  ext w
  simp [sliceFirstFactor]

@[simp]
theorem sliceFirstFactor_smul (v : V₀) (ℓ : V₁ →ₗ[ℂ] ℂ)
    (T : V₀ ⊗[ℂ] W₀ →ₗ[ℂ] V₁ ⊗[ℂ] W₁) (c : ℂ) :
    sliceFirstFactor v ℓ (c • T) = c • sliceFirstFactor v ℓ T := by
  ext w
  simp [sliceFirstFactor]

/-- A fixed ordinary evaluation and a locally smooth dual evaluation
preserve finite smooth families of coefficient tensors. -/
theorem tensorMap_constLeft_apply_mem_finiteSmoothFamilies
    {J : Type uJ} [Fintype J] (f : V₀ →ₗ[ℂ] V₁)
    {T : (J → Circle) → W₀ →ₗ[ℂ] W₁} (hT : IsLocallySmoothFamily T)
    {Y : (J → Circle) → V₀ ⊗[ℂ] W₀}
    (hY : Y ∈ finiteSmoothFamilies J (V₀ ⊗[ℂ] W₀)) :
    (fun z => TensorProduct.map f (T z) (Y z)) ∈ finiteSmoothFamilies J (V₁ ⊗[ℂ] W₁) := by
  have hfixed (w : V₀ ⊗[ℂ] W₀) :
      (fun z => TensorProduct.map f (T z) w) ∈ finiteSmoothFamilies J (V₁ ⊗[ℂ] W₁) := by
    induction w using TensorProduct.inductionOn with
    | tmul v w =>
      have hw : (fun _ : J → Circle => w) ∈ finiteSmoothFamilies J W₀ :=
        Submodule.subset_span ⟨1, w, by simp⟩
      obtain ⟨n, a, x, ha⟩ := (mem_finiteSmoothFamilies_iff J W₁ _).mp
        (hT.apply_mem_finiteSmoothFamilies hw)
      refine (mem_finiteSmoothFamilies_iff J (V₁ ⊗[ℂ] W₁) _).mpr
        ⟨n, a, fun j => f v ⊗ₜ[ℂ] x j, fun z => ?_⟩
      rw [TensorProduct.map_tmul, ha]
      change TensorProduct.mk ℂ V₁ W₁ (f v) (∑ j, (a j).val z • x j) = _
      simp only [map_sum, map_smul]
      rfl
    | add v w hv hw =>
      have he : (fun z => TensorProduct.map f (T z) (v + w)) =
          (fun z => TensorProduct.map f (T z) v) + (fun z => TensorProduct.map f (T z) w) :=
        funext fun z => map_add (TensorProduct.map f (T z)) v w
      exact he.symm ▸ (finiteSmoothFamilies J (V₁ ⊗[ℂ] W₁)).add_mem hv hw
  have hmap : IsLocallySmoothFamily (fun z => TensorProduct.map f (T z)) := by
    intro c w
    obtain ⟨n, a, x, ha⟩ := (mem_finiteSmoothFamilies_iff J (V₁ ⊗[ℂ] W₁) _).mp (hfixed w)
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, Fin n, inferInstance, fun i => (a i).val,
      x, fun i => (show ContDiff ℝ ∞ ((a i).val ∘ finiteTorusExp) from (a i).property).contDiffOn,
      fun z _ => ha z⟩
  exact hmap.apply_mem_finiteSmoothFamilies hY

end Slice

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)


attribute [local instance] ambientMeasurable ambientBorel leviMeasurable leviBorel
  leviLocallyCompact parabolicLocallyCompact radicalLocallyCompact

variable
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (K : OpenSubgroup (RationalPoint F G.X)) (hK : IsCompact (K : Set (RationalPoint F G.X)))
  (ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)
  (hψK : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ, ∃ k : K,
    g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))
  (ψ' : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : RationalPoint F G.X, ∃ p : parabolic ψ', ∃ k : K,
    g = (p : RationalPoint F G.X) * (k : RationalPoint F G.X))

set_option hygiene false in
local notation "C₀" => CompactInductionPicture (commonDecomposition χ ψ hψ) K A
set_option hygiene false in
local notation "C₁" => CompactInductionPicture (commonDecomposition χ ψ' hψ') K A
set_option hygiene false in
local notation "C₀d" => CompactInductionPicture (commonDecomposition χ ψ hψ) K A.contragredient
set_option hygiene false in
local notation "C₁d" => CompactInductionPicture (commonDecomposition χ ψ' hψ') K A.contragredient
set_option hygiene false in
local notation "X" => unramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)

variable (T : UnitaryComparisonFamily χ A ψ hψ ψ' hψ') (v : C₀) (ℓ : C₁ →ₗ[ℂ] ℂ)

include hG hK hψK hψ'K in
/-- The extension of the weighted dual branch on the compact carriers,
obtained by a fixed first-factor slice of the normalized comparison. -/
def weightedDualCompactSlice (z : Xu) : C₀d →ₗ[ℂ] C₁d :=
  sliceFirstFactor v ℓ (compactValue χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T z)

variable (p : ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A)
  (q : ContinuedPair χ hG K hK ψ' hψ' hψ'K ψ hψ hψK A.contragredient)

set_option hygiene false in
local notation "D" => genericLocus χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q
set_option hygiene false in
local notation "Slice" => weightedDualCompactSlice χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T v ℓ

set_option maxHeartbeats 800000 in
/-- The extended family on the fixed compact carriers evaluated at a
transported coefficient vector. -/
theorem compactValue_apply_compactTensorEquiv (z : Xu)
    (y : coefficientFiber χ ψ hψ A (unitaryParameter χ z)) :
    compactValue χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T z
      (compactTensorEquiv χ hG K hK ψ hψ hψK A (unitaryParameter χ z) y) =
      compactTensorEquiv χ hG K hK ψ' hψ' hψ'K A (unitaryParameter χ z) (T z y) :=
  congrArg (fun a => compactTensorEquiv χ hG K hK ψ' hψ' hψ'K A (unitaryParameter χ z) (T z a))
    ((compactTensorEquiv χ hG K hK ψ hψ hψK A (unitaryParameter χ z)).symm_apply_apply y)

set_option maxHeartbeats 1600000 in
/-- On the generic unitary locus the extended family on the fixed compact
carriers is the fixed-carrier generic comparison. -/
theorem compactValue_eq_compactComparison
    (hT : AgreesOnUnitaryGeneric χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T)
    (z : Xu) (hz : unitaryParameter χ z ∈ D) :
    compactValue χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T z =
      compactComparison χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q ⟨unitaryParameter χ z, hz⟩ := by
  apply LinearMap.ext
  intro x
  obtain ⟨y, rfl⟩ := (compactTensorEquiv χ hG K hK ψ hψ hψK A (unitaryParameter χ z)).surjective x
  refine (compactValue_apply_compactTensorEquiv χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T z y).trans ?_
  refine (congrArg (fun S : (coefficientFiber χ ψ hψ A (unitaryParameter χ z)).representation.IntertwiningMap
      (coefficientFiber χ ψ' hψ' A (unitaryParameter χ z)).representation =>
    compactTensorEquiv χ hG K hK ψ' hψ' hψ'K A (unitaryParameter χ z) (S y)) (hT z hz)).trans ?_
  exact compactComparison_square χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q ⟨unitaryParameter χ z, hz⟩ y

set_option maxHeartbeats 800000 in
/-- On the generic unitary locus the slice is the dual forward operator
multiplied by the inverse round-trip scalar, if the fixed first-factor test
has scalar value one there. -/
theorem weightedDualCompactSlice_eq_continued
    (hT : AgreesOnUnitaryGeneric χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T)
    (a : ScalarInverseData χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q)
    (z : Xu) (hz : unitaryParameter χ z ∈ D)
    (hOne : ℓ (p.presentation.continuedOperator ⟨unitaryParameter χ z, hz.choose.1⟩ v) = 1) :
    Slice z =
      (a.scalarDenominator.val (unitaryParameter χ z) /
        a.scalarNumerator.val (unitaryParameter χ z)) •
        a.forwardDual.presentation.continuedOperator
          ⟨(unitaryParameter χ z)⁻¹, a.forward_regular ⟨unitaryParameter χ z, hz⟩⟩ := by
  rw [weightedDualCompactSlice, compactValue_eq_compactComparison χ hG A K hK ψ hψ hψK ψ' hψ'
    hψ'K T p q hT z hz, compactComparison, sliceFirstFactor_tensorMap, hOne]
  exact (one_smul ℂ _).trans (compactReverseInverse_scalar χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q a
    ⟨unitaryParameter χ z, hz⟩)

set_option maxHeartbeats 800000 in
/-- Local regularity of the normalized tensor gives local smoothness of the
weighted dual slice in any torus coordinates with smooth character evaluations. -/
theorem weightedDualCompactSlice_isLocallySmooth
    (hT : IsRegularUnitaryExtension χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T)
    {J : Type uJ} [Fintype J] (κ : (J → Circle) → Xu) (hκ : Continuous κ)
    (hχ : ∀ g, IsSmoothFiniteTorusFunction (fun z =>
      unramifiedEvaluation (normCharacters χ) g (unitaryParameter χ (κ z)))) :
    IsLocallySmoothFamily (fun z => Slice (κ z)) := by
  refine isLocallySmoothFamily_of_locallyRegular_comp (normCharacters χ)
    (unitaryParameter χ ∘ κ) hχ _ ?_
  intro c
  obtain ⟨U, N, b, hc, hrep, hval⟩ := hT (κ c)
  let O := (unitaryParameter χ ∘ κ) ⁻¹' U
  let N' (x : X) := sliceFirstFactor v ℓ (N x)
  have hN : IsPolynomialOperatorOn Set.univ (fun z => N' z.val) :=
    (hrep.2.1.precomp (TensorProduct.mk ℂ C₀ C₀d v)).postcomp
      ((TensorProduct.lid ℂ C₁d).toLinearMap.comp (TensorProduct.map ℓ LinearMap.id))
  refine ⟨O, N', b, hrep.1.preimage ((continuous_unitaryParameter χ).comp hκ), hc, hN, ?_⟩
  intro z hz
  refine ⟨hrep.2.2.1 _ hz, ?_⟩
  change Slice (κ z) = (b.val (unitaryParameter χ (κ z)))⁻¹ • N' (unitaryParameter χ (κ z))
  rw [weightedDualCompactSlice, hval _ hz, sliceFirstFactor_smul]

set_option maxHeartbeats 800000 in
/-- The inverse-round-trip weighted dual evaluation has a locally smooth
extension in every torus chart with smooth character evaluations. -/
theorem exists_weightedDualIdentityEvaluation [Nontrivial A]
    (hT : AgreesOnUnitaryGeneric χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T)
    (hR : IsRegularUnitaryExtension χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K p q T)
    (a : ScalarInverseData χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p q)
    {J : Type uJ} [Fintype J] (κ : (J → Circle) → Xu) (hκ : Continuous κ)
    (hχ : ∀ g, IsSmoothFiniteTorusFunction (fun z =>
      unramifiedEvaluation (normCharacters χ) g (unitaryParameter χ (κ z)))) :
    ∃ B : (J → Circle) → C₀d →ₗ[ℂ] A.contragredient,
      IsLocallySmoothFamily B ∧
      ∀ (z : J → Circle) (hz : unitaryParameter χ (κ z) ∈ D) (w : C₀d),
        B z w =
          (a.scalarDenominator.val (unitaryParameter χ (κ z)) /
            a.scalarNumerator.val (unitaryParameter χ (κ z))) •
            compactPictureEvalOne (commonDecomposition χ ψ' hψ') K A.contragredient
              (a.forwardDual.presentation.continuedOperator
                ⟨(unitaryParameter χ (κ z))⁻¹,
                  a.forward_regular ⟨unitaryParameter χ (κ z), hz⟩⟩ w) := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : A)
  obtain ⟨e, c, hc, he⟩ := exists_continuedPair_eval_one_eq χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A p v₀
  obtain ⟨L, hL⟩ := Module.Projective.exists_dual_eq_one ℂ (smul_ne_zero hc hv₀)
  let ℓ := L.comp (compactPictureEvalOne (commonDecomposition χ ψ' hψ') K A)
  let ev := compactPictureEvalOne (commonDecomposition χ ψ' hψ') K A.contragredient
  let B (z : J → Circle) :=
    ev.comp (weightedDualCompactSlice χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T e ℓ (κ z))
  refine ⟨B, (weightedDualCompactSlice_isLocallySmooth χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T e ℓ
    p q hR κ hκ hχ).const_comp ev, ?_⟩
  intro z hz w
  have hOne : ℓ (p.presentation.continuedOperator ⟨unitaryParameter χ (κ z), hz.choose.1⟩ e) = 1 :=
    (congrArg L (he ⟨unitaryParameter χ (κ z), hz.choose.1⟩)).trans hL
  change ev (weightedDualCompactSlice χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T e ℓ (κ z) w) = _
  rw [weightedDualCompactSlice_eq_continued χ hG A K hK ψ hψ hψK ψ' hψ' hψ'K T e ℓ p q
    hT a (κ z) hz hOne, LinearMap.smul_apply, map_smul]

end Langlands.Plancherel.ActualCommonLeviV3
