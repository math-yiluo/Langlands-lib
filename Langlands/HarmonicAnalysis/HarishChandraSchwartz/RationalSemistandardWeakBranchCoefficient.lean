import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakBranchContinuation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakJacquetCompactEval
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningInputs
import Langlands.Representation.Plancherel.CommonLeviCompactEvaluation

/-! # The compact coefficient of a weak Jacquet branch -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV uP

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Plancherel.RationalDynamicSource

open Aubert.General Induction CompactInduction StandardIntertwining
open DynamicOppositeStandardIntertwining DynamicOppositeCanonicalScalar
open DynamicOppositeContinuedTests DynamicCommonLeviComposition DynamicCommonLeviCompact
open ActualCommonLeviTensor ActualCommonLeviCompactTensor ActualCommonLeviV3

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
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel
  ActualCommonLeviV3.leviLocallyCompact ActualCommonLeviV3.parabolicLocallyCompact
  ActualCommonLeviV3.radicalLocallyCompact

section Translate

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : ∀ g : rationalPoints G, ∃ p : parabolic χ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (A : SmoothRep.{0, u, uV} ℂ (levi χ))
  (z : unramifiedCharacters (normCharacters χ))
  (hB : (twistObject χ z A).IsAdmissible) (π : SmoothRep.{0, u, uP} ℂ (rationalPoints G))
  (E : π.representation.Equiv
    ((normalizedInductionFunctor (decomposition χ) (radical_isClosed χ)).obj
      (twistObject χ z A)).representation)

set_option hygiene false in
local notation "Cpic" => compactCellCoefficientPicture χ hG K hK hPK A z hB π E
set_option hygiene false in
local notation "Lv" => normalizedInductionLeviEquiv (decomposition χ) (radical_isClosed χ)
  (radical_unimodular χ hG) (twistObject χ z A)
set_option hygiene false in
local notation "Ld" => normalizedInductionLeviEquiv (decomposition χ) (radical_isClosed χ)
  (radical_unimodular χ hG) (twistObject χ z A).contragredient
set_option hygiene false in
local notation "Kv" => compactEquiv χ hG K hK χ rfl hPK z A
set_option hygiene false in
local notation "Kd" => dualCompactEquiv χ hG K hK χ rfl hPK A z
set_option hygiene false in
local notation "Ch" => compactCellDualChart χ hG K hK hPK (twistObject χ z A) hB π E

/-- The compact picture of a pure tensor is the pair of compact pictures of
its two factors. -/
theorem compactCellCoefficientPicture_tmul (v : π) (ℓ : SmoothDual π.representation) :
    Cpic (v ⊗ₜ[ℂ] ℓ) = Kv (Lv (E v)) ⊗ₜ[ℂ] Kd (Ld (Ch ℓ)) :=
  TensorProduct.congr_tmul _ _ _ _

/-- Evaluation at the identity of the compact picture of an induced vector
is evaluation of the vector at the identity. -/
theorem compactCell_evalOne (v : π) :
    compactPictureEvalOne (decomposition χ) K A (Kv (Lv (E v))) =
      eval (parabolic χ) (inducingRepresentation (decomposition χ) (radical_isClosed χ)
        (twistObject χ z A)) (E v) 1 :=
  rfl

/-- Extension at the twist `z` of the compact picture of an induced vector,
evaluated at `x`, is evaluation of the vector at `x`. -/
theorem compactCell_extensionEval (x : rationalPoints G) (v : π) :
    dynamicCompactExtensionEval χ χ rfl hG K hK hPK A z x (Kv (Lv (E v))) =
      eval (parabolic χ) (inducingRepresentation (decomposition χ) (radical_isClosed χ)
        (twistObject χ z A)) (E v) x := by
  have h1 : dynamicCompactExtensionEval χ χ rfl hG K hK hPK A z x (Kv (Lv (E v))) =
      eval _ _ ((Kv).symm (Kv (Lv (E v)))) x := rfl
  rw [h1, LinearEquiv.symm_apply_apply]
  exact normalizedInductionLeviEquiv_eval (decomposition χ) (radical_isClosed χ)
    (radical_unimodular χ hG) (twistObject χ z A) (E v) x

/-- Evaluation at the identity of a right translate. -/
theorem compactCell_eval_translate (x : rationalPoints G) (v : π) :
    eval (parabolic χ) (inducingRepresentation (decomposition χ) (radical_isClosed χ)
        (twistObject χ z A)) (E (π.representation x v)) 1 =
      eval (parabolic χ) (inducingRepresentation (decomposition χ) (radical_isClosed χ)
        (twistObject χ z A)) (E v) x := by
  have hE : E (π.representation x v) =
      ((normalizedInductionFunctor (decomposition χ) (radical_isClosed χ)).obj
        (twistObject χ z A)).representation x (E v) :=
    LinearMap.congr_fun (E.isIntertwining' x) v
  rw [hE]
  change eval _ _ (E v) (1 * x) = _
  rw [one_mul]
  rfl

/-- On a pure tensor, right translation by `x` in the first variable turns
evaluation at the identity of the compact primal section into evaluation at
`x` of its extension at the twist `z`. -/
theorem compactCellCoefficientPicture_translate_tmul {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Q : CompactInductionPicture (decomposition χ) K A.contragredient →ₗ[ℂ] W)
    (x : rationalPoints G) (v : π) (ℓ : SmoothDual π.representation) :
    TensorProduct.map (compactPictureEvalOne (decomposition χ) K A) Q
        (Cpic (coefficientTensorAction π (x, 1) (v ⊗ₜ[ℂ] ℓ))) =
      TensorProduct.map (dynamicCompactExtensionEval χ χ rfl hG K hK hPK A z x) Q
        (Cpic (v ⊗ₜ[ℂ] ℓ)) := by
  have hℓ : smoothContragredient π.representation (x, (1 : rationalPoints G)).2 ℓ = ℓ := by
    show smoothContragredient π.representation 1 ℓ = ℓ
    rw [map_one]
    rfl
  have h1 : coefficientTensorAction π (x, 1) (v ⊗ₜ[ℂ] ℓ) = π.representation x v ⊗ₜ[ℂ] ℓ :=
    (coefficientTensorAction_tmul π (x, 1) v ℓ).trans
      (congrArg (π.representation x v ⊗ₜ[ℂ] ·) hℓ)
  have hv : compactPictureEvalOne (decomposition χ) K A (Kv (Lv (E (π.representation x v)))) =
      dynamicCompactExtensionEval χ χ rfl hG K hK hPK A z x (Kv (Lv (E v))) :=
    (compactCell_evalOne χ hG K hK hPK A z π E (π.representation x v)).trans
      ((compactCell_eval_translate χ A z π E x v).trans
        (compactCell_extensionEval χ hG K hK hPK A z π E x v).symm)
  exact (congrArg (fun t => TensorProduct.map (compactPictureEvalOne (decomposition χ) K A) Q
      (Cpic t)) h1).trans <|
    (congrArg (TensorProduct.map (compactPictureEvalOne (decomposition χ) K A) Q)
      (compactCellCoefficientPicture_tmul χ hG K hK hPK A z hB π E (π.representation x v) ℓ)).trans <|
    (TensorProduct.map_tmul _ Q _ _).trans <|
    (congrArg (· ⊗ₜ[ℂ] Q (Kd (Ld (Ch ℓ)))) hv).trans <|
    (TensorProduct.map_tmul (dynamicCompactExtensionEval χ χ rfl hG K hK hPK A z x) Q _ _).symm.trans
    (congrArg (TensorProduct.map (dynamicCompactExtensionEval χ χ rfl hG K hK hPK A z x) Q)
      (compactCellCoefficientPicture_tmul χ hG K hK hPK A z hB π E v ℓ).symm)

/-- Right translation of the ambient coefficient tensor by `x` in the first
variable turns evaluation at the identity of the compact primal section into
evaluation at `x` of its extension at the twist `z`. -/
theorem compactCellCoefficientPicture_translate {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Q : CompactInductionPicture (decomposition χ) K A.contragredient →ₗ[ℂ] W)
    (x : rationalPoints G) (w : CoefficientTensor π) :
    TensorProduct.map (compactPictureEvalOne (decomposition χ) K A) Q
        (Cpic (coefficientTensorAction π (x, 1) w)) =
      TensorProduct.map (dynamicCompactExtensionEval χ χ rfl hG K hK hPK A z x) Q (Cpic w) := by
  have h : (TensorProduct.map (compactPictureEvalOne (decomposition χ) K A) Q).comp
        ((Cpic).toLinearMap.comp (coefficientTensorAction π (x, 1))) =
      (TensorProduct.map (dynamicCompactExtensionEval χ χ rfl hG K hK hPK A z x) Q).comp
        (Cpic).toLinearMap := by
    apply TensorProduct.ext'
    intro v ℓ
    exact compactCellCoefficientPicture_translate_tmul χ hG K hK hPK A z hB π E Q x v ℓ
  exact LinearMap.congr_fun h w

/-- When the normalized induction is irreducible, the ambient coefficient
determines the compact tensor, with the coefficient read through the Levi
coefficient map on the fixed compact tensor. -/
theorem compactCellCoefficientPicture_eq_of_fiberCoefficient
    (hirr : ((normalizedInductionFunctor (decomposition χ) (radical_isClosed χ)).obj
      (twistObject χ z A)).IsIrreducible) (w : CoefficientTensor π)
    (v : compactFiber χ K χ rfl A)
    (hv : compactFiberCoefficient χ χ rfl hG K hK hPK A z hB v = coefficientTensorMap π w) :
    v = Cpic w :=
  compactCellCoefficientPicture_eq_of_coefficient χ hG K hK hPK A z hB π E hirr w v hv

end Translate

end Langlands.Plancherel.RationalDynamicSource

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open Langlands.Plancherel Langlands.Induction
open DynamicCommonLeviComposition
open private compactOperatorAt
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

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
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel

section ActualIntegrand

open DynamicOppositeStandardIntertwining (normCharacters)
open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviTensor (coefficientFiber dualInductionEquiv tensorEquiv twistObject)
open ActualCommonLeviCompactTensor (compactTensorEquiv dualCompactEquiv)

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (P P' : ParabolicPresentation χ K)
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ P.cocharacter P.centralizer_eq)
    (DynamicOppositeStandardIntertwining.radical_isClosed P.cocharacter)
    (commonDecomposition χ P'.cocharacter P'.centralizer_eq)
    (DynamicOppositeStandardIntertwining.radical_isClosed P'.cocharacter))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
  (z : unramifiedCharacters (normCharacters χ))

set_option hygiene false in
local notation "Ct" => compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z
set_option hygiene false in
local notation "T" => tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z
set_option hygiene false in
local notation "ext" x:max => dynamicCompactExtensionEval χ P.cocharacter P.centralizer_eq hG K hK
  P.iwasawa A z x
set_option hygiene false in
local notation "D" => (compactEvalLinear (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K
  A.contragredient 1).comp
  (compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient z⁻¹)

set_option maxHeartbeats 1600000 in
/-- The two factors of a Weyl summand integrand, read in the fixed compact
picture: extension of the primal compact section evaluated at `x`, and the
selected operator at `z⁻¹` on the dual compact section evaluated at the identity. -/
theorem oppositeIntegrand_factors (x : rationalPoints G) :
    (TensorProduct.map (ext x) (D)).comp ((Ct).toLinearMap.comp (T).toLinearEquiv.toLinearMap) =
      TensorProduct.map (inducedEvalAt χ K P A z x) (oppositeDualValue χ hG K hK P P' hδ A z) := by
  apply TensorProduct.ext'
  intro f l
  change TensorProduct.map (ext x) (D) (Ct (T (f ⊗ₜ[ℂ] l))) = _
  rw [ActualCommonLeviCompactTensor.compactTensorEquiv_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul]
  refine congrArg (· ⊗ₜ[ℂ] _) ?_
  change eval _ _ ((DynamicCommonLeviCompact.compactEquiv χ hG K hK P.cocharacter P.centralizer_eq
      P.iwasawa z A).symm (DynamicCommonLeviCompact.compactEquiv χ hG K hK P.cocharacter
        P.centralizer_eq P.iwasawa z A f)) x = eval _ _ f x
  rw [LinearEquiv.symm_apply_apply]

set_option maxHeartbeats 1600000 in
/-- **The Weyl summand integrand in the compact picture.** -/
theorem oppositeIntegrand_compact
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A z)
    (m : DynamicOppositeStandardIntertwining.levi χ) (x : rationalPoints G) :
    oppositeIntegrand χ hG K hK P P' hδ A z w m x =
      coefficientTensorMap A (TensorProduct.map (ext x) (D) (Ct w)) m := by
  have h := LinearMap.congr_fun (oppositeIntegrand_factors χ hG K hK P P' hδ A z x) ((T).symm w)
  have hw : (T).toLinearEquiv ((T).symm w) = w := Representation.Equiv.apply_symm_apply _ w
  change TensorProduct.map (ext x) (D) (Ct ((T).toLinearEquiv ((T).symm w))) = _ at h
  rw [hw] at h
  unfold oppositeIntegrand
  rw [h]

/-- On the compact picture of an actual fibre vector, the Levi coefficient map
on the fixed compact tensor is the coefficient map of the normalized fibre. -/
theorem compactFiberCoefficient_compactTensorEquiv
    (N : ActualConjugateLeviCoherence.LeviNormalization χ A)
    (zg : unitaryUnramifiedCharacters (normCharacters χ))
    (hA : (twistObject χ (ActualCommonLeviV3.unitaryParameter χ zg) A).IsAdmissible)
    (u : coefficientFiber χ P.cocharacter P.centralizer_eq A
      (ActualCommonLeviV3.unitaryParameter χ zg)) :
    compactFiberCoefficient χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa A
        (ActualCommonLeviV3.unitaryParameter χ zg) hA
        (compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A
          (ActualCommonLeviV3.unitaryParameter χ zg) u) =
      ActualConjugateLeviCoherence.coefficientMap χ hG A N K hK P zg u := by
  simp only [compactFiberCoefficient, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, ActualConjugateLeviCoherence.coefficientMap,
    ActualCommonLeviV3.coefficientMap]

end ActualIntegrand

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.Plancherel

/-- A dual identification that preserves evaluation preserves the canonical
pairing together with the identity identification of pullbacks along equal
isomorphisms. -/
theorem preservesPairing_pullbackEquivOfEq {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {M N : Subgroup H} (e e' : N ≃ₜ* M)
    (he : e = e') (V : SmoothRep.{0, u, uV} ℂ M)
    (L : (SmoothRep.pullback e V.contragredient).representation.Equiv
      (SmoothRep.pullback e' V).contragredient.representation)
    (hL : ∀ (l : SmoothRep.pullback e V.contragredient) (v : V), (L l).val v = l.val v) :
    PreservesPairing e V (SmoothRep.pullback e' V) (SmoothRep.pullbackEquivOfEq e e' he V) L := by
  subst he
  intro l v
  exact hL l v

/-- Intertwining of composites: if `g, g'` are intertwined by `E` along `R₂` and
`T ∘ R = R₂ ∘ T₀`, then `g ∘ T₀` and `g' ∘ T` are intertwined by `E` along `R`. -/
theorem IntertwinesAlong.of_comp {H : Type u} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H] {M N : Subgroup H} {e : N ≃ₜ* M}
    {A : SmoothRep.{0, u, uV} ℂ M} {B : SmoothRep.{0, u, uV} ℂ N}
    {E : (SmoothRep.pullback e A).representation.Equiv B.representation}
    {V V' Y Y' : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V'] [Module ℂ V']
    [AddCommMonoid Y] [Module ℂ Y] [AddCommMonoid Y'] [Module ℂ Y']
    {R₂ : Y ≃ₗ[ℂ] Y'} {g : Y →ₗ[ℂ] A} {g' : Y' →ₗ[ℂ] B}
    (h : IntertwinesAlong e A B E R₂ g g') {R : V ≃ₗ[ℂ] V'} {T : V' →ₗ[ℂ] Y'}
    {T₀ : V →ₗ[ℂ] Y} (hT : T.comp R.toLinearMap = R₂.toLinearMap.comp T₀) :
    IntertwinesAlong e A B E R (g.comp T₀) (g'.comp T) :=
  IntertwinesAlong.of_factor h R T T₀ (g.comp T₀) (g'.comp T) (fun _ => rfl)
    (fun v => LinearMap.congr_fun hT v) (fun _ => rfl)

end Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

section GenericBranch

open Filter Langlands.Aubert.General Langlands.Haar Langlands.Plancherel
open Induction CompactInduction DynamicCommonLeviCompact DynamicCommonLeviComposition
open ActualCommonLeviTensor (twistObject coefficientFiber)
open ActualCommonLeviCompactTensor (compactTensorEquiv)
open DynamicOppositeStandardIntertwining (normCharacters parameterTransport)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  ActualCommonLeviV3.leviLocallyCompact
  ActualConjugateLeviCoherence.LeviNormalization.normal
  ActualConjugateLeviCoherence.LeviNormalization.quotientMeasurable
  ActualConjugateLeviCoherence.LeviNormalization.quotientBorel
  ActualConjugateLeviCoherence.LeviNormalization.quotientHaar
  ActualConjugateLeviCoherence.LeviNormalization.quotientInversion



variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  (χ ψ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hψK : ∀ x : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic ψ, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
  (z : unramifiedCharacters (normCharacters χ))
  (ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hξ : Dynamic.centralizer ξ = Dynamic.centralizer χ)
  (eP : DynamicOppositeStandardIntertwining.parabolic ψ =
    DynamicOppositeStandardIntertwining.parabolic ξ)
  (eU : DynamicOppositeStandardIntertwining.radical ψ =
    DynamicOppositeStandardIntertwining.radical ξ)
  (hPK : ∀ x : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic ξ, ∃ k : K,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi ξ))
  (Eb : (SmoothRep.pullback (leviChange ξ χ hξ.symm) A).representation.Equiv B.representation)
  (eB : (SmoothRep.pullback (leviChange ξ χ hξ.symm) A.contragredient).representation.Equiv
    B.contragredient.representation)
  (π : SmoothRep.{0, u, uP} ℂ (rationalPoints G))

set_option hygiene false in
local notation "eL" => leviChange ξ χ hξ.symm
set_option hygiene false in
local notation "comp" => compactPictureEqualPairReindex χ ξ hξ K A B Eb ψ ξ hψ (rfl.trans hξ) eP eU
set_option hygiene false in
local notation "compDual" => compactPictureEqualPairReindex χ ξ hξ K A.contragredient
  B.contragredient eB ψ ξ hψ (rfl.trans hξ) eP eU
set_option hygiene false in
local notation "Ct" => compactTensorEquiv χ hG K hK ψ hψ hψK A z
set_option hygiene false in
local notation "extA" x:max => dynamicCompactExtensionEval χ ψ hψ hG K hK hψK A z x
set_option hygiene false in
local notation "extB" x:max => dynamicCompactExtensionEval ξ ξ rfl hG K hK hPK B 1 x
set_option hygiene false in
local notation "Jx" => normalizedInductionFunctor (DynamicOppositeStandardIntertwining.decomposition ξ)
  (DynamicOppositeStandardIntertwining.radical_isClosed ξ)
set_option hygiene false in
local notation "Cp" => RationalDynamicSource.compactCellCoefficientPicture ξ hG K hK hPK B 1 hB π E

set_option hygiene false in
local notation "cfcB" => compactFiberCoefficient ξ ξ rfl hG K hK hPK B 1 hB
set_option hygiene false in
local notation "cfcA" => compactFiberCoefficient χ ψ hψ hG K hK hψK A z hA
set_option hygiene false in
local notation "Mc" => TensorProduct.map (comp).toLinearMap (compDual).toLinearMap

variable (hA : (twistObject χ z A).IsAdmissible) (hB : (twistObject ξ 1 B).IsAdmissible)
  (E : π.representation.Equiv ((Jx).obj (twistObject ξ 1 B)).representation)
  (D : CompactInductionPicture (commonDecomposition χ ψ hψ) K A.contragredient →ₗ[ℂ]
    A.contragredient)
  (Q : CompactInductionPicture (DynamicOppositeStandardIntertwining.decomposition ξ) K
    B.contragredient →ₗ[ℂ] B.contragredient)
  (u : coefficientFiber χ ψ hψ A z) (w : CoefficientTensor π)
  (x : rationalPoints G) (m : DynamicOppositeStandardIntertwining.levi ξ)

set_option maxHeartbeats 400000 in
/-- The Levi coefficient on the fixed compact tensor is unchanged by the equal-pair
reindexing to the branch coordinates (linear-map form). -/
theorem genericBranch_fiberCoefficient_reindex (hz : (parameterTransport χ z).val.toMonoidHom = 1)
    (hz' : (parameterTransport ξ (1 : unramifiedCharacters (normCharacters ξ))).val.toMonoidHom = 1)
    (hL : PreservesPairing eL A B Eb eB) :
    (cfcB).comp (Mc) = cfcA :=
  compactFiberCoefficient_equalPairReindex χ ψ hψ hG K hK hψK A z ξ ξ hξ rfl eP eU hPK
    B 1 Eb eB hz hz' hA hB hL

set_option maxHeartbeats 400000 in
/-- The transported compact tensor has the coefficient of the original one. -/
theorem genericBranch_fiberCoefficient (hre : (cfcB).comp (Mc) = cfcA) (hu : cfcA (Ct u) = coefficientTensorMap π w) :
    cfcB (Mc (Ct u)) = coefficientTensorMap π w :=
  (LinearMap.congr_fun hre (Ct u)).trans hu

set_option maxHeartbeats 400000 in
/-- When the induced branch representation is irreducible, the compact picture of
the ambient coefficient tensor is the transported compact tensor. -/
theorem genericBranch_compactPicture_eq (hirr : ((Jx).obj (twistObject ξ 1 B)).IsIrreducible)
    (hv : cfcB (Mc (Ct u)) = coefficientTensorMap π w) :
    Cp w = Mc (Ct u) :=
  (RationalDynamicSource.compactCellCoefficientPicture_eq_of_fiberCoefficient ξ hG K hK hPK B 1
    hB π E hirr w _ hv).symm

set_option maxHeartbeats 400000 in
/-- Right translation by `x` turns evaluation at the identity into evaluation of
the extension at `x`. -/
theorem genericBranch_translate : TensorProduct.map (compactPictureEvalOne
      (DynamicOppositeStandardIntertwining.decomposition ξ) K B) Q
      (Cp (coefficientTensorAction π (x, 1) w)) = TensorProduct.map (extB x) Q (Cp w) :=
  RationalDynamicSource.compactCellCoefficientPicture_translate ξ hG K hK hPK B 1 hB π E Q x w

set_option maxHeartbeats 400000 in
/-- Extension and evaluation at `x` is intertwined along the primal reindexing. -/
theorem genericBranch_extension_intertwines (hz : (parameterTransport χ z).val.toMonoidHom = 1)
    (hz' : (parameterTransport ξ (1 : unramifiedCharacters (normCharacters ξ))).val.toMonoidHom = 1) :
    IntertwinesAlong eL A B Eb comp (extA x) (extB x) :=
  dynamicCompactExtensionEval_intertwinesAlong χ ψ hψ hG K hK hψK A z ξ ξ hξ rfl eP eU
    hPK B 1 Eb hz hz' x

set_option maxHeartbeats 400000 in
/-- The coefficient of the transported tensor at a branch Levi point is the
coefficient of the original tensor at the matching Levi point. -/
theorem genericBranch_coefficient_map (hL : PreservesPairing eL A B Eb eB)
    (hf : IntertwinesAlong eL A B Eb comp (extA x) (extB x))
    (hg : IntertwinesAlong eL A.contragredient B.contragredient eB compDual D Q) :
    coefficientTensorMap B (TensorProduct.map (extB x) Q (Mc (Ct u))) m =
      coefficientTensorMap A (TensorProduct.map (extA x) D (Ct u)) (eL m) :=
  coefficientTensorMap_map_of_preservesPairing eL A B Eb eB hL comp compDual (extA x) D
    (extB x) Q hf hg (Ct u) m

set_option maxHeartbeats 400000 in
/-- Assembly of the branch coefficient comparison from its three steps: right
translation of the compact picture, the compact picture as the reindexed
compact tensor, and the coefficient map along the pairing-preserving
equivalences. -/
theorem genericBranch_coefficient_of_steps
    (htr : TensorProduct.map (compactPictureEvalOne
      (DynamicOppositeStandardIntertwining.decomposition ξ) K B) Q
      (Cp (coefficientTensorAction π (x, 1) w)) = TensorProduct.map (extB x) Q (Cp w))
    (hcp : Cp w = Mc (Ct u))
    (h3 : coefficientTensorMap B (TensorProduct.map (extB x) Q (Mc (Ct u))) m =
      coefficientTensorMap A (TensorProduct.map (extA x) D (Ct u)) (eL m)) :
    coefficientTensorMap B
        (TensorProduct.map (compactPictureEvalOne (DynamicOppositeStandardIntertwining.decomposition ξ)
          K B) Q (Cp (coefficientTensorAction π (x, 1) w))) m =
      coefficientTensorMap A (TensorProduct.map (extA x) D (Ct u)) (eL m) :=
  (congrArg (fun y => coefficientTensorMap B y m)
    (htr.trans (congrArg (TensorProduct.map (extB x) Q) hcp))).trans h3

set_option maxHeartbeats 400000 in
/-- **The branch coefficient as a Levi coefficient.** For a branch representation
`B` on the Levi of `ξ` identified with a representation `A` on the Levi of `χ`
by inducing equivalences preserving the pairing, an irreducible normalized
induction of `B` at the trivial twist, a dual operator `Q` on the branch
intertwined with a dual operator `D` on `A` along the dual reindexing, and an
actual fibre vector `u` with the coefficient of the ambient tensor `w`: the
coefficient of the branch compact picture of the right translate of `w` by `x`,
paired through `Q`, equals at matching Levi points the coefficient of the
extension at `x` of the compact tensor of `u` paired through `D`. -/
theorem genericBranch_coefficient_eq
    (hz : (parameterTransport χ z).val.toMonoidHom = 1)
    (hL : PreservesPairing eL A B Eb eB)
    (hirr : ((Jx).obj (twistObject ξ 1 B)).IsIrreducible)
    (hg : IntertwinesAlong eL A.contragredient B.contragredient eB compDual D Q)
    (hu : cfcA (Ct u) = coefficientTensorMap π w) :
    coefficientTensorMap B
        (TensorProduct.map (compactPictureEvalOne (DynamicOppositeStandardIntertwining.decomposition ξ)
          K B) Q (Cp (coefficientTensorAction π (x, 1) w))) m =
      coefficientTensorMap A (TensorProduct.map (extA x) D (Ct u)) (eL m) := by
  have hz' : (parameterTransport ξ (1 : unramifiedCharacters (normCharacters ξ))).val.toMonoidHom
      = 1 := by
    rw [map_one]
    rfl
  have hre := genericBranch_fiberCoefficient_reindex χ ψ hψ hG K hK hψK A z ξ hξ eP eU hPK B Eb eB
    hA hB hz hz' hL
  have hv := genericBranch_fiberCoefficient (π := π) (u := u) (w := w) (hre := hre) (hu := hu)
  have hcp := genericBranch_compactPicture_eq (E := E) (hirr := hirr) (hv := hv)
  have htr := genericBranch_translate (E := E) (Q := Q) (w := w) (x := x) (hG := hG) (hK := hK)
    (hPK := hPK) (hB := hB)
  have hf := genericBranch_extension_intertwines χ ψ hψ hG K hK hψK A z ξ hξ eP eU hPK B Eb (x := x)
    hz hz'
  have h3 := genericBranch_coefficient_map (D := D) (u := u) (m := m) (hL := hL) (hf := hf)
    (hg := hg)
  exact genericBranch_coefficient_of_steps (htr := htr) (hcp := hcp) (h3 := h3)

open private compactOperatorAt
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

set_option maxHeartbeats 400000 in
/-- The Weyl summand integrand in the compact picture (`oppositeIntegrand_compact`),
restated for the instances of this section. -/
theorem genericBranch_oppositeIntegrand (P P' : ActualCommonLeviCoherence.ParabolicPresentation χ K)
    (hδ : StandardIntertwining.SquaredModulusCompatibility
      (commonDecomposition χ P.cocharacter P.centralizer_eq)
      (DynamicOppositeStandardIntertwining.radical_isClosed P.cocharacter)
      (commonDecomposition χ P'.cocharacter P'.centralizer_eq)
      (DynamicOppositeStandardIntertwining.radical_isClosed P'.cocharacter))
    (w' : coefficientFiber χ P.cocharacter P.centralizer_eq A z)
    (mχ : DynamicOppositeStandardIntertwining.levi χ) :
    oppositeIntegrand χ hG K hK P P' hδ A z w' mχ x =
      coefficientTensorMap A (TensorProduct.map
        (dynamicCompactExtensionEval χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa A z x)
        ((compactEvalLinear (commonDecomposition χ P'.cocharacter P'.centralizer_eq) K
          A.contragredient 1).comp
          (compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
            P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient z⁻¹))
        (compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z w')) mχ := by
  kexact oppositeIntegrand_compact χ hG K hK P P' hδ A z w' mχ x

set_option maxHeartbeats 400000 in
/-- The Levi coefficient of the compact picture of an actual fibre vector
(`compactFiberCoefficient_compactTensorEquiv`), restated for the instances of this
section. -/
theorem genericBranch_compactFiberCoefficient
    (P : ActualCommonLeviCoherence.ParabolicPresentation χ K)
    (N : ActualConjugateLeviCoherence.LeviNormalization χ A)
    (zg : unitaryUnramifiedCharacters (normCharacters χ))
    (hA' : (twistObject χ (ActualCommonLeviV3.unitaryParameter χ zg) A).IsAdmissible)
    (w' : coefficientFiber χ P.cocharacter P.centralizer_eq A
      (ActualCommonLeviV3.unitaryParameter χ zg)) :
    compactFiberCoefficient χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa A
        (ActualCommonLeviV3.unitaryParameter χ zg) hA'
        (compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A
          (ActualCommonLeviV3.unitaryParameter χ zg) w') =
      ActualConjugateLeviCoherence.coefficientMap χ hG A N K hK P zg w' := by
  kexact compactFiberCoefficient_compactTensorEquiv χ hG K hK P A N zg hA' w'

set_option maxHeartbeats 400000 in
/-- Unitary twists of a normalized representation are admissible
(`ActualCommonLeviV3.unitaryTwist_squareIntegrable`), restated for the instances
of this section. -/
theorem genericBranch_unitaryTwist_admissible
    (N : ActualConjugateLeviCoherence.LeviNormalization χ A)
    (zg : unitaryUnramifiedCharacters (normCharacters χ)) :
    (twistObject χ (ActualCommonLeviV3.unitaryParameter χ zg) A).IsAdmissible := by
  kexact (ActualCommonLeviV3.unitaryTwist_squareIntegrable χ A N.center N.central
    N.quotientMeasure N.squareIntegrable zg).1

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 400000 in
/-- Levi points with the same underlying group element correspond under the
change of Levi. -/
theorem genericBranch_leviChange_eq (mξ : DynamicOppositeStandardIntertwining.levi ξ)
    (mχ : DynamicOppositeStandardIntertwining.levi χ) (hm : (mξ : rationalPoints G) = mχ) :
    eL mξ = mχ := by
  kexact Subtype.ext ((leviChange_apply_coe ξ χ hξ.symm mξ).trans hm)

end GenericBranch

section GenericForward

open Langlands.Aubert.General Langlands.Plancherel UnramifiedOperatorFamily
open DynamicCommonLeviCompact DynamicCommonLeviComposition StandardIntertwining
open DynamicOppositeCanonicalScalar (ForwardContinuation)
open DynamicOppositeStandardIntertwining (conditionalSquaredModulus)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  ActualCommonLeviV3.leviLocallyCompact
  ActualConjugateLeviCoherence.LeviNormalization.normal
  ActualConjugateLeviCoherence.LeviNormalization.quotientMeasurable
  ActualConjugateLeviCoherence.LeviNormalization.quotientBorel
  ActualConjugateLeviCoherence.LeviNormalization.quotientHaar
  ActualConjugateLeviCoherence.LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
set_option hygiene false in
local notation "dPar" => DynamicOppositeStandardIntertwining.parabolic
set_option hygiene false in
local notation "dRad" => DynamicOppositeStandardIntertwining.radical
set_option hygiene false in
local notation "dRadClosed" => DynamicOppositeStandardIntertwining.radical_isClosed

variable (χ ξ : Cochar) (hξ : Dynamic.centralizer ξ = Dynamic.centralizer χ)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
  (B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi ξ))
  (eB : (SmoothRep.pullback (leviChange ξ χ hξ.symm) A).representation.Equiv B.representation)
  (x₀ y₀ : Cochar) (hx₀ : Dynamic.centralizer x₀ = Dynamic.centralizer χ)
  (hy₀ : Dynamic.centralizer y₀ = Dynamic.centralizer χ)

set_option hygiene false in
local notation "η" => Dynamic.inverseCocharacter ξ
set_option hygiene false in
local notation "hη" => (Dynamic.centralizer_inverseCocharacter ξ).trans hξ

variable (ex : dPar x₀ = dPar ξ) (ey : dPar y₀ = dPar η) (eu : dRad x₀ = dRad ξ)
  (ev : dRad y₀ = dRad η) (hG : IsConnectedReductive G)
  (hx₀K : ∀ g : rationalPoints G, ∃ p : dPar x₀, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hy₀K : ∀ g : rationalPoints G, ∃ p : dPar y₀, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hPK : ∀ g : rationalPoints G, ∃ p : dPar ξ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppK : ∀ g : rationalPoints G, ∃ p : dPar η, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (sq₀ : SquaredModulusCompatibility (commonDecomposition χ x₀ hx₀) (dRadClosed x₀)
    (commonDecomposition χ y₀ hy₀) (dRadClosed y₀))
  (sq₁ : SquaredModulusCompatibility (commonDecomposition χ ξ hξ) (dRadClosed ξ)
    (commonDecomposition χ η hη) (dRadClosed η))
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (p : RationalOperatorContinuationData (pairFullDomainRegion χ K hK x₀ hx₀ y₀ A)
    (compactFamily χ hG K hK x₀ hx₀ hx₀K y₀ hy₀ hy₀K sq₀ A))

set_option hygiene false in
local notation "p'" => compactContinuationEqualPairReindex χ ξ hξ K hK A B eB x₀ y₀ ξ η
  hx₀ hy₀ hξ hη ex ey eu ev hG hx₀K hy₀K hPK hOppK sq₀ sq₁
  (conditionalSquaredModulus ξ hRefl hCST hG) p
set_option hygiene false in
local notation "Fwd" => ForwardContinuation ξ hRefl hCST hG K hK hPK hOppK B
set_option hygiene false in
local notation "f" => compactContinuationParameterEquiv χ ξ hξ
set_option hygiene false in
local notation "e₀" => compactPictureEqualPairReindex χ ξ hξ K A B eB x₀ ξ hx₀ hξ ex eu
set_option hygiene false in
local notation "e₁" => compactPictureEqualPairReindex χ ξ hξ K A B eB y₀ η hy₀ hη ey ev

set_option maxHeartbeats 400000 in
/-- A forward continuation equal to the transported continuation has the
transported regular region. -/
theorem genericForward_regular (p₂ : Fwd) (hp₂ : p₂ = p')
    (z : unramifiedCharacters (DynamicOppositeStandardIntertwining.normCharacters ξ)) :
    z ∈ p₂.regularRegion ↔ f z ∈ p.regularRegion := by
  subst hp₂
  exact compactContinuationEqualPairReindex_regular χ ξ hξ K hK A B eB x₀ y₀ ξ η
    hx₀ hy₀ hξ hη ex ey eu ev hG hx₀K hy₀K hPK hOppK sq₀ sq₁
    (conditionalSquaredModulus ξ hRefl hCST hG) p z

set_option maxHeartbeats 400000 in
/-- A forward continuation equal to the transported continuation intertwines,
at a regular parameter, the source and target changes of compact coordinates
with the original continuation. -/
theorem genericForward_comp (p₂ : Fwd) (hp₂ : p₂ = p')
    (z : unramifiedCharacters (DynamicOppositeStandardIntertwining.normCharacters ξ))
    (hz : f z ∈ p.regularRegion) (hz' : z ∈ p₂.regularRegion) :
    (p₂.continuedOperator ⟨z, hz'⟩).comp (e₀).toLinearMap =
      (e₁).toLinearMap.comp (p.continuedOperator ⟨f z, hz⟩) := by
  subst hp₂
  exact compactContinuationEqualPairReindex_comp χ ξ hξ K hK A B eB x₀ y₀ ξ η
    hx₀ hy₀ hξ hη ex ey eu ev hG hx₀K hy₀K hPK hOppK sq₀ sq₁
    (conditionalSquaredModulus ξ hRefl hCST hG) p z hz hz'

set_option maxHeartbeats 400000 in
/-- A forward continuation equal to the transported continuation, followed by
evaluation at the identity, is intertwined along the source change of compact
coordinates with any operator that agrees with evaluation at the identity after
the original continuation. -/
theorem genericForward_intertwinesAlong (p₂ : Fwd) (hp₂ : p₂ = p')
    (z : unramifiedCharacters (DynamicOppositeStandardIntertwining.normCharacters ξ))
    (hz : f z ∈ p.regularRegion) (hz' : z ∈ p₂.regularRegion)
    (D : CompactInductionPicture (commonDecomposition χ x₀ hx₀) K A →ₗ[ℂ] A)
    (hD : (compactEvalLinear (commonDecomposition χ y₀ hy₀) K A 1).comp
      (p.continuedOperator ⟨f z, hz⟩) = D) :
    IntertwinesAlong (leviChange ξ χ hξ.symm) A B eB e₀ D
      ((compactPictureEvalOne (DynamicOppositeStandardIntertwining.oppositeDecomposition ξ) K
        B).comp (p₂.continuedOperator ⟨z, hz'⟩)) := by
  subst hD
  have h : IntertwinesAlong (leviChange ξ χ hξ.symm) A B eB e₁
      (compactEvalLinear (commonDecomposition χ y₀ hy₀) K A 1)
      (compactPictureEvalOne (DynamicOppositeStandardIntertwining.oppositeDecomposition ξ) K B) := by
    kexact dynamicCompactEvalLinear_intertwinesAlong χ y₀ hy₀ K A ξ η hξ
      (Dynamic.centralizer_inverseCocharacter ξ) ey ev B eB 1
  exact IntertwinesAlong.of_comp h (genericForward_comp χ ξ hξ K hK A B eB x₀ y₀ hx₀ hy₀
    ex ey eu ev hG hx₀K hy₀K hPK hOppK sq₀ sq₁ hRefl hCST p p₂ hp₂ z hz hz')

end GenericForward

section BranchCoefficient

open Filter _root_.Topology Langlands.Aubert.General Langlands.Haar Langlands.Plancherel
open WeylDescent WeylOrbits WeylSections InvariantComparison Langlands.Induction Langlands.Jacquet
open DynamicCommonLeviComposition DynamicCommonLeviCompact StandardIntertwining
open DynamicOppositeCanonicalScalar (ForwardContinuation)
open DynamicOppositeStandardIntertwining (normCharacters forwardFullDomainRegion parameterTransport)
open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviTensor (twistObject)
open ActualCommonLeviCompactTensor (compactTensorEquiv)
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open UnramifiedOperatorFamily

open private oppositeIndex oppositeParabolic compactOperatorAt
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm
open private branchParabolic_eq branchRadical_eq branchOppositeParabolic_eq
  branchOppositeRadical_eq branchLeviChange_symm branchSquaredModulus
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakBranchContinuation
open private weakExpansion_sourceIrreducible
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakJacquetBranchData

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  ActualCommonLeviV3.leviLocallyCompact
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)
  {t : RationalSemistandardTheta.{u, uV} a ha mu} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (A : Representatives a ha mu t) (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "hK" => (d t.1).isCompact
set_option hygiene false in
local notation "hPc" => C.centralizer_le t.1
set_option hygiene false in
local notation "g" => (compactPoint hPc K n : rationalPoints G)
set_option hygiene false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter (r).hom g 1
set_option hygiene false in
local notation "z" => unitaryParameter χg zg
set_option hygiene false in
local notation "Bg" => conjugateRepresentation (r).hom g
  (WeylComparison.dynamicInducing r A.val.obj)
set_option hygiene false in
local notation "Pbar" => oppositeParabolic C n
set_option hygiene false in
local notation "P'" => WeylComparison.targetParabolic r r' (d t.1) (d q) hPc n
  (C.sameCompact t.1 q)
set_option hygiene false in
local notation "hδ" => squaredModulus_of_centralSplitTorusCharacter χg i
  (C.presentation (oppositeIndex r')).cocharacter (Pbar).centralizer_eq
  (r').cocharacter (P').centralizer_eq centralSplitTorusCharacter hG hi
set_option hygiene false in
local notation "Domain" => pairFullDomainRegion χg K hK
  (Pbar).cocharacter (Pbar).centralizer_eq (P').cocharacter
set_option hygiene false in
local notation "Operator" => DynamicCommonLeviCompact.compactFamily χg hG K hK
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
  (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
set_option hygiene false in
local notation "ξ" => (r').oppositePresentation.hom
set_option hygiene false in
local notation "η" => Dynamic.inverseCocharacter ξ
set_option hygiene false in
local notation "hξ" => weakJacquetBranch_centralizer C n
set_option hygiene false in
local notation "hη" => (Dynamic.centralizer_inverseCocharacter ξ).trans hξ
set_option hygiene false in
local notation "B" => weakJacquetBranch C n A
set_option hygiene false in
local notation "dLevi" => DynamicOppositeStandardIntertwining.levi
set_option hygiene false in
local notation "X" => unramifiedCharacters (normCharacters ξ)
set_option hygiene false in
local notation "I" => (normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
  A.val.obj
set_option hygiene false in
local notation "J" => normalizedInductionFunctor (DynamicOppositeStandardIntertwining.decomposition ξ)
  (DynamicOppositeStandardIntertwining.radical_isClosed ξ)
set_option hygiene false in
local notation "ψ" => (Pbar).cocharacter
set_option hygiene false in
local notation "hψ" => (Pbar).centralizer_eq
set_option hygiene false in
local notation "hψK" => (Pbar).iwasawa
set_option hygiene false in
local notation "eP" => branchParabolic_eq C n
set_option hygiene false in
local notation "eU" => branchRadical_eq C n
set_option hygiene false in
local notation "eQ" => branchOppositeParabolic_eq C n
set_option hygiene false in
local notation "eV" => branchOppositeRadical_eq C n
set_option hygiene false in
local notation "eL" => leviChange ξ χg (hξ).symm
set_option hygiene false in
local notation "hM" => congrArg (fun L : SubgroupFunctor G =>
  L.carrier (Over.mk (𝟙 (Spec (CommRingCat.of F))))) hξ
set_option hygiene false in
local notation "Eb" => SmoothRep.pullbackEquivOfEq eL (leviChange χg ξ hξ).symm
  (branchLeviChange_symm C n).symm Bg
set_option hygiene false in
local notation "eB" => weakJacquetBranchDualEquiv C n A
set_option hygiene false in
local notation "comp" => compactPictureEqualPairReindex χg ξ hξ K Bg B Eb ψ ξ hψ (rfl.trans hξ)
  eP eU
set_option hygiene false in
local notation "compDual" => compactPictureEqualPairReindex χg ξ hξ K (Bg).contragredient
  (B).contragredient eB ψ ξ hψ (rfl.trans hξ) eP eU
set_option hygiene false in
local notation "Ct" => compactTensorEquiv χg hG K hK ψ hψ hψK Bg z
set_option hygiene false in
local notation "Dop" => (compactEvalLinear (commonDecomposition χg (P').cocharacter
  (P').centralizer_eq) K (Bg).contragredient 1).comp
  (compactOperatorAt χg ψ hψ hG K hK hψK (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
    (Bg).contragredient z⁻¹)

variable
  (hPK : ∀ g₀ : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic ξ,
    ∃ k : K, g₀ = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppK : ∀ g₀ : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic η,
    ∃ k : K, g₀ = (p : rationalPoints G) * (k : rationalPoints G))

/-- The two Levi coordinates of the branch representation give the same
pairing. -/
theorem weakBranch_preservesPairing :
    PreservesPairing eL Bg B Eb eB :=
  preservesPairing_pullbackEquivOfEq eL (leviChange χg ξ hξ).symm
    (branchLeviChange_symm C n).symm Bg eB
    (weakJacquetBranchDualEquiv_preservesEvaluation C n A)

/-- The trivial unitary parameter has trivial unramified character. -/
theorem weakBranch_trivialTransport :
    (parameterTransport χg z).val.toMonoidHom = 1 := by
  rw [trivialParameter_eq_one C n, map_one]
  rfl

set_option hygiene false in
local notation "transp" => compactContinuationParameterEquiv χg ξ hξ
set_option hygiene false in
local notation "Fwd" => ForwardContinuation ξ relativeRootReflectionExistence
  centralSplitTorusCharacter hG K hK hPK hOppK (B).contragredient

/-- The forward dual continuation on the branch transported from a continuation
of the selected dual operator on the conjugate representation. -/
def branchForward (p₀ : RationalOperatorContinuationData (Domain (Bg).contragredient)
    (Operator (Bg).contragredient)) : Fwd :=
  compactContinuationEqualPairReindex χg ξ hξ K hK (Bg).contragredient (B).contragredient eB
    (Pbar).cocharacter (P').cocharacter ξ η (Pbar).centralizer_eq (P').centralizer_eq hξ hη
    eP eQ eU eV hG (Pbar).iwasawa (P').iwasawa hPK hOppK hδ (branchSquaredModulus C n hi)
    (DynamicOppositeStandardIntertwining.conditionalSquaredModulus ξ relativeRootReflectionExistence
      centralSplitTorusCharacter hG) p₀

set_option hygiene false in
local notation "Qn" => (compactPictureEvalOne
  (DynamicOppositeStandardIntertwining.oppositeDecomposition ξ) K (B).contragredient).comp
  ((branchForward C n A hi hPK hOppK p₀).continuedOperator ⟨(1 : X)⁻¹, hp⟩)

set_option maxHeartbeats 400000 in
/-- Regularity at one of the original continuation gives regularity of the
branch continuation at the trivial parameter. -/
theorem branchForward_regular_one
    (p₀ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (h₁ : (1 : unramifiedCharacters (normCharacters χg)) ∈ p₀.regularRegion) :
    (1 : X)⁻¹ ∈ (branchForward C n A hi hPK hOppK p₀).regularRegion := by
  have hfz : transp (1 : X)⁻¹ ∈ p₀.regularRegion := by
    rw [inv_one, map_one]
    exact h₁
  exact (genericForward_regular χg ξ hξ K hK (Bg).contragredient (B).contragredient eB
    (Pbar).cocharacter (P').cocharacter (Pbar).centralizer_eq (P').centralizer_eq eP eQ eU eV hG
    (Pbar).iwasawa (P').iwasawa hPK hOppK hδ (branchSquaredModulus C n hi)
    relativeRootReflectionExistence centralSplitTorusCharacter p₀
    (branchForward C n A hi hPK hOppK p₀) rfl (1 : X)⁻¹).mpr hfz

set_option maxHeartbeats 400000 in
/-- Regularity at one of the original continuation is regularity at the
transported inverse trivial parameter. -/
theorem weakBranchOriginal_regular_transp
    (p₀ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (h₁ : (1 : unramifiedCharacters (normCharacters χg)) ∈ p₀.regularRegion) :
    transp (1 : X)⁻¹ ∈ p₀.regularRegion := by
  rw [inv_one, map_one]
  exact h₁

set_option maxHeartbeats 400000 in
/-- The transported inverse trivial parameter is the inverse of the trivial
unitary parameter. -/
theorem weakBranch_transp_inv_one : transp (1 : X)⁻¹ = (z)⁻¹ := by
  rw [trivialParameter_eq_one C n, inv_one, inv_one, map_one]

set_option maxHeartbeats 400000 in
/-- At a regular parameter equal to the inverse trivial parameter, evaluation at
the identity after the original continuation is the selected dual operator. -/
theorem weakBranchOriginal_evalOne
    (p₀ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (ζ : unramifiedCharacters (normCharacters χg)) (hζ : ζ ∈ p₀.regularRegion)
    (hζz : ζ = (z)⁻¹) :
    (compactEvalLinear (commonDecomposition χg (P').cocharacter (P').centralizer_eq) K
      (Bg).contragredient 1).comp (p₀.continuedOperator ⟨ζ, hζ⟩) = Dop := by
  subst hζz
  exact (congrArg (fun T => (compactEvalLinear (commonDecomposition χg (P').cocharacter
    (P').centralizer_eq) K (Bg).contragredient 1).comp T)
    (weakBranchOriginal_operatorAt C n A hi p₀ ⟨_, hζ⟩)).symm

set_option maxHeartbeats 400000 in
/-- The forward dual continuation on the branch at the trivial parameter,
followed by evaluation at the identity, is intertwined with the selected dual
operator on the conjugate representation along the dual reindexing. -/
theorem weakBranch_dualIntertwines
    (p₀ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (h₁ : (1 : unramifiedCharacters (normCharacters χg)) ∈ p₀.regularRegion)
    (hp : (1 : X)⁻¹ ∈ (branchForward C n A hi hPK hOppK p₀).regularRegion) :
    IntertwinesAlong eL (Bg).contragredient (B).contragredient eB compDual (Dop) (Qn) :=
  genericForward_intertwinesAlong χg ξ hξ K hK (Bg).contragredient (B).contragredient eB
    (Pbar).cocharacter (P').cocharacter (Pbar).centralizer_eq (P').centralizer_eq eP eQ eU eV hG
    (Pbar).iwasawa (P').iwasawa hPK hOppK hδ (branchSquaredModulus C n hi)
    relativeRootReflectionExistence centralSplitTorusCharacter p₀
    (branchForward C n A hi hPK hOppK p₀) rfl (1 : X)⁻¹
    (weakBranchOriginal_regular_transp C n A hi p₀ h₁) hp (Dop)
    (weakBranchOriginal_evalOne C n A hi p₀ _ (weakBranchOriginal_regular_transp C n A hi p₀ h₁)
      (weakBranch_transp_inv_one C n))

set_option maxHeartbeats 400000 in
/-- A normalized induction of the trivial twist of the branch that is equivalent
to the induced representation of a normalizer-regular representative is
irreducible. -/
theorem weakBranch_irreducible (hA : IsNormalizerRegular A.val.obj)
    (E : (I).representation.Equiv ((J).obj (twistObject ξ 1 B)).representation) :
    ((J).obj (twistObject ξ 1 B)).IsIrreducible :=
  (isIrreducible_iff_of_equiv E).mp (weakExpansion_sourceIrreducible C A hA)


include hi in
set_option maxHeartbeats 400000 in
/-- The weak branch coefficient as a Levi coefficient of the conjugate
representation: the coefficient of the branch compact picture of the right
translate by `x` of an ambient coefficient tensor, paired by evaluation at the
identity with the forward dual continuation at the trivial parameter, equals at
the matching Levi point the coefficient of the extension at `x` of the compact
tensor of any actual fibre vector with the same coefficient, paired through the
selected dual operator. -/
theorem weakBranchCoefficient_eq_levi (hA : IsNormalizerRegular A.val.obj)
    (p₀ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (h₁ : (1 : unramifiedCharacters (normCharacters χg)) ∈ p₀.regularRegion)
    (hp : (1 : X)⁻¹ ∈ (branchForward C n A hi hPK hOppK p₀).regularRegion)
    (hB : (twistObject ξ 1 B).IsAdmissible)
    (E : (I).representation.Equiv ((J).obj (twistObject ξ 1 B)).representation)
    (Dg : LeviNormalization χg Bg)
    (u : ActualCommonLeviTensor.coefficientFiber χg ψ hψ Bg z) (w : CoefficientTensor (I))
    (hu : ActualConjugateLeviCoherence.coefficientMap χg hG Bg Dg K hK Pbar zg u =
      coefficientTensorMap (I) w)
    (mξ : dLevi ξ) (x : rationalPoints G) :
    coefficientTensorMap B
      (TensorProduct.map (compactPictureEvalOne (DynamicOppositeStandardIntertwining.decomposition ξ)
        K B) (Qn)
        (RationalDynamicSource.compactCellCoefficientPicture ξ hG K hK hPK B 1 hB (I) E
          (coefficientTensorAction (I) (x, 1) w))) mξ =
      coefficientTensorMap Bg
        (TensorProduct.map (dynamicCompactExtensionEval χg ψ hψ hG K hK hψK Bg z x) (Dop) (Ct u))
        (eL mξ) := by
  have hAdm : (twistObject χg z Bg).IsAdmissible :=
    genericBranch_unitaryTwist_admissible χg Bg Dg zg
  have hc : compactFiberCoefficient χg ψ hψ hG K hK hψK Bg z hAdm (Ct u) =
      coefficientTensorMap (I) w :=
    (genericBranch_compactFiberCoefficient χg hG K hK Bg Pbar Dg zg hAdm u).trans hu
  kexact genericBranch_coefficient_eq χg ψ hψ hG K hK hψK Bg z ξ hξ eP eU hPK B Eb eB (I)
    hAdm hB E (Dop) (Qn) u w x mξ (weakBranch_trivialTransport C n)
    (weakBranch_preservesPairing C n A) (weakBranch_irreducible C n A hA E)
    (weakBranch_dualIntertwines C n A hi hPK hOppK p₀ h₁ hp) hc

include hi in
set_option maxHeartbeats 400000 in
/-- **The weak branch coefficient as a Weyl summand integrand.** The coefficient
of the branch compact picture of the right translate by `x` of an ambient
coefficient tensor, paired by evaluation at the identity with the forward dual
continuation at the trivial parameter, equals at matching Levi points the
opposite integrand of any actual fibre vector with the same coefficient. -/
theorem weakBranchCoefficient_eq_oppositeIntegrand (hA : IsNormalizerRegular A.val.obj)
    (p₀ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (h₁ : (1 : unramifiedCharacters (normCharacters χg)) ∈ p₀.regularRegion)
    (hp : (1 : X)⁻¹ ∈ (branchForward C n A hi hPK hOppK p₀).regularRegion)
    (hB : (twistObject ξ 1 B).IsAdmissible)
    (E : (I).representation.Equiv ((J).obj (twistObject ξ 1 B)).representation)
    (Dg : LeviNormalization χg Bg)
    (u : ActualCommonLeviTensor.coefficientFiber χg ψ hψ Bg z) (w : CoefficientTensor (I))
    (hu : ActualConjugateLeviCoherence.coefficientMap χg hG Bg Dg K hK Pbar zg u =
      coefficientTensorMap (I) w)
    (mξ : dLevi ξ) (mχ : dLevi χg) (hm : (mξ : rationalPoints G) = mχ) (x : rationalPoints G) :
    coefficientTensorMap B
      (TensorProduct.map (compactPictureEvalOne (DynamicOppositeStandardIntertwining.decomposition ξ)
        K B) (Qn)
        (RationalDynamicSource.compactCellCoefficientPicture ξ hG K hK hPK B 1 hB (I) E
          (coefficientTensorAction (I) (x, 1) w))) mξ =
      oppositeIntegrand χg hG K hK Pbar P' hδ Bg z u mχ x :=
  (weakBranchCoefficient_eq_levi C n A hi hPK hOppK hA p₀ h₁ hp hB E Dg u w hu mξ x).trans
    ((congrArg (fun m => coefficientTensorMap Bg
      (TensorProduct.map (dynamicCompactExtensionEval χg ψ hψ hG K hK hψK Bg z x) (Dop) (Ct u))
        m) (genericBranch_leviChange_eq χg ξ hξ mξ mχ hm)).trans
      (genericBranch_oppositeIntegrand χg hG K hK Bg z x Pbar P' hδ u mχ).symm)

end BranchCoefficient

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
