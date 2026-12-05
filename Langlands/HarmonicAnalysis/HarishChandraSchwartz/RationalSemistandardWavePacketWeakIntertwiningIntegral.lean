import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningInputs
import Langlands.Representation.Plancherel.OppositeIntertwiningHermitianAdjunction
import Langlands.Representation.Plancherel.OppositeIntertwiningDualAdjunction
import Langlands.Representation.Plancherel.StandardIntertwiningAmbientTwist
import Langlands.Representation.Plancherel.DynamicOppositeContinuedTests

/-! # The radical integral of one Weyl summand of the weak term -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.Induction Langlands.HarmonicAnalysis

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open DynamicCommonLeviComposition DynamicOppositeStandardIntertwining
open private compactOperatorAt oppositeCoefficient compactOperatorIdentityEval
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

section TrivialQuotient

open StandardIntertwining OppositeIntertwiningHermitianAdjunction MeasureTheory.Measure

/-- To integrate a family of linear functionals on a tensor product against a fixed
functional, it suffices to treat pure tensors. -/
theorem integral_tensor_of_tmul {M N X : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [MeasurableSpace X] {ν : Measure X} (L : X → M ⊗[ℂ] N →ₗ[ℂ] ℂ)
    (R : M ⊗[ℂ] N →ₗ[ℂ] ℂ)
    (h : ∀ a b, Integrable (fun x => L x (a ⊗ₜ b)) ν ∧ ∫ x, L x (a ⊗ₜ b) ∂ν = R (a ⊗ₜ b))
    (t : M ⊗[ℂ] N) : Integrable (fun x => L x t) ν ∧ ∫ x, L x t ∂ν = R t := by
  induction t using TensorProduct.inductionOn with
  | tmul a b => exact h a b
  | add t₁ t₂ h₁ h₂ =>
    simp only [map_add]
    exact ⟨h₁.1.add h₂.1, by rw [integral_add h₁.1 h₂.1, h₁.2, h₂.2]⟩

end TrivialQuotient

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

local notation "Rad" => DynamicOppositeStandardIntertwining.radical
local notation "Par" => DynamicOppositeStandardIntertwining.parabolic

section Summand

local instance radicalLocallyCompact (ψ : Cochar) : LocallyCompactSpace (Rad ψ) :=
  (DynamicOppositeStandardIntertwining.radical_isClosed ψ).locallyCompactSpace

local instance radicalSecondCountable (ψ : Cochar) : SecondCountableTopology (Rad ψ) :=
  TopologicalSpace.Subtype.secondCountableTopology (Rad ψ : Set (rationalPoints G))

open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviTensor (coefficientFiber dualInductionEquiv tensorEquiv twistObject)

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (P P' : ParabolicPresentation χ K)
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ P.cocharacter P.centralizer_eq) (DynamicOppositeStandardIntertwining.radical_isClosed P.cocharacter)
    (commonDecomposition χ P'.cocharacter P'.centralizer_eq) (DynamicOppositeStandardIntertwining.radical_isClosed P'.cocharacter))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))

/-- **Waldspurger VI.4.1(ii), equation (9), for one summand.** Let `z * tw` lie in the full
convergence domain of the standard integral from the parabolic of `P` to that of `P'`, whose
radicals meet trivially. Let `δε` be a function on the radical `U'` of `P'` with
`δε(u) = tw(m_P(p))` whenever `u = p k` with `p` in the parabolic of `P` and `k ∈ K`. Then
`u ↦ δε(u) · oppositeIntegrand z w m u` is integrable on `U'` for its intrinsic Haar measure,
and its integral is the opposite coefficient with first parameter `z * tw`. -/
theorem integral_oppositeIntegrand (z tw : unramifiedCharacters (normCharacters χ))
    (hz : z * tw ∈ pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A)
    (hbot : Rad P.cocharacter ⊓ Rad P'.cocharacter = ⊥)
    (δε : Rad P'.cocharacter → ℂ)
    (hδε : ∀ (u : Rad P'.cocharacter) (p : Par P.cocharacter) (k : K),
      (u : rationalPoints G) = (p : rationalPoints G) * (k : rationalPoints G) →
      δε u = (((parameterTransport χ tw).val
        ((commonDecomposition χ P.cocharacter P.centralizer_eq).projection p) : ℂˣ) : ℂ))
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A z)
    (m : DynamicOppositeStandardIntertwining.levi χ) :
    Integrable (fun u : Rad P'.cocharacter =>
        δε u * oppositeIntegrand χ hG K hK P P' hδ A z w m u)
      (radicalHaar P'.cocharacter K hK) ∧
    ∫ u, δε u * oppositeIntegrand χ hG K hK P P' hδ A z w m u
        ∂(radicalHaar P'.cocharacter K hK) =
      oppositeCoefficient χ hG K hK P P' hδ A z (z * tw) w m := by
  classical
  let d := commonDecomposition χ P.cocharacter P.centralizer_eq
  let hU := DynamicOppositeStandardIntertwining.radical_isClosed P.cocharacter
  let second := oppositeDualValue χ hG K hK P P' hδ A z
  let first := compactOperatorIdentityEval χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A z (z * tw)
  let μU := radicalHaar P'.cocharacter K hK
  let L : Rad P'.cocharacter → _ →ₗ[ℂ] ℂ := fun u => δε u •
    ((LocallyConstant.evalₗ ℂ m).comp ((coefficientTensorMap A).comp
      (TensorProduct.map (inducedEvalAt χ K P A z u) second)))
  let R := (LocallyConstant.evalₗ ℂ m).comp ((coefficientTensorMap A).comp
      (TensorProduct.map first second))
  refine integral_tensor_of_tmul L R (fun f f' => ?_)
    ((tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z).symm w)
  let X' : SmoothDual A.representation := second f'
  let ℓ : SmoothDual A.representation := smoothContragredient A.representation m⁻¹ X'
  have hℓ (a : A) : ℓ.val a = X'.val (A.representation m a) := by
    change X'.val (A.representation m⁻¹⁻¹ a) = _
    rw [inv_inv]
  let zt : pairFullDomainRegion χ K hK P.cocharacter P.centralizer_eq P'.cocharacter A :=
    ⟨z * tw, hz⟩
  let E := DynamicCommonLeviCompact.compactEquiv χ hG K hK P.cocharacter P.centralizer_eq
    P.iwasawa
  let φ := E z A f
  have hspec := DynamicCommonLeviCompact.compactFamily_spec χ hG K hK P.cocharacter
    P.centralizer_eq P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A zt φ
  have hv := Langlands.Plancherel.DynamicOppositeContinuedTests.weakIntegral_at_one d hU
    (DynamicOppositeStandardIntertwining.radical_isClosed P'.cocharacter) hbot
    (OppositeIntertwiningHermitianAdjunction.sourceIntersectionHaar_univ K hK _ _ _ _ hbot)
    (pairQuotientMeasure_isCompatible K hK P.cocharacter P'.cocharacter) _ _ hspec
  have hv' := (SmoothWeakIntegral.hasIntegral_twist_iff A.representation μU _
    (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ (z * tw)))).mp hv
  obtain ⟨hint, heq⟩ := hv' ℓ
  -- the twisted extension of `φ` is the extension at `z` multiplied by `δε`
  have hpt (u : Rad P'.cocharacter) : L u (f ⊗ₜ f') =
      ℓ.val (eval _ _ ((E (z * tw) A).symm φ) (u : rationalPoints G)) := by
    obtain ⟨p, k, hu⟩ := P.iwasawa (u : rationalPoints G)
    have hF : eval _ _ ((E (z * tw) A).symm φ) ((p : rationalPoints G) * (k : rationalPoints G)) =
        Aubert.General.inducingRepresentation d hU (twistObject χ (z * tw) A) p
          (eval _ _ φ k) :=
      unramifiedLeviInductionCompactEquiv_symm_mul _ _ _ _ _ _ _ _ _ _ _ _ φ p k
    have hf : eval _ _ f ((p : rationalPoints G) * (k : rationalPoints G)) =
        Aubert.General.inducingRepresentation d hU (twistObject χ z A) p (eval _ _ φ k) := by
      conv_lhs => rw [← (E z A).symm_apply_apply f]
      exact unramifiedLeviInductionCompactEquiv_symm_mul _ _ _ _ _ _ _ _ _ _ _ _ φ p k
    have hvec : eval _ _ ((E (z * tw) A).symm φ) (u : rationalPoints G) =
        δε u • eval _ _ f (u : rationalPoints G) := by
      rw [hu, hF, hf, hδε u p k hu]
      change ((HaarModulus.closedHalfCharacter (Rad P.cocharacter) hU (Par P.cocharacter)
          d.le_normalizer p : ℂˣ) : ℂ) •
        ((((parameterTransport χ (z * tw)).val (d.projection p) : ℂˣ) : ℂ) •
          A.representation (d.projection p) (eval _ _ φ k)) =
        (((parameterTransport χ tw).val (d.projection p) : ℂˣ) : ℂ) •
          (((HaarModulus.closedHalfCharacter (Rad P.cocharacter) hU (Par P.cocharacter)
            d.le_normalizer p : ℂˣ) : ℂ) •
          ((((parameterTransport χ z).val (d.projection p) : ℂˣ) : ℂ) •
            A.representation (d.projection p) (eval _ _ φ k)))
      have hmul : (((parameterTransport χ (z * tw)).val (d.projection p) : ℂˣ) : ℂ) =
          (((parameterTransport χ z).val (d.projection p) : ℂˣ) : ℂ) *
            (((parameterTransport χ tw).val (d.projection p) : ℂˣ) : ℂ) := by
        rw [map_mul (parameterTransport χ)]
        rfl
      rw [hmul, smul_smul, smul_smul, smul_smul]
      congr 1
      ring
    change δε u * X'.val (A.representation m (eval _ _ f (u : rationalPoints G))) = _
    rw [hℓ]
    refine Eq.trans ?_ (congrArg (fun a : A => X'.val (A.representation m a)) hvec).symm
    have key (c : ℂ) (v : A) :
        X'.val (A.representation m (c • v)) = c * X'.val (A.representation m v) := by
      rw [map_smul, map_smul, smul_eq_mul]
    exact (key (δε u) _).symm
  have hR : R (f ⊗ₜ f') =
      ℓ.val (eval _ _ ((DynamicCommonLeviCompact.compactEquiv χ hG K hK P'.cocharacter
        P'.centralizer_eq P'.iwasawa (z * tw) A).symm
          (DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter P.centralizer_eq
            P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A zt φ)) 1) := by
    change X'.val (A.representation m (first f)) = _
    rw [hℓ]
    congr 2
    change eval _ _ (compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
      P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A (z * tw) φ) (1 : K) = _
    rw [show compactOperatorAt χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
      P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A (z * tw) =
        DynamicCommonLeviCompact.compactFamily χ hG K hK P.cocharacter P.centralizer_eq
          P.iwasawa P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A zt from dite_eq_left hz]
    exact (congrArg (fun g => Induction.eval _ _ g (1 : K))
      ((DynamicCommonLeviCompact.compactEquiv χ hG K hK P'.cocharacter P'.centralizer_eq
        P'.iwasawa (z * tw) A).apply_symm_apply _)).symm
  rw [funext hpt, hR]
  exact ⟨hint, heq⟩

end Summand

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
