import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularOperator
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierFiberTransportProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionCharts
import Langlands.Representation.Plancherel.ActualCommonLeviCompactTensorNorm
import Langlands.Representation.Plancherel.ActualConjugateLeviCompactChartFramework

/-! # Evaluation of the compact tensor at the two identities -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open DynamicCommonLeviComposition
open DynamicOppositeStandardIntertwining (normCharacters leviNormCharacters parameterTransport)
open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviTensor (coefficientFiber twistObject)
open ActualCommonLeviCompactTensor (compactFiber compactTensorEquiv)
open ActualCommonLeviV3 (compactProductTensorEquiv unitaryParameter)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open ActualConjugateLeviCoherence (compactEval compactEval_compactTensorEquiv fiberEval untwistValue)
open TranslatedCoefficientValue (conjugateValue)

open private compactProductTensorEquiv_tmul_eval
  from Langlands.Representation.Plancherel.ActualCommonLeviCompactTensorNorm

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

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

local notation "dynamicLevi" => DynamicOppositeStandardIntertwining.levi

section Compact

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (P : ParabolicPresentation χ K)
  (A : SmoothRep.{0, u, uV} ℂ (dynamicLevi χ))

/-- Evaluating the compact tensor at the identities agrees with the product
compact evaluation followed by the same Levi coefficient. -/
theorem compactOppositeCoefficientAt_eq_coefficientTensorMap
    (v : compactFiber χ K P.cocharacter P.centralizer_eq A) (m : dynamicLevi χ) :
    compactOppositeCoefficientAt χ K P A m v =
      coefficientTensorMap A (compactEval hG K hK χ P.cocharacter
        P.centralizer_eq P.iwasawa A v 1) m := by
  let e := compactEvalLinear (commonDecomposition χ P.cocharacter P.centralizer_eq) K A 1
  let eDual : _ →ₗ[ℂ] SmoothDual A.representation :=
    compactEvalLinear (commonDecomposition χ P.cocharacter P.centralizer_eq) K A.contragredient 1
  let E : compactFiber χ K P.cocharacter P.centralizer_eq A →ₗ[ℂ] CoefficientTensor A :=
    (FiniteProductTensorBijective.evalLinear _ _ (1 : K.prod K)).comp
      (compactProductTensorEquiv χ hG A K hK P.cocharacter P.centralizer_eq P.iwasawa).toLinearMap
  have h : E = TensorProduct.map e eDual := by
    apply TensorProduct.ext'
    intro f ℓ
    change compactEval hG K hK χ P.cocharacter P.centralizer_eq P.iwasawa A (f ⊗ₜ[ℂ] ℓ) 1 =
      TensorProduct.map e eDual (f ⊗ₜ[ℂ] ℓ)
    rw [TensorProduct.map_tmul]
    exact compactProductTensorEquiv_tmul_eval χ hG A K hK P.cocharacter
      P.centralizer_eq P.iwasawa f ℓ 1
  exact congrArg (fun t : CoefficientTensor A => coefficientTensorMap A t m)
    (DFunLike.congr_fun h.symm v)

/-- The value in the twisted induced fiber is the compact coefficient
multiplied by the value of the unramified character at the Levi element. -/
theorem coefficientTensorMap_fiberEval_eq_compactOppositeCoefficientAt
    (z : unramifiedCharacters (normCharacters χ))
    (v : coefficientFiber χ P.cocharacter P.centralizer_eq A z) (m : dynamicLevi χ) :
    coefficientTensorMap (twistObject χ z A)
        (fiberEval χ P.cocharacter P.centralizer_eq A z v (1, 1)) m =
      ((parameterTransport χ z).val m : ℂ) * compactOppositeCoefficientAt χ K P A m
        (compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z v) := by
  have h := compactEval_compactTensorEquiv hG K hK χ P.cocharacter
    P.centralizer_eq P.iwasawa A z v (1 : K.prod K)
  have he := compactOppositeCoefficientAt_eq_coefficientTensorMap χ hG K hK P A
    (compactTensorEquiv χ hG K hK P.cocharacter P.centralizer_eq P.iwasawa A z v) m
  exact (coefficientTensorMap_twist (leviNormCharacters χ) (parameterTransport χ z) A
    (fiberEval χ P.cocharacter P.centralizer_eq A z v (1, 1)) m).trans
      (congrArg (fun s : ℂ => ((parameterTransport χ z).val m : ℂ) * s)
        ((congrArg (fun t : CoefficientTensor A => coefficientTensorMap A t m) h.symm).trans he.symm))

end Compact

section Conjugation

variable {H : Type u} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H] {M N : Subgroup H}
  (g : H) (hMN : ∀ x : H, x ∈ N ↔ g⁻¹ * x * g ∈ M)
  (A : SmoothRep.{0, u, uV} ℂ M)

/-- Conjugating a coefficient tensor reads the same coefficient at the
inverse conjugate of the Levi point. -/
theorem coefficientTensorMap_conjugateValue (v : CoefficientTensor A) (m : N) :
    coefficientTensorMap ((conjugationFunctor g hMN).obj A) (conjugateValue g hMN A v) m =
      coefficientTensorMap A v (conjugationEquiv g hMN m) := by
  induction v using TensorProduct.inductionOn with
  | tmul v ℓ =>
    change coefficientTensorMap ((conjugationFunctor g hMN).obj A)
      ((TensorProduct.congr (LinearEquiv.refl ℂ A)
        (CoefficientConjugation.conjugateDualEquiv g hMN A).toLinearEquiv) (v ⊗ₜ[ℂ] ℓ)) m = _
    rw [TensorProduct.congr_tmul]
    exact CoefficientConjugation.conjugateDualEquiv_apply g hMN A ℓ
      (A.representation (conjugationEquiv g hMN m) v)
  | add v w hv hw => simp only [map_add, LocallyConstant.add_apply, hv, hw]

end Conjugation

section Intrinsic

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : S.toGrp ⟶ G} {q : SemistandardSpectralIndex i}

set_option hygiene false in
local notation "induced" => productInducedCoefficientObject (decomposition q) (isClosed_radical q)

set_option hygiene false in
local notation "value" A => FiniteProductTensorBijective.evalLinear ((parabolic q).prod (parabolic q))
  (inducingRepresentation ((decomposition q).prod (decomposition q))
    ((isClosed_radical q).prod (isClosed_radical q)) (productLeviObject A (A).contragredient))
  ((1, 1) : rationalPoints G × rationalPoints G)

private theorem intrinsicCoefficient_transport
    {A B : SmoothRep.{0, u, uV} ℂ (levi q)}
    (e : A.representation.Equiv B.representation) (w : induced A) (m : levi q) :
    coefficientTensorMap B
        ((value B) (productInducedCoefficientTransport (decomposition q) (isClosed_radical q) e w)) m =
      coefficientTensorMap A ((value A) w) m := by
  have he := productInducedCoefficientTransport_eval
    (decomposition q) (isClosed_radical q) e w (1, 1)
  exact (congrArg (fun t : CoefficientTensor B => coefficientTensorMap B t m) he).trans
    (DFunLike.congr_fun (coefficientTensorMap_congr e ((value A) w)) m)

variable {hG : IsConnectedReductive G}
  (r' : CocharacterPresentation hG q) (d' : CompactData q)
  (χ : Cochar) (hc : Dynamic.centralizer χ = q.levi)
  (A : SmoothRep.{0, u, uV} ℂ (dynamicLevi χ))

set_option hygiene false in
local notation "D" => commonDecomposition χ r'.hom (r'.levi_eq.trans hc.symm)

private theorem intrinsicCoefficient_fiberEquiv
    (v : leviProductInducedCoefficientObject D (DynamicOppositeStandardIntertwining.radical_isClosed
      r'.hom) A) (m : levi q) :
    coefficientTensorMap (CoefficientFiber.intrinsicInducing χ hc A)
        ((value (CoefficientFiber.intrinsicInducing χ hc A))
          (CoefficientFiber.fiberEquiv r' d' χ hc A v)) m =
      coefficientTensorMap A
        (Induction.eval _ (leviInflatedInducingRepresentation ((D).prod D)
          ((DynamicOppositeStandardIntertwining.radical_isClosed r'.hom).prod
            (DynamicOppositeStandardIntertwining.radical_isClosed r'.hom))
          (productLeviObject A A.contragredient)) v (1, 1))
        (conjugationEquiv 1 (CoefficientFiber.leviMembership χ hc) m) := by
  have h := CoefficientFiber.fiberEquiv_eval r' d' χ hc A v (1, 1)
  exact (congrArg (fun t : CoefficientTensor (CoefficientFiber.intrinsicInducing χ hc A) =>
    coefficientTensorMap (CoefficientFiber.intrinsicInducing χ hc A) t m) h).trans
      (coefficientTensorMap_conjugateValue 1 (CoefficientFiber.leviMembership χ hc) A _ m)

end Intrinsic

section Target

open WeylOrbits

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i} {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi) (n : CompactLift (p := p) (q := q) hP d.compact)
  (hK : d'.compact = d.compact) (A : SmoothRep.{0, u, uV} ℂ (levi p))

set_option hygiene false in
local notation "g" => (compactPoint hP d.compact n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (r.hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "hc" => conjugateAnchor_eq hP d.compact n r.hom r.levi_eq
set_option hygiene false in
local notation "Bg" => conjugateRepresentation r.hom g (WeylComparison.dynamicInducing r A)
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter r.hom g 1
set_option hygiene false in
local notation "z" => unitaryParameter χg zg
set_option hygiene false in
local notation "Az" => twistObject χg z Bg
set_option hygiene false in
local notation "Ag" =>
  (conjugationFunctor g (WeylOrbits.conjugationMembership hP d.compact n)).obj A
set_option hygiene false in
local notation "P'" => WeylComparison.targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "mχ" => conjugationEquiv 1 (CoefficientFiber.leviMembership χg hc)
set_option hygiene false in
local notation "ev" => FiniteProductTensorBijective.evalLinear ((parabolic q).prod (parabolic q))
  (inducingRepresentation ((decomposition q).prod (decomposition q))
    ((isClosed_radical q).prod (isClosed_radical q)) (productLeviObject Ag (Ag).contragredient))
  ((1, 1) : rationalPoints G × rationalPoints G)

/-- The intrinsic target fiber gives the same Levi coefficient at the two
identities as the compact chart at the conjugate of the unit parameter. -/
theorem coefficientTensorMap_targetFiberEquiv_eval
    (v : ActualCommonLeviCoherence.fiber χg Bg d.compact P' zg) (m : levi q) :
    coefficientTensorMap Ag (ev (WeylComparison.targetFiberEquiv r r' d d' hP n A v)) m =
      compactOppositeCoefficientAt χg d.compact P' Bg (mχ m)
        (compactTensorEquiv χg hG d.compact d.isCompact
          (P').cocharacter (P').centralizer_eq (P').iwasawa Bg z v) := by
  obtain ⟨e, he⟩ := WeylComparison.targetFiberEquiv_eq r r' d d' hP n A
  let c : productInducedCoefficientObject (decomposition q) (isClosed_radical q) Ag → ℂ :=
    fun w => coefficientTensorMap Ag (ev w) m
  change c (WeylComparison.targetFiberEquiv r r' d d' hP n A v) = _
  have hRewrite := congrArg c (DFunLike.congr_fun he v)
  have hTransport := intrinsicCoefficient_transport e (CoefficientFiber.fiberEquiv r' d' χg hc Az v) m
  have hIntrinsic := intrinsicCoefficient_fiberEquiv r' d' χg hc Az v m
  have hCompact := coefficientTensorMap_fiberEval_eq_compactOppositeCoefficientAt
    χg hG d.compact d.isCompact P' Bg z v (mχ m)
  have hOne : ((parameterTransport χg z).val (mχ m) : ℂ) = 1 := by
    have hz : z = 1 :=
      (congrArg (unitaryParameter χg) (map_one (unitaryConjugateParameter r.hom g))).trans
        (map_one (unitaryParameter χg))
    have ht := (congrArg (parameterTransport χg) hz).trans (map_one (parameterTransport χg))
    exact congrArg (fun θ => ((θ.val (mχ m)) : ℂ)) ht
  have hCancel := (congrArg (· * compactOppositeCoefficientAt χg d.compact P' Bg (mχ m)
      (compactTensorEquiv χg hG d.compact d.isCompact (P').cocharacter (P').centralizer_eq
        (P').iwasawa Bg z v)) hOne).trans (one_mul _)
  exact hRewrite.trans (hTransport.trans (hIntrinsic.trans (hCompact.trans hCancel)))

end Target

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
