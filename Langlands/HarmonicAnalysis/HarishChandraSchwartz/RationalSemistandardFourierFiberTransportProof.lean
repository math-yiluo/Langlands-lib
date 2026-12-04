import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierCovariance
import Langlands.Representation.Plancherel.ActualConjugateLeviTranslationPreservation
import Langlands.Representation.Plancherel.TranslatedCoefficientInverse
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardFourierDegreeTransport

/-! # V.3.1 in the fibers of the actual semistandard Fourier family

Waldspurger (2003), Lemma V.3.1, for the actual comparison
`WeylSectionComparisonData.fiberComparison` of the intrinsic semistandard
Fourier fibers: the comparison preserves the normalized coefficient map `E_P^G`
and the inverse-formal-degree V.2 product form. The main theorem is
`rationalSemistandardFourierFiberTransport`, a proof of
`RationalSemistandardFourierFiberTransportStatement`.

The actual comparison is, on each inducing representative, the source fiber
identification, then a dynamic comparison at the unit parameter that preserves
the dynamic coefficient maps and forms, then the target fiber identification.
The module shows that both fiber identifications carry the dynamic coefficient
maps and forms to the intrinsic ones. The formal-degree factors are identified by
`RationalSemistandardFourierDegreeTransport`. -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ComplexConjugate
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.CoefficientFiber

open ActualCommonLeviCoherence DynamicCommonLeviComposition DynamicCommonLeviCompact

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p : SemistandardSpectralIndex i}
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (d : CompactData p)
  (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hχ : Dynamic.centralizer χ = p.levi)

set_option hygiene false in
local notation "H" => rationalPoints G
set_option hygiene false in
local notation "D₀" => commonDecomposition χ r.hom (r.levi_eq.trans hχ.symm)
set_option hygiene false in
local notation "D₁" => decomposition p
set_option hygiene false in
local notation "hU₀" => DynamicOppositeStandardIntertwining.radical_isClosed r.hom
set_option hygiene false in
local notation "hU₁" => isClosed_radical p
set_option hygiene false in
local notation "hδ₀" => DynamicOppositeCanonicalScalar.radical_unimodular r.hom hG
set_option hygiene false in
local notation "hδ₁" => radical_isUnimodular hG r

local instance parabolicLC' : LocallyCompactSpace (parabolic p) :=
  (isClosed_parabolic p).locallyCompactSpace

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem parabolic_eq' :
    DynamicOppositeStandardIntertwining.parabolic r.hom = parabolic p :=
  congrArg (fun P : SubgroupFunctor G => P.carrier (Over.mk (𝟙 _))) r.parabolic_eq

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem radical_eq' :
    DynamicOppositeStandardIntertwining.radical r.hom = radical p :=
  congrArg (fun U : SubgroupFunctor G => U.carrier (Over.mk (𝟙 _))) r.radical_eq

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem parabolicMembership (x : H) :
    x ∈ parabolic p ↔ (1 : H)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.parabolic r.hom := by
  simp only [inv_one, one_mul, mul_one, parabolic_eq' r]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem radicalMembership (x : H) :
    x ∈ radical p ↔ (1 : H)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.radical r.hom := by
  simp only [inv_one, one_mul, mul_one, radical_eq' r]

/-- The fiber comparison is the identity left translation followed by the
inverse positive-Levi normalization comparison. -/
theorem fiberEquiv_apply
    (X : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    [CompactSpace (Induction.LeftQuotient (DynamicOppositeStandardIntertwining.parabolic r.hom))]
    [CompactSpace (Induction.LeftQuotient (parabolic p))]
    (v : leviProductInducedCoefficientObject D₀ hU₀ X) :
    fiberEquiv r d χ hχ X v =
      (productInducedCoefficientLeviEquiv D₁ hU₁ (intrinsicInducing χ hχ X) hδ₁).symm
        (CoefficientConjugation.leviCoefficientLeftTranslation D₀ D₁ 1 (parabolicMembership r)
          (leviMembership χ hχ) (radicalMembership r) hU₀ hU₁ hδ₀ hδ₁ X v) :=
  rfl

/-- The identity left translation preserves every compact coefficient integrand. -/
theorem leviIntegrand_leftTranslation_one
    [CompactSpace (Induction.LeftQuotient (DynamicOppositeStandardIntertwining.parabolic r.hom))]
    [CompactSpace (Induction.LeftQuotient (parabolic p))]
    (X : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (v : leviProductInducedCoefficientObject D₀ hU₀ X) (K : OpenSubgroup H) (x : H) :
    CompactInduction.leviIntegrand D₁ hU₁ (intrinsicInducing χ hχ X) K x
        (CoefficientConjugation.leviCoefficientLeftTranslation D₀ D₁ 1 (parabolicMembership r)
          (leviMembership χ hχ) (radicalMembership r) hU₀ hU₁ hδ₀ hδ₁ X v) =
      CompactInduction.leviIntegrand D₀ hU₀ X K x v := by
  funext l
  have he := TranslatedCoefficientValue.leviCoefficientLeftTranslation_eval D₀ D₁ 1
    (parabolicMembership r) (leviMembership χ hχ) (radicalMembership r) hU₀ hU₁ hδ₀ hδ₁ X v
    ((l : H) * x, (l : H))
  simp only [CompactInduction.leviIntegrand, leviProductInducedCoefficientIntegrand,
    LinearMap.coe_mk, AddHom.coe_mk]
  refine (congrArg (fun w : CoefficientTensor (intrinsicInducing χ hχ X) =>
    TensorProduct.lift (smoothDualPairing (intrinsicInducing χ hχ X).representation).flip w)
      he).trans ?_
  rw [TranslatedCoefficientValue.conjugateValue_contraction]
  have harg : ((1 : H), (1 : H))⁻¹ * ((l : H) * x, (l : H)) = ((l : H) * x, (l : H)) := by
    simp
  rw [harg]

/-- The fiber comparison followed by transport along an inducing equivalence
carries the dynamic compact coefficient map to the intrinsic one, for the same
compact open subgroup. -/
theorem coefficientMap_transport_fiberEquiv
    (hdelta : ModularNormalization p)
    (X : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (A : SmoothRep.{0, u, uV} ℂ (levi p))
    (e : (intrinsicInducing χ hχ X).representation.Equiv A.representation)
    (hX : X.IsAdmissible) (hA : A.IsAdmissible)
    (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (hdK : d.compact = K)
    (hPK : ∀ g : H, ∃ q ∈ DynamicOppositeStandardIntertwining.parabolic r.hom, ∃ k ∈ K,
      g = q * k)
    (v : leviProductInducedCoefficientObject D₀ hU₀ X) :
    CompactInduction.coefficientMap D₁ hU₁ A d.compact d.isCompact (isClosed_parabolic p)
        d.projection_continuous d.factorization_mem
        (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
        hdelta hA
        (productInducedCoefficientTransport D₁ hU₁ e (fiberEquiv r d χ hχ X v)) =
      CompactInduction.leviCoefficientMap D₀ hU₀ X K hδ₀ hK
        (DynamicOppositeCanonicalScalar.parabolic_isClosed r.hom)
        (commonProjection_continuous χ r.hom (r.levi_eq.trans hχ.symm)) hPK
        (ActualCommonLeviV3.ambient_modularCharacter hG)
        (ActualCommonLeviV3.common_modularCharacter χ hG r.hom (r.levi_eq.trans hχ.symm)) hX v := by
  subst hdK
  let := ActualCommonLeviTensor.quotientCompact d.compact d.isCompact r.hom
    (comparisonParabolic r d χ hχ).iwasawa
  let := Induction.compactSpace_leftQuotient_of_compact_representatives
    (parabolic p) d.isCompact d.factorization_mem
  have hX' : (intrinsicInducing χ hχ X).IsAdmissible :=
    (Langlands.isAdmissible_iff_of_equiv e).mpr hA
  rw [CompactInduction.coefficientMap_transport D₁ hU₁ (isClosed_parabolic p) d.compact d.isCompact
    d.factorization_mem _ hdelta d.projection_continuous hX' hA e]
  ext x
  rw [CompactInduction.leviCoefficientMap_integral, fiberEquiv_apply]
  have hL := CompactInduction.leviCoefficientMap_integral D₁ hU₁ (intrinsicInducing χ hχ X)
    d.compact hδ₁ d.isCompact (isClosed_parabolic p) d.projection_continuous d.factorization_mem
    (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
    hdelta hX'
    (CoefficientConjugation.leviCoefficientLeftTranslation D₀ D₁ 1 (parabolicMembership r)
      (leviMembership χ hχ) (radicalMembership r) hU₀ hU₁ hδ₀ hδ₁ X v) x
  refine hL.trans ?_
  rw [leviIntegrand_leftTranslation_one]

/-- `coefficientMap_transport_fiberEquiv` for the composite equivalence. -/
theorem coefficientMap_fiberEquiv_trans
    (hdelta : ModularNormalization p)
    (X : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (A : SmoothRep.{0, u, uV} ℂ (levi p))
    (e : (intrinsicInducing χ hχ X).representation.Equiv A.representation)
    (hX : X.IsAdmissible) (hA : A.IsAdmissible)
    (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (hdK : d.compact = K)
    (hPK : ∀ g : H, ∃ q ∈ DynamicOppositeStandardIntertwining.parabolic r.hom, ∃ k ∈ K,
      g = q * k)
    (v : leviProductInducedCoefficientObject D₀ hU₀ X) :
    CompactInduction.coefficientMap D₁ hU₁ A d.compact d.isCompact (isClosed_parabolic p)
        d.projection_continuous d.factorization_mem
        (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
        hdelta hA
        (((fiberEquiv r d χ hχ X).trans (productInducedCoefficientTransport D₁ hU₁ e)) v) =
      CompactInduction.leviCoefficientMap D₀ hU₀ X K hδ₀ hK
        (DynamicOppositeCanonicalScalar.parabolic_isClosed r.hom)
        (commonProjection_continuous χ r.hom (r.levi_eq.trans hχ.symm)) hPK
        (ActualCommonLeviV3.ambient_modularCharacter hG)
        (ActualCommonLeviV3.common_modularCharacter χ hG r.hom (r.levi_eq.trans hχ.symm)) hX v :=
  coefficientMap_transport_fiberEquiv r d χ hχ hdelta X A e hX hA K hK hdK hPK v

/-- Fubini form of the positive-Levi product form: an iterated compact integral
of the coefficient-tensor form of the two section values. -/
private theorem leviProductForm_inner_integral_integral'
    {Y : Type u} [Group Y] [TopologicalSpace Y]
    [LocallyCompactSpace Y] [NonarchimedeanGroup Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]
    {P M U : Subgroup Y} [LocallyCompactSpace P]
    (h : IsSemidirectDecomposition P M U) (hc : IsClosed (U : Set Y))
    (A : SmoothRep.{0, u, uV} ℂ M) (K : OpenSubgroup Y) (hu : IsUnimodularModulus U hc)
    (hK : IsCompact (K : Set Y)) (hP : IsClosed (P : Set Y))
    (hPK : ∀ g : Y, ∃ q ∈ P, ∃ k ∈ K, g = q * k)
    (hH : ∀ g : Y, Measure.modularCharacter g = 1)
    (hδ : ∀ q : P, Measure.modularCharacter q =
      (HaarModulus.closedRestrictCharacter U hc P h.le_normalizer q : ℝ≥0))
    (hA : A.IsAdmissible) (hcof : CompactOpenCofinal M)
    (b : InvariantPositiveForm A.representation)
    (F J : leviProductInducedCoefficientObject h hc A) :
    (CompactInduction.leviProductForm h hc A K hu hK hP hPK hH hδ hA hcof b).inner F J =
      ∫ k : K, ∫ l : K, (coefficientTensorInvariantForm A hcof hA b).inner
        (Induction.eval (P.prod P) (leviInflatedInducingRepresentation (h.prod h) (hc.prod hc)
          (productLeviObject A A.contragredient)) F ((k : Y), (l : Y)))
        (Induction.eval (P.prod P) (leviInflatedInducingRepresentation (h.prod h) (hc.prod hc)
          (productLeviObject A A.contragredient)) J ((k : Y), (l : Y)))
        ∂CompactInduction.measure K hK ∂CompactInduction.measure K hK := by
  let E := productInducedCoefficientLeviEquiv h hc A hu
  change (CompactInduction.productForm h hc hP K hK hPK hH hδ A hcof hA b).inner
    (E.symm F) (E.symm J) = _
  refine (CompactInduction.productForm_inner_integral_integral h hc hP K hK hPK hH hδ A
    hcof hA b (E.symm F) (E.symm J)).trans ?_
  apply integral_congr_ae
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [] with y
  let evaluate := Induction.eval (P.prod P)
    (leviInflatedInducingRepresentation (h.prod h) (hc.prod hc) (productLeviObject A A.contragredient))
  have hvalue (v : leviProductInducedCoefficientObject h hc A) :=
    (productInducedCoefficientLeviEquiv_eval h hc A hu (E.symm v) ((x : Y), (y : Y))).symm.trans
      (congrArg (fun w => evaluate w ((x : Y), (y : Y))) (E.apply_symm_apply v))
  exact congrArg₂ (coefficientTensorInvariantForm A hcof hA b).inner (hvalue F) (hvalue J)

/-- The identity left translation preserves the compact product forms, for the
inducing form viewed on the intrinsic Levi. -/
theorem leviProductForm_leftTranslation_one
    [CompactSpace (Induction.LeftQuotient (DynamicOppositeStandardIntertwining.parabolic r.hom))]
    [CompactSpace (Induction.LeftQuotient (parabolic p))]
    (X : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (K : OpenSubgroup H) (hK : IsCompact (K : Set H))
    (hP₀ : IsClosed (DynamicOppositeStandardIntertwining.parabolic r.hom : Set H))
    (hPK₀ : ∀ g : H, ∃ q ∈ DynamicOppositeStandardIntertwining.parabolic r.hom, ∃ k ∈ K,
      g = q * k)
    (hPK₁ : ∀ g : H, ∃ q ∈ parabolic p, ∃ k ∈ K, g = q * k)
    (hH : ∀ g : H, Measure.modularCharacter g = 1)
    (hδ : ∀ q : DynamicOppositeStandardIntertwining.parabolic r.hom,
      Measure.modularCharacter q =
        (HaarModulus.closedRestrictCharacter _ hU₀ _ (D₀).le_normalizer q : ℝ≥0))
    (hδ' : ∀ q : parabolic p, Measure.modularCharacter q =
      (HaarModulus.closedRestrictCharacter _ hU₁ _ (D₁).le_normalizer q : ℝ≥0))
    (hX : X.IsAdmissible) (hXg : (intrinsicInducing χ hχ X).IsAdmissible)
    (hcof : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ))
    (hcof' : CompactOpenCofinal (levi p))
    (b : InvariantPositiveForm X.representation)
    (v w : leviProductInducedCoefficientObject D₀ hU₀ X) :
    (CompactInduction.leviProductForm D₁ hU₁ (intrinsicInducing χ hχ X) K hδ₁ hK
        (isClosed_parabolic p) hPK₁ hH hδ' hXg hcof'
        (b.comp (conjugationEquiv 1 (leviMembership χ hχ)).toMonoidHom)).inner
        (CoefficientConjugation.leviCoefficientLeftTranslation D₀ D₁ 1 (parabolicMembership r)
          (leviMembership χ hχ) (radicalMembership r) hU₀ hU₁ hδ₀ hδ₁ X v)
        (CoefficientConjugation.leviCoefficientLeftTranslation D₀ D₁ 1 (parabolicMembership r)
          (leviMembership χ hχ) (radicalMembership r) hU₀ hU₁ hδ₀ hδ₁ X w) =
      (CompactInduction.leviProductForm D₀ hU₀ X K hδ₀ hK hP₀ hPK₀ hH hδ hX hcof b).inner v w := by
  refine (leviProductForm_inner_integral_integral' D₁ hU₁ (intrinsicInducing χ hχ X) K hδ₁ hK
    (isClosed_parabolic p) hPK₁ hH hδ' hXg hcof'
    (b.comp (conjugationEquiv 1 (leviMembership χ hχ)).toMonoidHom) _ _).trans ?_
  refine Eq.trans ?_ (leviProductForm_inner_integral_integral' D₀ hU₀ X K hδ₀ hK hP₀ hPK₀ hH hδ
    hX hcof b v w).symm
  apply integral_congr_ae
  filter_upwards [] with x
  apply integral_congr_ae
  filter_upwards [] with y
  have harg : ((1 : H), (1 : H))⁻¹ * ((x : H), (y : H)) = ((x : H), (y : H)) := by
    simp
  have hF := TranslatedCoefficientValue.leviCoefficientLeftTranslation_eval D₀ D₁ 1
    (parabolicMembership r) (leviMembership χ hχ) (radicalMembership r) hU₀ hU₁ hδ₀ hδ₁ X v
    ((x : H), (y : H))
  have hJ := TranslatedCoefficientValue.leviCoefficientLeftTranslation_eval D₀ D₁ 1
    (parabolicMembership r) (leviMembership χ hχ) (radicalMembership r) hU₀ hU₁ hδ₀ hδ₁ X w
    ((x : H), (y : H))
  rw [harg] at hF hJ
  exact (congrArg₂ (coefficientTensorInvariantForm (intrinsicInducing χ hχ X) hcof' hXg
    (b.comp (conjugationEquiv 1 (leviMembership χ hχ)).toMonoidHom)).inner hF hJ).trans
    (TranslatedCoefficientValue.conjugateValue_inner 1 (leviMembership χ hχ) X hcof hcof' hX hXg
      b _ _)

/-- The fiber comparison followed by transport along an inducing equivalence
carries the compact positive-Levi product form of the dynamic model to the
intrinsic compact product form, for arbitrary inducing positive forms. -/
theorem productForm_transport_fiberEquiv
    (hdelta : ModularNormalization p)
    (X : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (A : SmoothRep.{0, u, uV} ℂ (levi p))
    (e : (intrinsicInducing χ hχ X).representation.Equiv A.representation)
    (hX : X.IsAdmissible) (hA : A.IsAdmissible) (hi : A.representation.IsIrreducible)
    (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (hdK : d.compact = K)
    (hPK : ∀ g : H, ∃ q ∈ DynamicOppositeStandardIntertwining.parabolic r.hom, ∃ k ∈ K,
      g = q * k)
    (hcof₀ : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ))
    (hcof₁ : CompactOpenCofinal (levi p))
    (a : InvariantPositiveForm A.representation) (c : InvariantPositiveForm X.representation)
    (v w : leviProductInducedCoefficientObject D₀ hU₀ X) :
    (CompactInduction.productForm D₁ hU₁ (isClosed_parabolic p) d.compact d.isCompact
        d.factorization_mem
        (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
        hdelta A hcof₁ hA a).inner
        (productInducedCoefficientTransport D₁ hU₁ e (fiberEquiv r d χ hχ X v))
        (productInducedCoefficientTransport D₁ hU₁ e (fiberEquiv r d χ hχ X w)) =
      (CompactInduction.leviProductForm D₀ hU₀ X K hδ₀ hK
        (DynamicOppositeCanonicalScalar.parabolic_isClosed r.hom) hPK
        (ActualCommonLeviV3.ambient_modularCharacter hG)
        (ActualCommonLeviV3.common_modularCharacter χ hG r.hom (r.levi_eq.trans hχ.symm))
        hX hcof₀ c).inner v w := by
  subst hdK
  let := ActualCommonLeviTensor.quotientCompact d.compact d.isCompact r.hom
    (comparisonParabolic r d χ hχ).iwasawa
  let := Induction.compactSpace_leftQuotient_of_compact_representatives
    (parabolic p) d.isCompact d.factorization_mem
  have hX' : (intrinsicInducing χ hχ X).IsAdmissible :=
    (Langlands.isAdmissible_iff_of_equiv e).mpr hA
  have hi' : (intrinsicInducing χ hχ X).representation.IsIrreducible :=
    LengthTwo.isIrreducible_of_equiv e.symm hi
  have hE := CompactInduction.productForm_equiv D₁ hU₁ (isClosed_parabolic p) d.compact
    d.isCompact d.factorization_mem
    (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
    hdelta hcof₁ hX' hA hi'
    (c.comp (conjugationEquiv 1 (leviMembership χ hχ)).toMonoidHom) a e
  refine (congrArg (fun b => b.inner (fiberEquiv r d χ hχ X v) (fiberEquiv r d χ hχ X w))
    hE).trans ?_
  rw [fiberEquiv_apply, fiberEquiv_apply]
  exact leviProductForm_leftTranslation_one r χ hχ X d.compact d.isCompact
    (DynamicOppositeCanonicalScalar.parabolic_isClosed r.hom) hPK d.factorization_mem
    (ActualCommonLeviV3.ambient_modularCharacter hG)
    (ActualCommonLeviV3.common_modularCharacter χ hG r.hom (r.levi_eq.trans hχ.symm))
    hdelta hX hX' hcof₀ hcof₁ c v w

/-- With equal formal degrees, the fiber comparison followed by transport along
an inducing equivalence carries the dynamic inverse-formal-degree product form to
the intrinsic one. -/
theorem formalDegreeProductForm_transport_fiberEquiv
    (hdelta : ModularNormalization p)
    (X : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (A : SmoothRep.{0, u, uV} ℂ (levi p))
    (e : (intrinsicInducing χ hχ X).representation.Equiv A.representation)
    (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (hdK : d.compact = K)
    (hPK : ∀ g : H, ∃ q ∈ DynamicOppositeStandardIntertwining.parabolic r.hom, ∃ k ∈ K,
      g = q * k)
    (hcof₀ : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ))
    (hcof₁ : CompactOpenCofinal (levi p))
    (C₀ : Subgroup (DynamicOppositeStandardIntertwining.levi χ)) [C₀.Normal]
    (hC₀ : C₀ ≤ Subgroup.center (DynamicOppositeStandardIntertwining.levi χ))
    [MeasurableSpace (DynamicOppositeStandardIntertwining.levi χ ⧸ C₀)]
    [BorelSpace (DynamicOppositeStandardIntertwining.levi χ ⧸ C₀)]
    (μ₀ : Measure (DynamicOppositeStandardIntertwining.levi χ ⧸ C₀))
    [μ₀.IsHaarMeasure] [μ₀.IsInvInvariant]
    (hsq₀ : IsSquareIntegrableModCentralSubgroup C₀ hC₀ X.representation μ₀)
    (hi₀ : X.representation.IsIrreducible)
    (C₁ : Subgroup (levi p)) [C₁.Normal] (hC₁ : C₁ ≤ Subgroup.center (levi p))
    [MeasurableSpace (levi p ⧸ C₁)] [BorelSpace (levi p ⧸ C₁)]
    (μ₁ : Measure (levi p ⧸ C₁)) [μ₁.IsHaarMeasure] [μ₁.IsInvInvariant]
    (hsq₁ : IsSquareIntegrableModCentralSubgroup C₁ hC₁ A.representation μ₁)
    (hi₁ : A.representation.IsIrreducible)
    (hdeg : representationFormalDegree C₁ hC₁ μ₁ hcof₁ hsq₁ hi₁ =
      representationFormalDegree C₀ hC₀ μ₀ hcof₀ hsq₀ hi₀)
    (v w : leviProductInducedCoefficientObject D₀ hU₀ X) :
    (CompactInduction.formalDegreeProductForm D₁ hU₁ (isClosed_parabolic p) d.compact
        d.isCompact d.factorization_mem
        (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
        hdelta A hcof₁ C₁ hC₁ μ₁ hsq₁ hi₁).inner
        (productInducedCoefficientTransport D₁ hU₁ e (fiberEquiv r d χ hχ X v))
        (productInducedCoefficientTransport D₁ hU₁ e (fiberEquiv r d χ hχ X w)) =
      (CompactInduction.leviFormalDegreeProductForm D₀ hU₀ X K hδ₀ hK
        (DynamicOppositeCanonicalScalar.parabolic_isClosed r.hom) hPK
        (ActualCommonLeviV3.ambient_modularCharacter hG)
        (ActualCommonLeviV3.common_modularCharacter χ hG r.hom (r.levi_eq.trans hχ.symm))
        hcof₀ C₀ hC₀ μ₀ hsq₀ hi₀).inner v w := by
  let b := Classical.choice
    (isUnitarizable_of_isSquareIntegrableModCentralSubgroup C₁ hC₁ μ₁ hcof₁ hsq₁)
  let c := Classical.choice
    (isUnitarizable_of_isSquareIntegrableModCentralSubgroup C₀ hC₀ μ₀ hcof₀ hsq₀)
  rw [CompactInduction.formalDegreeProductForm_eq D₁ hU₁ (isClosed_parabolic p) d.compact
      d.isCompact d.factorization_mem
      (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
      hdelta A hcof₁ C₁ hC₁ μ₁ hsq₁ hi₁ b,
    CompactInduction.leviFormalDegreeProductForm_eq D₀ hU₀ X K hδ₀ hK
      (DynamicOppositeCanonicalScalar.parabolic_isClosed r.hom) hPK
      (ActualCommonLeviV3.ambient_modularCharacter hG)
      (ActualCommonLeviV3.common_modularCharacter χ hG r.hom (r.levi_eq.trans hχ.symm))
      hcof₀ C₀ hC₀ μ₀ hsq₀ hi₀ c,
    InvariantPositiveForm.rescale_inner, InvariantPositiveForm.rescale_inner, hdeg]
  exact congrArg (HMul.hMul _) (productForm_transport_fiberEquiv r d χ hχ hdelta X A e hsq₀.1
    hsq₁.1 hi₁ K hK hdK hPK hcof₀ hcof₁ b c v w)

/-- `formalDegreeProductForm_transport_fiberEquiv` for the composite equivalence. -/
theorem formalDegreeProductForm_fiberEquiv_trans
    (hdelta : ModularNormalization p)
    (X : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (A : SmoothRep.{0, u, uV} ℂ (levi p))
    (e : (intrinsicInducing χ hχ X).representation.Equiv A.representation)
    (K : OpenSubgroup H) (hK : IsCompact (K : Set H)) (hdK : d.compact = K)
    (hPK : ∀ g : H, ∃ q ∈ DynamicOppositeStandardIntertwining.parabolic r.hom, ∃ k ∈ K,
      g = q * k)
    (hcof₀ : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ))
    (hcof₁ : CompactOpenCofinal (levi p))
    (C₀ : Subgroup (DynamicOppositeStandardIntertwining.levi χ)) [C₀.Normal]
    (hC₀ : C₀ ≤ Subgroup.center (DynamicOppositeStandardIntertwining.levi χ))
    [MeasurableSpace (DynamicOppositeStandardIntertwining.levi χ ⧸ C₀)]
    [BorelSpace (DynamicOppositeStandardIntertwining.levi χ ⧸ C₀)]
    (μ₀ : Measure (DynamicOppositeStandardIntertwining.levi χ ⧸ C₀))
    [μ₀.IsHaarMeasure] [μ₀.IsInvInvariant]
    (hsq₀ : IsSquareIntegrableModCentralSubgroup C₀ hC₀ X.representation μ₀)
    (hi₀ : X.representation.IsIrreducible)
    (C₁ : Subgroup (levi p)) [C₁.Normal] (hC₁ : C₁ ≤ Subgroup.center (levi p))
    [MeasurableSpace (levi p ⧸ C₁)] [BorelSpace (levi p ⧸ C₁)]
    (μ₁ : Measure (levi p ⧸ C₁)) [μ₁.IsHaarMeasure] [μ₁.IsInvInvariant]
    (hsq₁ : IsSquareIntegrableModCentralSubgroup C₁ hC₁ A.representation μ₁)
    (hi₁ : A.representation.IsIrreducible)
    (hdeg : representationFormalDegree C₁ hC₁ μ₁ hcof₁ hsq₁ hi₁ =
      representationFormalDegree C₀ hC₀ μ₀ hcof₀ hsq₀ hi₀)
    (v w : leviProductInducedCoefficientObject D₀ hU₀ X) :
    (CompactInduction.formalDegreeProductForm D₁ hU₁ (isClosed_parabolic p) d.compact
        d.isCompact d.factorization_mem
        (fun g => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter g)
        hdelta A hcof₁ C₁ hC₁ μ₁ hsq₁ hi₁).inner
        (((fiberEquiv r d χ hχ X).trans (productInducedCoefficientTransport D₁ hU₁ e)) v)
        (((fiberEquiv r d χ hχ X).trans (productInducedCoefficientTransport D₁ hU₁ e)) w) =
      (CompactInduction.leviFormalDegreeProductForm D₀ hU₀ X K hδ₀ hK
        (DynamicOppositeCanonicalScalar.parabolic_isClosed r.hom) hPK
        (ActualCommonLeviV3.ambient_modularCharacter hG)
        (ActualCommonLeviV3.common_modularCharacter χ hG r.hom (r.levi_eq.trans hχ.symm))
        hcof₀ C₀ hC₀ μ₀ hsq₀ hi₀).inner v w :=
  formalDegreeProductForm_transport_fiberEquiv r d χ hχ hdelta X A e K hK hdK hPK hcof₀ hcof₁
    C₀ hC₀ μ₀ hsq₀ hi₀ C₁ hC₁ μ₁ hsq₁ hi₁ hdeg v w

end Langlands.HarishChandraSchwartz.RationalSemistandard.CoefficientFiber

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylComparison

open ActualCommonLeviTensor (twistObject)
open ActualCommonLeviV3 (unitaryParameter unitaryTwist_squareIntegrable unitaryTwist_irreducible)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open WeylOrbits
open ActualConjugateLeviCoherence (LeviNormalization)

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  ActualConjugateLeviCoherence.LeviNormalization.normal
  ActualConjugateLeviCoherence.LeviNormalization.quotientMeasurable
  ActualConjugateLeviCoherence.LeviNormalization.quotientBorel
  ActualConjugateLeviCoherence.LeviNormalization.quotientHaar
  ActualConjugateLeviCoherence.LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (d : CompactData p) (d' : CompactData q)

local instance parabolicLC'' (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) :=
  (isClosed_parabolic p).locallyCompactSpace

set_option hygiene false in
local notation "H" => rationalPoints G
set_option hygiene false in
local notation "χ" => r.hom

variable (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (hK : d'.compact = d.compact)

set_option hygiene false in
local notation "nK" => compactPoint hP d.compact n
set_option hygiene false in
local notation "g" => (nK : H)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "hc" => conjugateAnchor_eq hP d.compact n χ r.levi_eq
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter χ g

variable (A : SmoothRep.{0, u, uV} ℂ (levi p))

set_option hygiene false in
local notation "B" => dynamicInducing r A
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ g B
set_option hygiene false in
local notation "sourceTwist" => twistObject χ (unitaryParameter χ 1) B
set_option hygiene false in
local notation "targetTwist" => twistObject χg (unitaryParameter χg (zg 1)) Bg
set_option hygiene false in
local notation "A'" => (conjugationFunctor g (WeylOrbits.conjugationMembership hP d.compact n)).obj A

/-- The source fiber identification is a fiber comparison followed by a transport. -/
theorem sourceFiberEquiv_eq :
    ∃ e : (CoefficientFiber.intrinsicInducing χ r.levi_eq sourceTwist).representation.Equiv
        A.representation,
      sourceFiberEquiv r d A = (CoefficientFiber.fiberEquiv r d χ r.levi_eq sourceTwist).trans
        (productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e) := by
  delta sourceFiberEquiv
  exact ⟨_, rfl⟩

/-- The target fiber identification is a fiber comparison followed by a transport. -/
theorem targetFiberEquiv_eq :
    ∃ e : (CoefficientFiber.intrinsicInducing χg hc targetTwist).representation.Equiv
        (A').representation,
      targetFiberEquiv r r' d d' hP n A =
        (CoefficientFiber.fiberEquiv r' d' χg hc targetTwist).trans
          (productInducedCoefficientTransport (decomposition q) (isClosed_radical q) e) := by
  delta targetFiberEquiv
  exact ⟨_, rfl⟩

/-- The source fiber identification preserves the coefficient map. -/
theorem coefficientMap_sourceFiberEquiv (hdelta : ModularNormalization p) (hA : A.IsAdmissible)
    (Db : LeviNormalization χ B)
    (u : ActualCommonLeviCoherence.fiber χ B d.compact (sourceParabolic r d) 1) :
    CompactInduction.coefficientMap (decomposition p) (isClosed_radical p) A d.compact d.isCompact
        (isClosed_parabolic p) d.projection_continuous d.factorization_mem
        (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
        hdelta hA (sourceFiberEquiv r d A u) =
      ActualConjugateLeviCoherence.coefficientMap χ hG B Db d.compact d.isCompact
        (sourceParabolic r d) 1 u := by
  obtain ⟨e, he⟩ := sourceFiberEquiv_eq r d A
  rw [he]
  refine (CoefficientFiber.coefficientMap_fiberEquiv_trans r d χ r.levi_eq hdelta sourceTwist A e
    (unitaryTwist_squareIntegrable χ B Db.center Db.central Db.quotientMeasure
      Db.squareIntegrable 1).1 hA d.compact d.isCompact rfl
    (ActualCommonLeviV3.iwasawa_sets d.compact (sourceParabolic r d).cocharacter
      (sourceParabolic r d).iwasawa) u).trans ?_
  delta ActualConjugateLeviCoherence.coefficientMap ActualCommonLeviV3.coefficientMap
  congr 1

/-- The target fiber identification preserves the coefficient map. -/
theorem coefficientMap_targetFiberEquiv (hdelta : ModularNormalization q) (hA : (A').IsAdmissible)
    (Dg : LeviNormalization χg Bg)
    (u : ActualCommonLeviCoherence.fiber χg Bg d.compact (targetParabolic r r' d d' hP n hK)
      (zg 1)) :
    CompactInduction.coefficientMap (decomposition q) (isClosed_radical q) A' d'.compact
        d'.isCompact (isClosed_parabolic q) d'.projection_continuous d'.factorization_mem
        (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
        hdelta hA (targetFiberEquiv r r' d d' hP n A u) =
      ActualConjugateLeviCoherence.coefficientMap χg hG Bg Dg d.compact d.isCompact
        (targetParabolic r r' d d' hP n hK) (zg 1) u := by
  obtain ⟨e, he⟩ := targetFiberEquiv_eq r r' d d' hP n A
  rw [he]
  refine (CoefficientFiber.coefficientMap_fiberEquiv_trans r' d' χg hc hdelta targetTwist A' e
    (unitaryTwist_squareIntegrable χg Bg Dg.center Dg.central Dg.quotientMeasure
      Dg.squareIntegrable (zg 1)).1 hA d.compact d.isCompact hK
    (ActualCommonLeviV3.iwasawa_sets d.compact (targetParabolic r r' d d' hP n hK).cocharacter
      (targetParabolic r r' d d' hP n hK).iwasawa) u).trans ?_
  delta ActualConjugateLeviCoherence.coefficientMap ActualCommonLeviV3.coefficientMap
  congr 1

/-- The comparison at the unit parameter, in the intrinsic models. -/
theorem comparisonAtOne_sourceFiberEquiv
    (T : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g B d.compact d.compact
      (sourceParabolic r d) (targetParabolic r r' d d' hP n hK))
    (u : ActualCommonLeviCoherence.fiber χ B d.compact (sourceParabolic r d) 1) :
    comparisonAtOne r r' d d' hP n hK A T (sourceFiberEquiv r d A u) =
      targetFiberEquiv r r' d d' hP n A (T 1 u) := by
  exact congrArg (fun x => targetFiberEquiv r r' d d' hP n A (T 1 x))
    ((sourceFiberEquiv r d A).symm_apply_apply u)

/-- A unit-parameter comparison preserving the dynamic coefficient maps preserves
the intrinsic coefficient maps. -/
theorem coefficientMap_comparisonAtOne (hdelta : ModularNormalization p)
    (hdelta' : ModularNormalization q) (hA : A.IsAdmissible) (hA' : (A').IsAdmissible)
    (Db : LeviNormalization χ B) (Dg : LeviNormalization χg Bg)
    (T : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g B d.compact d.compact
      (sourceParabolic r d) (targetParabolic r r' d d' hP n hK))
    (hT : ∀ u, ActualConjugateLeviCoherence.coefficientMap χg hG Bg Dg d.compact d.isCompact
        (targetParabolic r r' d d' hP n hK) (zg 1) (T 1 u) =
      ActualConjugateLeviCoherence.coefficientMap χ hG B Db d.compact d.isCompact
        (sourceParabolic r d) 1 u)
    (v : productInducedCoefficientObject (decomposition p) (isClosed_radical p) A) :
    CompactInduction.coefficientMap (decomposition q) (isClosed_radical q) A' d'.compact
        d'.isCompact (isClosed_parabolic q) d'.projection_continuous d'.factorization_mem
        (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
        hdelta' hA' (comparisonAtOne r r' d d' hP n hK A T v) =
      CompactInduction.coefficientMap (decomposition p) (isClosed_radical p) A d.compact
        d.isCompact (isClosed_parabolic p) d.projection_continuous d.factorization_mem
        (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
        hdelta hA v := by
  obtain ⟨u, rfl⟩ : ∃ u, sourceFiberEquiv r d A u = v :=
    ⟨_, (sourceFiberEquiv r d A).apply_symm_apply v⟩
  refine (congrArg (CompactInduction.coefficientMap (decomposition q) (isClosed_radical q) A'
    d'.compact d'.isCompact (isClosed_parabolic q) d'.projection_continuous d'.factorization_mem
    (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
    hdelta' hA') (comparisonAtOne_sourceFiberEquiv r r' d d' hP n hK A T u)).trans ?_
  exact (coefficientMap_targetFiberEquiv r r' d d' hP n hK A hdelta' hA' Dg (T 1 u)).trans
    ((hT u).trans (coefficientMap_sourceFiberEquiv r d A hdelta hA Db u).symm)


/-- The source fiber identification carries the dynamic inverse-formal-degree
form to the intrinsic one when the two formal degrees agree. -/
theorem formalDegreeForm_sourceFiberEquiv (hdelta : ModularNormalization p)
    (hcof₀ : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ))
    (hcof₁ : CompactOpenCofinal (levi p))
    (C₁ : Subgroup (levi p)) [C₁.Normal] (hC₁ : C₁ ≤ Subgroup.center (levi p))
    [MeasurableSpace (levi p ⧸ C₁)] [BorelSpace (levi p ⧸ C₁)]
    (μ₁ : Measure (levi p ⧸ C₁)) [μ₁.IsHaarMeasure] [μ₁.IsInvInvariant]
    (hsq₁ : IsSquareIntegrableModCentralSubgroup C₁ hC₁ A.representation μ₁)
    (hi₁ : A.representation.IsIrreducible)
    (Db : LeviNormalization χ B)
    (hdeg : representationFormalDegree C₁ hC₁ μ₁ hcof₁ hsq₁ hi₁ =
      representationFormalDegree Db.center Db.central Db.quotientMeasure hcof₀
        (unitaryTwist_squareIntegrable χ B Db.center Db.central Db.quotientMeasure
          Db.squareIntegrable 1)
        (unitaryTwist_irreducible χ B Db.irreducible 1))
    (u u' : ActualCommonLeviCoherence.fiber χ B d.compact (sourceParabolic r d) 1) :
    (CompactInduction.formalDegreeProductForm (decomposition p) (isClosed_radical p)
        (isClosed_parabolic p) d.compact d.isCompact d.factorization_mem
        (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
        hdelta A hcof₁ C₁ hC₁ μ₁ hsq₁ hi₁).inner
        (sourceFiberEquiv r d A u) (sourceFiberEquiv r d A u') =
      (ActualConjugateLeviCoherence.formalDegreeForm χ hG B Db d.compact d.isCompact
        (sourceParabolic r d) 1).inner u u' := by
  obtain ⟨e, he⟩ := sourceFiberEquiv_eq r d A
  rw [he]
  refine (CoefficientFiber.formalDegreeProductForm_fiberEquiv_trans r d χ r.levi_eq hdelta
    sourceTwist A e d.compact d.isCompact rfl
    (ActualCommonLeviV3.iwasawa_sets d.compact (sourceParabolic r d).cocharacter
      (sourceParabolic r d).iwasawa) hcof₀ hcof₁ Db.center Db.central Db.quotientMeasure
    (unitaryTwist_squareIntegrable χ B Db.center Db.central Db.quotientMeasure
      Db.squareIntegrable 1)
    (unitaryTwist_irreducible χ B Db.irreducible 1) C₁ hC₁ μ₁ hsq₁ hi₁ hdeg u u').trans ?_
  refine congrArg (fun b : InvariantPositiveForm
    (ActualCommonLeviCoherence.fiber χ B d.compact (sourceParabolic r d) 1).representation =>
      b.inner u u') ?_
  delta ActualConjugateLeviCoherence.formalDegreeForm ActualCommonLeviV3.formalDegreeForm
  rfl

/-- The target fiber identification carries the dynamic inverse-formal-degree
form to the intrinsic one when the two formal degrees agree. -/
theorem formalDegreeForm_targetFiberEquiv (hdelta : ModularNormalization q)
    (hcofg : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χg))
    (hcof₂ : CompactOpenCofinal (levi q))
    (C₂ : Subgroup (levi q)) [C₂.Normal] (hC₂ : C₂ ≤ Subgroup.center (levi q))
    [MeasurableSpace (levi q ⧸ C₂)] [BorelSpace (levi q ⧸ C₂)]
    (μ₂ : Measure (levi q ⧸ C₂)) [μ₂.IsHaarMeasure] [μ₂.IsInvInvariant]
    (hsq₂ : IsSquareIntegrableModCentralSubgroup C₂ hC₂ (A').representation μ₂)
    (hi₂ : (A').representation.IsIrreducible)
    (Dg : LeviNormalization χg Bg)
    (hdeg : representationFormalDegree C₂ hC₂ μ₂ hcof₂ hsq₂ hi₂ =
      representationFormalDegree Dg.center Dg.central Dg.quotientMeasure hcofg
        (unitaryTwist_squareIntegrable χg Bg Dg.center Dg.central Dg.quotientMeasure
          Dg.squareIntegrable (zg 1))
        (unitaryTwist_irreducible χg Bg Dg.irreducible (zg 1)))
    (u u' : ActualCommonLeviCoherence.fiber χg Bg d.compact (targetParabolic r r' d d' hP n hK)
      (zg 1)) :
    (CompactInduction.formalDegreeProductForm (decomposition q) (isClosed_radical q)
        (isClosed_parabolic q) d'.compact d'.isCompact d'.factorization_mem
        (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
        hdelta A' hcof₂ C₂ hC₂ μ₂ hsq₂ hi₂).inner
        (targetFiberEquiv r r' d d' hP n A u) (targetFiberEquiv r r' d d' hP n A u') =
      (ActualConjugateLeviCoherence.formalDegreeForm χg hG Bg Dg d.compact d.isCompact
        (targetParabolic r r' d d' hP n hK) (zg 1)).inner u u' := by
  obtain ⟨e, he⟩ := targetFiberEquiv_eq r r' d d' hP n A
  let inner := (CompactInduction.formalDegreeProductForm (decomposition q) (isClosed_radical q)
    (isClosed_parabolic q) d'.compact d'.isCompact d'.factorization_mem
    (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
    hdelta A' hcof₂ C₂ hC₂ μ₂ hsq₂ hi₂).inner
  have hinner := congrArg (fun E => inner (E u) (E u')) he
  refine hinner.trans ?_
  refine (CoefficientFiber.formalDegreeProductForm_fiberEquiv_trans r' d' χg hc hdelta
    targetTwist A' e d.compact d.isCompact hK
    (ActualCommonLeviV3.iwasawa_sets d.compact (targetParabolic r r' d d' hP n hK).cocharacter
      (targetParabolic r r' d d' hP n hK).iwasawa) hcofg hcof₂ Dg.center Dg.central
    Dg.quotientMeasure
    (unitaryTwist_squareIntegrable χg Bg Dg.center Dg.central Dg.quotientMeasure
      Dg.squareIntegrable (zg 1))
    (unitaryTwist_irreducible χg Bg Dg.irreducible (zg 1)) C₂ hC₂ μ₂ hsq₂ hi₂ hdeg
    u u').trans ?_
  refine congrArg (fun b : InvariantPositiveForm
    (ActualCommonLeviCoherence.fiber χg Bg d.compact (targetParabolic r r' d d' hP n hK)
      (zg 1)).representation => b.inner u u') ?_
  delta ActualConjugateLeviCoherence.formalDegreeForm ActualCommonLeviV3.formalDegreeForm
  rfl

/-- A unit-parameter comparison preserving the dynamic inverse-formal-degree
forms preserves the intrinsic ones, when the dynamic and intrinsic formal
degrees agree on both sides. -/
theorem formalDegreeForm_comparisonAtOne (hdelta : ModularNormalization p)
    (hdelta' : ModularNormalization q)
    (hcof₀ : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χ))
    (hcofg : CompactOpenCofinal (DynamicOppositeStandardIntertwining.levi χg))
    (hcof₁ : CompactOpenCofinal (levi p)) (hcof₂ : CompactOpenCofinal (levi q))
    (C₁ : Subgroup (levi p)) [C₁.Normal] (hC₁ : C₁ ≤ Subgroup.center (levi p))
    [MeasurableSpace (levi p ⧸ C₁)] [BorelSpace (levi p ⧸ C₁)]
    (μ₁ : Measure (levi p ⧸ C₁)) [μ₁.IsHaarMeasure] [μ₁.IsInvInvariant]
    (hsq₁ : IsSquareIntegrableModCentralSubgroup C₁ hC₁ A.representation μ₁)
    (hi₁ : A.representation.IsIrreducible)
    (C₂ : Subgroup (levi q)) [C₂.Normal] (hC₂ : C₂ ≤ Subgroup.center (levi q))
    [MeasurableSpace (levi q ⧸ C₂)] [BorelSpace (levi q ⧸ C₂)]
    (μ₂ : Measure (levi q ⧸ C₂)) [μ₂.IsHaarMeasure] [μ₂.IsInvInvariant]
    (hsq₂ : IsSquareIntegrableModCentralSubgroup C₂ hC₂ (A').representation μ₂)
    (hi₂ : (A').representation.IsIrreducible)
    (Db : LeviNormalization χ B) (Dg : LeviNormalization χg Bg)
    (hdeg₁ : representationFormalDegree C₁ hC₁ μ₁ hcof₁ hsq₁ hi₁ =
      representationFormalDegree Db.center Db.central Db.quotientMeasure hcof₀
        (unitaryTwist_squareIntegrable χ B Db.center Db.central Db.quotientMeasure
          Db.squareIntegrable 1)
        (unitaryTwist_irreducible χ B Db.irreducible 1))
    (hdeg₂ : representationFormalDegree C₂ hC₂ μ₂ hcof₂ hsq₂ hi₂ =
      representationFormalDegree Dg.center Dg.central Dg.quotientMeasure hcofg
        (unitaryTwist_squareIntegrable χg Bg Dg.center Dg.central Dg.quotientMeasure
          Dg.squareIntegrable (zg 1))
        (unitaryTwist_irreducible χg Bg Dg.irreducible (zg 1)))
    (T : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g B d.compact d.compact
      (sourceParabolic r d) (targetParabolic r r' d d' hP n hK))
    (hT : ∀ u u', (ActualConjugateLeviCoherence.formalDegreeForm χg hG Bg Dg d.compact
        d.isCompact (targetParabolic r r' d d' hP n hK) (zg 1)).inner (T 1 u) (T 1 u') =
      (ActualConjugateLeviCoherence.formalDegreeForm χ hG B Db d.compact d.isCompact
        (sourceParabolic r d) 1).inner u u')
    (v w : productInducedCoefficientObject (decomposition p) (isClosed_radical p) A) :
    (CompactInduction.formalDegreeProductForm (decomposition q) (isClosed_radical q)
        (isClosed_parabolic q) d'.compact d'.isCompact d'.factorization_mem
        (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
        hdelta' A' hcof₂ C₂ hC₂ μ₂ hsq₂ hi₂).inner
        (comparisonAtOne r r' d d' hP n hK A T v) (comparisonAtOne r r' d d' hP n hK A T w) =
      (CompactInduction.formalDegreeProductForm (decomposition p) (isClosed_radical p)
        (isClosed_parabolic p) d.compact d.isCompact d.factorization_mem
        (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
        hdelta A hcof₁ C₁ hC₁ μ₁ hsq₁ hi₁).inner v w := by
  obtain ⟨u, rfl⟩ : ∃ u, sourceFiberEquiv r d A u = v :=
    ⟨_, (sourceFiberEquiv r d A).apply_symm_apply v⟩
  obtain ⟨u', rfl⟩ : ∃ u, sourceFiberEquiv r d A u = w :=
    ⟨_, (sourceFiberEquiv r d A).apply_symm_apply w⟩
  refine (congrArg₂ (CompactInduction.formalDegreeProductForm (decomposition q)
    (isClosed_radical q) (isClosed_parabolic q) d'.compact d'.isCompact d'.factorization_mem
    (fun x => RationalPointFamily.rationalReductiveUnimodularity F G hG standardCocharacter x)
    hdelta' A' hcof₂ C₂ hC₂ μ₂ hsq₂ hi₂).inner
    (comparisonAtOne_sourceFiberEquiv r r' d d' hP n hK A T u)
    (comparisonAtOne_sourceFiberEquiv r r' d d' hP n hK A T u')).trans ?_
  exact (formalDegreeForm_targetFiberEquiv r r' d d' hP n hK A hdelta' hcofg hcof₂ C₂ hC₂ μ₂
    hsq₂ hi₂ Dg hdeg₂ (T 1 u) (T 1 u')).trans ((hT u u').trans
      (formalDegreeForm_sourceFiberEquiv r d A hdelta hcof₀ hcof₁ C₁ hC₁ μ₁ hsq₁ hi₁ Db hdeg₁
        u u').symm)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylComparison

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.WeylComparison
open RationalSemistandard.InvariantComparison (Representatives)
open RationalSemistandard.WeylSections (normalizationAt)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  ActualConjugateLeviCoherence.LeviNormalization.normal
  ActualConjugateLeviCoherence.LeviNormalization.quotientMeasurable
  ActualConjugateLeviCoherence.LeviNormalization.quotientBorel
  ActualConjugateLeviCoherence.LeviNormalization.quotientHaar
  ActualConjugateLeviCoherence.LeviNormalization.quotientInversion

local instance fiberTransportParabolicLC {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) :=
  (isClosed_parabolic p).locallyCompactSpace

local instance fiberTransportLeviLC {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    LocallyCompactSpace (DynamicOppositeStandardIntertwining.levi χ) :=
  (DynamicOppositeStandardIntertwining.levi_isClosed χ).locallyCompactSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {Z : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ p, (Z p).toGrp ⟶ (chosenLeviModel p).scheme)
  (ha : ∀ p, IsSplitComponent (a p))
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (muM : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p)))
  [∀ p, (muM p).IsHaarMeasure] [∀ p, (muM p).IsInvInvariant]
  (d : ∀ p : SemistandardSpectralIndex i, CompactData p)
  (hdelta : ∀ p : SemistandardSpectralIndex i, ModularNormalization p)
  (C : WeylSectionComparisonData.{u, uV} a ha muM d hG)

variable (t : RationalSemistandardTheta.{u, uV} a ha muM) (q : SemistandardSpectralIndex i)
  (n : C.Lift t q) (A : Representatives a ha muM t)

set_option hygiene false in
local notation "r₀" => C.presentation t.1
set_option hygiene false in
local notation "r₁" => C.presentation q
set_option hygiene false in
local notation "χ" => (r₀).hom
set_option hygiene false in
local notation "g" => (WeylOrbits.compactPoint (C.centralizer_le t.1) (d t.1).compact n :
  rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "B" => dynamicInducing (r₀) A.val.obj
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ g B
set_option hygiene false in
local notation "P₀" => sourceParabolic (r₀) (d t.1)
set_option hygiene false in
local notation "P₁" => targetParabolic (r₀) (r₁) (d t.1) (d q) (C.centralizer_le t.1) n
  (C.sameCompact t.1 q)
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ g

omit [∀ p, (muM p).IsInvInvariant] in
/-- The comparison at the unit parameter preserves the coefficient maps of the
two Fourier fibers when it preserves the dynamic coefficient maps. -/
theorem fiberCoefficient_comparisonAtOne
    (hB : IsSquareIntegrableModCentralSubgroup (C.normalization t).center
      (C.normalization t).central (B).representation (C.normalization t).quotientMeasure)
    (hi : (B).representation.IsIrreducible)
    (Dg : ActualConjugateLeviCoherence.LeviNormalization χg Bg)
    (T : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g B (d t.1).compact
      (d t.1).compact P₀ P₁)
    (hT : ∀ u, ActualConjugateLeviCoherence.coefficientMap χg hG Bg Dg (d t.1).compact
        (d t.1).isCompact P₁ (zg 1) (T 1 u) =
      ActualConjugateLeviCoherence.coefficientMap χ hG B (normalizationAt (C.normalization t) B hB hi)
        (d t.1).compact (d t.1).isCompact P₀ 1 u)
    (v : WeylSections.orbitFiber A.val) :
    rationalSemistandardFourierFiberCoefficient hG a ha muM d hdelta (C.target t q n)
        (C.representative t q n A)
        (comparisonAtOne (r₀) (r₁) (d t.1) (d q) (C.centralizer_le t.1) n (C.sameCompact t.1 q)
          A.val.obj T v) =
      rationalSemistandardFourierFiberCoefficient hG a ha muM d hdelta t A v := by
  have h := coefficientMap_comparisonAtOne (r₀) (r₁) (d t.1) (d q) (C.centralizer_le t.1) n
    (C.sameCompact t.1 q) A.val.obj (hdelta t.1) (hdelta q)
    (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha muM t A).1
    (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha muM (C.target t q n)
      (C.representative t q n A)).1
    (normalizationAt (C.normalization t) B hB hi) Dg T hT v
  dsimp only [rationalSemistandardFourierFiberCoefficient, rationalSemistandardFourierCoefficientMap,
    WeylSectionComparisonData.target, InvariantComparison.targetIndex, Association.conjugateFullIndex,
    WeylSectionComparisonData.representative, InvariantComparison.targetRepresentative,
    unitaryOrbitRepresentativeBaseEquiv, Equiv.symm, Equiv.coe_fn_mk,
    WeylOrbits.conjugateRepresentative, WeylOrbits.pullbackRepresentative,
    IrreducibleAdmissibleRep.pullback, WeylOrbits.leviPullback, WeylOrbits.compactPoint] at ⊢
  dsimp only [WeylOrbits.compactPoint, conjugationFunctor, SmoothRep.pullbackFunctor] at h
  with_reducible_and_instances exact h

/-- The comparison at the unit parameter preserves the inverse-formal-degree
product forms of the two Fourier fibers when it preserves the dynamic ones, for
compatible quotient Haar measures and the I.1 normalization. -/
theorem fiberForm_comparisonAtOne (hn : SourceMeasure.IntrinsicQuotientNormalization a muM d)
    (hB : IsSquareIntegrableModCentralSubgroup (C.normalization t).center
      (C.normalization t).central (B).representation (C.normalization t).quotientMeasure)
    (hi : (B).representation.IsIrreducible)
    (Dg : ActualConjugateLeviCoherence.LeviNormalization χg Bg)
    (hcompat : ActualConjugateLeviCoherence.CompatibleHaar χ B (d t.1).compact
      (WeylOrbits.compactPoint (C.centralizer_le t.1) (d t.1).compact n)
      (normalizationAt (C.normalization t) B hB hi) Dg)
    (T : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ g B (d t.1).compact
      (d t.1).compact P₀ P₁)
    (hT : ∀ u u', (ActualConjugateLeviCoherence.formalDegreeForm χg hG Bg Dg (d t.1).compact
        (d t.1).isCompact P₁ (zg 1)).inner (T 1 u) (T 1 u') =
      (ActualConjugateLeviCoherence.formalDegreeForm χ hG B
        (normalizationAt (C.normalization t) B hB hi) (d t.1).compact (d t.1).isCompact P₀
        1).inner u u')
    (v w : WeylSections.orbitFiber A.val) :
    (rationalSemistandardFourierFiberForm hG a ha muM d hdelta (C.target t q n)
        (C.representative t q n A)).inner
        (comparisonAtOne (r₀) (r₁) (d t.1) (d q) (C.centralizer_le t.1) n (C.sameCompact t.1 q)
          A.val.obj T v)
        (comparisonAtOne (r₀) (r₁) (d t.1) (d q) (C.centralizer_le t.1) n (C.sameCompact t.1 q)
          A.val.obj T w) =
      (rationalSemistandardFourierFiberForm hG a ha muM d hdelta t A).inner v w := by
  have h := formalDegreeForm_comparisonAtOne (r₀) (r₁) (d t.1) (d q) (C.centralizer_le t.1) n
    (C.sameCompact t.1 q) A.val.obj (hdelta t.1) (hdelta q)
    (compactOpenCofinal_of_nonarchimedean _) (compactOpenCofinal_of_nonarchimedean _)
    (compactOpenCofinal t.1 (d t.1)) (compactOpenCofinal q (d q))
    ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (muM t.1)
    (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha muM t A)
    A.val.property.1
    ((chosenLeviModel q).splitCenter (a q))
    ((chosenLeviModel q).splitCenter_le_center (a q) (ha q)) (muM q)
    (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha muM (C.target t q n)
      (C.representative t q n A))
    (C.representative t q n A).val.property.1
    (normalizationAt (C.normalization t) B hB hi) Dg
    (sourceFiberFormalDegree_eq C t A hB hi hn (compactOpenCofinal_of_nonarchimedean _)).symm
    (targetFiberFormalDegree_eq C t q n A hB hi hn Dg hcompat
      (compactOpenCofinal_of_nonarchimedean _) (compactOpenCofinal_of_nonarchimedean _)).symm
    T hT v w
  delta rationalSemistandardFourierFiberForm rationalSemistandardFourierProductForm
    WeylSectionComparisonData.target InvariantComparison.targetIndex Association.conjugateFullIndex
    WeylSectionComparisonData.representative InvariantComparison.targetRepresentative
    unitaryOrbitRepresentativeBaseEquiv WeylOrbits.conjugateRepresentative
    WeylOrbits.pullbackRepresentative IrreducibleAdmissibleRep.pullback WeylOrbits.leviPullback
    WeylOrbits.compactPoint at ⊢
  dsimp (config := { instances := true }) only [Equiv.symm_mk, Equiv.coe_fn_mk,
    CategoryTheory.ObjectProperty.FullSubcategory.obj, Subtype.coe_mk] at ⊢
  dsimp (config := { instances := true }) only [WeylOrbits.compactPoint,
    conjugationFunctor, SmoothRep.pullbackFunctor] at h
  with_reducible_and_instances exact h

open private unitaryFamilyOfComparison in WeylSections.IsActualFamily
open RationalSemistandard.WeylSections in

set_option backward.isDefEq.respectTransparency.types false in
/-- **Lemma V.3.1** (Waldspurger 2003) in the fibers of the actual Fourier family:
the actual normalized comparison preserves the coefficient map and the
inverse-formal-degree product form at every unitary representative. -/
theorem rationalSemistandardFourierFiberTransport :
    RationalSemistandardFourierFiberTransportStatement a ha muM d hdelta C := by
  intro hn t q n A
  obtain ⟨hB, hi, Dg, U, hT⟩ := (C.fiberComparison_isActual t q n).2 A
  obtain ⟨-, hcompat, -, -, -, hPCF⟩ := U.property
  obtain ⟨-, hcoef, hform⟩ := hPCF 1
  let T := unitaryFamilyOfComparison χ B (d t.1).compact
    (WeylOrbits.compactPoint (C.centralizer_le t.1) (d t.1).compact n) P₀ P₁ U.val
  rw [eq_of_heq hT]
  refine ⟨fun v => ?_, fun v w => ?_⟩
  · have h := fiberCoefficient_comparisonAtOne a ha muM d hdelta C t q n A hB hi Dg T
      (by
        dsimp only [T, unitaryFamilyOfComparison, id]
        with_reducible_and_instances exact hcoef) v
    with_reducible_and_instances exact h
  · have h := fiberForm_comparisonAtOne a ha muM d hdelta C t q n A hn hB hi Dg hcompat T
      (by
        dsimp only [T, unitaryFamilyOfComparison, id]
        with_reducible_and_instances exact hform) v w
    with_reducible_and_instances exact h

end Langlands.HarishChandraSchwartz
