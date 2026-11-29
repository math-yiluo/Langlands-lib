import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionTwist
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.OrbitSectionComparison

/-! # Compact charts of actual semistandard Weyl fiber comparisons -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.CoefficientFiber

open ActualCommonLeviCoherence DynamicCommonLeviComposition TranslatedCoefficientValue

section Evaluation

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

/-- The identity translation from the source-normalized dynamic coefficient
fiber to the intrinsic one keeps every value, read through the identity
conjugation of coefficient tensors. -/
theorem fiberEquiv_eval
    (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))
    (Y : leviProductInducedCoefficientObject D₀ hU₀ A) (x : H × H) :
    Induction.eval ((parabolic p).prod (parabolic p))
        (inducingRepresentation ((D₁).prod (D₁)) ((hU₁).prod (hU₁))
          (productLeviObject (intrinsicInducing χ hχ A) (intrinsicInducing χ hχ A).contragredient))
        (fiberEquiv r d χ hχ A Y) x =
      conjugateValue 1 (leviMembership χ hχ) A
        (Induction.eval ((DynamicOppositeStandardIntertwining.parabolic r.hom).prod
            (DynamicOppositeStandardIntertwining.parabolic r.hom))
          (leviInflatedInducingRepresentation ((D₀).prod (D₀)) ((hU₀).prod (hU₀))
            (productLeviObject A A.contragredient)) Y x) := by
  have := ActualCommonLeviTensor.quotientCompact d.compact d.isCompact r.hom
    (comparisonParabolic r d χ hχ).iwasawa
  have := Induction.compactSpace_leftQuotient_of_compact_representatives
    (parabolic p) d.isCompact (fun x => by
      obtain ⟨q, k, hx⟩ := d.factorization x
      exact ⟨q, q.property, k, k.property, hx⟩)
  have hpe : DynamicOppositeStandardIntertwining.parabolic r.hom = parabolic p :=
    congrArg (fun P : SubgroupFunctor G => P.carrier (Over.mk (𝟙 _))) r.parabolic_eq
  have hre : DynamicOppositeStandardIntertwining.radical r.hom = radical p :=
    congrArg (fun U : SubgroupFunctor G => U.carrier (Over.mk (𝟙 _))) r.radical_eq
  have hp : ∀ x : H, x ∈ parabolic p ↔
      (1 : H)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.parabolic r.hom := by
    intro x
    simp only [inv_one, one_mul, mul_one, hpe]
  have hu : ∀ x : H, x ∈ radical p ↔
      (1 : H)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.radical r.hom := by
    intro x
    simp only [inv_one, one_mul, mul_one, hre]
  have h1 := productInducedCoefficientLeviEquiv_eval D₁ hU₁ (intrinsicInducing χ hχ A) hδ₁
    ((productInducedCoefficientLeviEquiv D₁ hU₁ (intrinsicInducing χ hχ A) hδ₁).symm
      (CoefficientConjugation.leviCoefficientLeftTranslation D₀ D₁ 1 hp
        (leviMembership χ hχ) hu hU₀ hU₁ hδ₀ hδ₁ A Y)) x
  rw [Representation.Equiv.apply_symm_apply] at h1
  have h2 := leviCoefficientLeftTranslation_eval D₀ D₁ 1 hp (leviMembership χ hχ) hu hU₀ hU₁
    hδ₀ hδ₁ A Y x
  have h3 : ((1 : H), (1 : H))⁻¹ * x = x := by
    change (1 : H × H)⁻¹ * x = x
    rw [inv_one, one_mul]
  rw [h3] at h2
  exact h1.symm.trans h2

end Evaluation

end Langlands.HarishChandraSchwartz.RationalSemistandard.CoefficientFiber

namespace Langlands.Plancherel.TranslatedCoefficientValue

section TransportTarget

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  {A B : SmoothRep.{0, u, uV} ℂ M} {V : Type*} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (G × G) V}

/-- Into an irreducible admissible representation, a fiber identification
followed by product transport can be inverted through any other inducing
equivalence. -/
theorem trans_transport_symm_apply (hB : B.IsAdmissible) (hi : B.representation.IsIrreducible)
    (E : ρ.Equiv (productInducedCoefficientObject h hU A).representation)
    (a b : A.representation.Equiv B.representation)
    (y : productInducedCoefficientObject h hU B) :
    (E.trans (productInducedCoefficientTransport h hU b))
        ((E.trans (productInducedCoefficientTransport h hU a)).symm y) = y := by
  have hy : (E.trans (productInducedCoefficientTransport h hU a))
      ((E.trans (productInducedCoefficientTransport h hU a)).symm y) = y :=
    Representation.Equiv.apply_symm_apply _ _
  exact (productInducedCoefficientTransport_eq_of_target h hU hB hi b a _).trans hy

/-- Into an irreducible admissible representation, a fiber identification
followed by product transport does not depend on the inducing equivalence. -/
theorem trans_transport_apply_eq (hB : B.IsAdmissible) (hi : B.representation.IsIrreducible)
    (E : ρ.Equiv (productInducedCoefficientObject h hU A).representation)
    (a b : A.representation.Equiv B.representation) (y : V) :
    (E.trans (productInducedCoefficientTransport h hU a)) y =
      (E.trans (productInducedCoefficientTransport h hU b)) y :=
  productInducedCoefficientTransport_eq_of_target h hU hB hi a b (E y)

end TransportTarget

end Langlands.Plancherel.TranslatedCoefficientValue

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence TranslatedCoefficientValue

section Source

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p : SemistandardSpectralIndex i}
  (m : LeviModel p) (d : CompactData p)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p)

set_option hygiene false in
local notation "H" => rationalPoints G
set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "B" A:max => dynamicInducing r (A).val.obj
set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters
  (DynamicOppositeStandardIntertwining.normCharacters χ)
set_option hygiene false in
local notation "pU" => ActualCommonLeviV3.unitaryParameter χ
set_option hygiene false in
local notation "pT" => DynamicOppositeStandardIntertwining.parameterTransport χ
set_option hygiene false in
local notation "eT" => m.unitaryCoordinates.toMulEquiv
set_option hygiene false in
local notation "Az" z:max => unitaryOrbitParameterRepresentative m.normCharacters π eT z
set_option hygiene false in
local notation "uz" z:max => unitaryTorusParameter m.normCharacters eT z
set_option hygiene false in
local notation "h₀" => reverseLeviMembership r
set_option hygiene false in
local notation "h₁" => CoefficientFiber.leviMembership χ r.levi_eq
set_option hygiene false in
local notation "A₀" => baseRepresentative m π
set_option hygiene false in
local notation "c" z:max => dynamicParameter m r z
set_option hygiene false in
local notation "Sz" z:max s:max => sourceTwistEquiv m π r z s
set_option hygiene false in
local notation "νL" => DynamicOppositeStandardIntertwining.leviNormCharacters χ
set_option hygiene false in
local notation "TrS" z:max s:max => representativeTransport χ hG K P₀ s (s * c z) (Sz z s)
set_option hygiene false in
local notation "Tw1" z:max => ActualCommonLeviTensor.twistObject χ (pU 1) (B (Az z))
set_option hygiene false in
local notation "evI" A:max => Induction.eval ((parabolic p).prod (parabolic p))
  (inducingRepresentation ((decomposition p).prod (decomposition p))
    ((isClosed_radical p).prod (isClosed_radical p)) (productLeviObject (A) (A).contragredient))

omit [LocallyOfFiniteType G.X.hom] in
theorem parameterTransport_one_apply (x : DynamicOppositeStandardIntertwining.levi χ) :
    (pT (pU 1)).val x = 1 := by
  rw [map_one, map_one]
  rfl

/-- The explicit identity of carriers from the intrinsic reading of the
dynamic source object at one to the twisted representative. -/
def sourceBackEquiv (z : Fin (rationalImageRank m.scheme) → Circle) :
    (CoefficientFiber.intrinsicInducing χ r.levi_eq (Tw1 z)).representation.Equiv
      (Az z).val.obj.representation :=
  conjugateTwistBackEquiv νL (h₀) (h₁) (pT (pU 1)) (Az z).val.obj
    (fun _ => parameterTransport_one_apply r _)

/-- The source fiber identification with the explicit carrier identity. -/
def sourceFiberEquiv' (z : Fin (rationalImageRank m.scheme) → Circle) :=
  (CoefficientFiber.fiberEquiv r d χ r.levi_eq (Tw1 z)).trans
    (productInducedCoefficientTransport (decomposition p) (isClosed_radical p)
      (sourceBackEquiv m π r z))

/-- Reading back through the library source identification and forward
through the explicit one is the identity. -/
theorem sourceFiberEquiv'_symm_apply (z : Fin (rationalImageRank m.scheme) → Circle)
    (y : orbitFiber (Az z).val) :
    sourceFiberEquiv' m d π r z ((sourceFiberEquiv r d (Az z).val.obj).symm y) = y := by
  have hB := (Az z).val.property.2
  have hi := (Az z).val.property.1
  unfold sourceFiberEquiv sourceFiberEquiv'
  with_reducible_and_instances
    exact trans_transport_symm_apply (decomposition p) (isClosed_radical p) hB hi
      (CoefficientFiber.fiberEquiv r d χ r.levi_eq (Tw1 z)) _ (sourceBackEquiv m π r z) y

/-- Untwisted source values after the twist comparison are the identity
conjugates of the intrinsic untwisted values. -/
theorem sourceValue (z : Fin (rationalImageRank m.scheme) → Circle)
    (Y : ActualCommonLeviCoherence.fiber χ (B (Az z)) K P₀ 1) (x : H × H) :
    untwistValue χ (B (A₀)) (pU (1 * c z))
        (fiberEval χ (P₀).cocharacter (P₀).centralizer_eq (B (A₀)) (pU (1 * c z)) ((TrS z 1) Y) x) =
      conjugateValue 1 (h₀) π.obj (productCompactTwistTensorEquiv m.normCharacters (uz z) π.obj
        ((evI ((Az z).val.obj)) (sourceFiberEquiv' m d π r z Y) x)) := by
  have e2 := ActualConjugateLeviTensor.coefficientCongr_eval (DynamicCommonLeviComposition.commonDecomposition χ (P₀).cocharacter (P₀).centralizer_eq)
    (DynamicOppositeStandardIntertwining.radical_isClosed (P₀).cocharacter)
    (DynamicOppositeCanonicalScalar.radical_unimodular (P₀).cocharacter hG) (Sz z 1) Y x
  have e4 := CoefficientFiber.fiberEquiv_eval r d χ r.levi_eq (Tw1 z) Y x
  have e3 := untwist_conjugateTwistTwistEquiv m.normCharacters νL (h₀) (h₁) π.obj (uz z)
    (pT (pU 1)) (pT (pU (1 * c z))) (dynamicParameter_mul_apply m r z 1)
    (fun x => parameterTransport_one_apply r _)
    (fiberEval χ (P₀).cocharacter (P₀).centralizer_eq (B (Az z)) (pU 1) Y x)
  have e3' : untwistValue χ (B (A₀)) (pU (1 * c z))
      (productCoefficientLeviEquiv (Sz z 1)
        (fiberEval χ (P₀).cocharacter (P₀).centralizer_eq (B (Az z)) (pU 1) Y x)) =
      conjugateValue 1 (h₀) π.obj (productCompactTwistTensorEquiv m.normCharacters (uz z) π.obj
        (productCoefficientLeviEquiv (sourceBackEquiv m π r z)
          (conjugateValue 1 (h₁) (Tw1 z)
            (fiberEval χ (P₀).cocharacter (P₀).centralizer_eq (B (Az z)) (pU 1) Y x)))) := e3
  have e4' : (evI (CoefficientFiber.intrinsicInducing χ r.levi_eq (Tw1 z)))
      (CoefficientFiber.fiberEquiv r d χ r.levi_eq (Tw1 z) Y :
        productInducedCoefficientObject (decomposition p) (isClosed_radical p)
          (CoefficientFiber.intrinsicInducing χ r.levi_eq (Tw1 z))) x =
      conjugateValue 1 (h₁) (Tw1 z)
        (Induction.eval ((DynamicOppositeStandardIntertwining.parabolic χ).prod
            (DynamicOppositeStandardIntertwining.parabolic χ))
          (leviInflatedInducingRepresentation
            ((DynamicCommonLeviComposition.commonDecomposition χ χ
              (r.levi_eq.trans r.levi_eq.symm)).prod
              (DynamicCommonLeviComposition.commonDecomposition χ χ
                (r.levi_eq.trans r.levi_eq.symm)))
            ((DynamicOppositeStandardIntertwining.radical_isClosed χ).prod
              (DynamicOppositeStandardIntertwining.radical_isClosed χ))
            (productLeviObject (Tw1 z) (Tw1 z).contragredient)) Y x) := by
    with_reducible_and_instances exact e4
  have e6 : productCoefficientLeviEquiv (sourceBackEquiv m π r z)
      ((evI (CoefficientFiber.intrinsicInducing χ r.levi_eq (Tw1 z)))
        (CoefficientFiber.fiberEquiv r d χ r.levi_eq (Tw1 z) Y :
        productInducedCoefficientObject (decomposition p) (isClosed_radical p)
          (CoefficientFiber.intrinsicInducing χ r.levi_eq (Tw1 z)))
        x) = (evI ((Az z).val.obj)) (sourceFiberEquiv' m d π r z Y) x := by
    have e6a := Representation.Equiv.trans_apply
      (CoefficientFiber.fiberEquiv r d χ r.levi_eq (Tw1 z))
      (productInducedCoefficientTransport (decomposition p) (isClosed_radical p)
        (sourceBackEquiv m π r z)) Y
    have e6b := productInducedCoefficientTransport_eval (decomposition p) (isClosed_radical p)
      (sourceBackEquiv m π r z) (CoefficientFiber.fiberEquiv r d χ r.levi_eq (Tw1 z) Y :
        productInducedCoefficientObject (decomposition p) (isClosed_radical p)
          (CoefficientFiber.intrinsicInducing χ r.levi_eq (Tw1 z))) x
    unfold sourceFiberEquiv'
    rw [e6a]
    exact e6b.symm
  refine (congrArg (untwistValue χ (B (A₀)) (pU (1 * c z))) e2).trans (e3'.trans ?_)
  have e7 := (congrArg (productCoefficientLeviEquiv (sourceBackEquiv m π r z)) e4'.symm).trans e6
  exact congrArg (fun w => conjugateValue 1 (h₀) π.obj
    (productCompactTwistTensorEquiv m.normCharacters (uz z) π.obj w)) e7

set_option hygiene false in
local notation "pCR" z:max => parameterCompactRestriction (π := π) (decomposition p)
  (isClosed_radical p) eT d.compact (isClosed_parabolic p) d.isCompact
  m.continuous_normCharacters d.projection_continuous d.factorization z
set_option hygiene false in
local notation "ucS" w:max => unitaryChart χ hG (B (A₀)) K d.isCompact P₀ w

/-- The source chart at a torus parameter: the intrinsic compact picture of
the twisted representative, read in the dynamic compact chart of the base
object at the shifted parameter. -/
def sourceChart (z : Fin (rationalImageRank m.scheme) → Circle) :
    ProductInducedCompactPicture (decomposition p) d.compact π.obj →ₗ[ℂ]
      ActualCommonLeviCompactTensor.compactFiber χ K (P₀).cocharacter (P₀).centralizer_eq
        (B (A₀)) :=
  (ucS (1 * c z)).toLinearMap ∘ₗ (TrS z 1).toLinearMap ∘ₗ
    (sourceFiberEquiv r d (Az z).val.obj).symm.toLinearMap ∘ₗ (pCR z).symm.toLinearMap

theorem sourceChart_apply (z : Fin (rationalImageRank m.scheme) → Circle)
    (f : ProductInducedCompactPicture (decomposition p) d.compact π.obj) :
    sourceChart m d π r z f = (ucS (1 * c z)) ((TrS z 1)
      ((sourceFiberEquiv r d (Az z).val.obj).symm ((pCR z).symm f))) := by
  simp only [sourceChart, LinearMap.comp_apply, Representation.Equiv.coe_toLinearMap,
    LinearEquiv.coe_coe]
  rfl

set_option maxHeartbeats 4000000 in
/-- The source chart does not depend on the torus parameter. -/
theorem sourceChart_eq (z z' : Fin (rationalImageRank m.scheme) → Circle)
    (f : ProductInducedCompactPicture (decomposition p) d.compact π.obj) :
    sourceChart m d π r z f = sourceChart m d π r z' f := by
  apply compactEval_injective hG K d.isCompact χ (P₀).cocharacter (P₀).centralizer_eq
    (P₀).iwasawa (B (A₀))
  funext k
  obtain ⟨kS, hkS⟩ : ∃ kS : d.compact.prod d.compact, (kS : H × H) = (k : H × H) :=
    ⟨⟨k.1, k.2⟩, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y, (pCR z).symm f = y := ⟨_, rfl⟩
  have a1 := congrArg (fun v => compactEval hG K d.isCompact χ (P₀).cocharacter
      (P₀).centralizer_eq (P₀).iwasawa (B (A₀)) v k)
    ((sourceChart_apply m d π r z f).trans (congrArg (fun y => (ucS (1 * c z)) ((TrS z 1)
      ((sourceFiberEquiv r d (Az z).val.obj).symm y))) hy1))
  have b1 := compactEval_compactTensorEquiv hG K d.isCompact χ (P₀).cocharacter
    (P₀).centralizer_eq (P₀).iwasawa (B (A₀)) (pU (1 * c z))
    ((TrS z 1) ((sourceFiberEquiv r d (Az z).val.obj).symm y1)) k
  have c1 := sourceValue m d π r z ((sourceFiberEquiv r d (Az z).val.obj).symm y1) (k : H × H)
  have c1' := c1.trans (congrArg (fun Y => conjugateValue 1 (h₀) π.obj
    (productCompactTwistTensorEquiv m.normCharacters (uz z) π.obj
      ((evI ((Az z).val.obj)) Y (k : H × H)))) (sourceFiberEquiv'_symm_apply m d π r z y1))
  have d1 := productInducedCompactEquiv_eval m.normCharacters (decomposition p) d.compact
    (isClosed_parabolic p) d.isCompact m.continuous_normCharacters d.projection_continuous
    (isClosed_radical p) d.factorization (uz z) π.obj y1 kS
  have f1 : (pCR z) y1 = f := by
    rw [← hy1]
    exact (pCR z).apply_symm_apply f
  have e1 := (congrArg (fun F => Induction.eval _ _ F kS) f1).symm.trans d1
  have m1 : conjugateValue 1 (h₀) π.obj (productCompactTwistTensorEquiv m.normCharacters (uz z)
      π.obj ((evI ((Az z).val.obj)) y1 (k : H × H))) =
      conjugateValue 1 (h₀) π.obj (Induction.eval _ _ f kS) := by
    rw [← hkS]
    exact congrArg (fun t => conjugateValue 1 (h₀) π.obj t) e1.symm
  have h1 := a1.trans (b1.trans (c1'.trans m1))
  obtain ⟨y2, hy2⟩ : ∃ y, (pCR z').symm f = y := ⟨_, rfl⟩
  have a2 := congrArg (fun v => compactEval hG K d.isCompact χ (P₀).cocharacter
      (P₀).centralizer_eq (P₀).iwasawa (B (A₀)) v k)
    ((sourceChart_apply m d π r z' f).trans (congrArg (fun y => (ucS (1 * c z')) ((TrS z' 1)
      ((sourceFiberEquiv r d (Az z').val.obj).symm y))) hy2))
  have b2 := compactEval_compactTensorEquiv hG K d.isCompact χ (P₀).cocharacter
    (P₀).centralizer_eq (P₀).iwasawa (B (A₀)) (pU (1 * c z'))
    ((TrS z' 1) ((sourceFiberEquiv r d (Az z').val.obj).symm y2)) k
  have c2 := sourceValue m d π r z' ((sourceFiberEquiv r d (Az z').val.obj).symm y2) (k : H × H)
  have c2' := c2.trans (congrArg (fun Y => conjugateValue 1 (h₀) π.obj
    (productCompactTwistTensorEquiv m.normCharacters (uz z') π.obj
      ((evI ((Az z').val.obj)) Y (k : H × H)))) (sourceFiberEquiv'_symm_apply m d π r z' y2))
  have d2 := productInducedCompactEquiv_eval m.normCharacters (decomposition p) d.compact
    (isClosed_parabolic p) d.isCompact m.continuous_normCharacters d.projection_continuous
    (isClosed_radical p) d.factorization (uz z') π.obj y2 kS
  have f2 : (pCR z') y2 = f := by
    rw [← hy2]
    exact (pCR z').apply_symm_apply f
  have e2 := (congrArg (fun F => Induction.eval _ _ F kS) f2).symm.trans d2
  have m2 : conjugateValue 1 (h₀) π.obj (productCompactTwistTensorEquiv m.normCharacters (uz z')
      π.obj ((evI ((Az z').val.obj)) y2 (k : H × H))) =
      conjugateValue 1 (h₀) π.obj (Induction.eval _ _ f kS) := by
    rw [← hkS]
    exact congrArg (fun t => conjugateValue 1 (h₀) π.obj t) e2.symm
  have h2 := a2.trans (b2.trans (c2'.trans m2))
  exact h1.trans h2.symm

end Source

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
