import Langlands.Representation.Plancherel.ActualConjugateLeviComparisonRegularity
import Langlands.Representation.Plancherel.ActualConjugateLeviIdentityLaw

/-! # Transport of actual translated comparisons across inducing representatives -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 400000

universe u uV uW

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct NNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Plancherel

open Aubert.General Induction
open ActualConjugateLeviTensor (coefficientCongr coefficientCongr_eval)

namespace CompactInduction

variable {H : Type u} [Group H] [TopologicalSpace H]
  [LocallyCompactSpace H] [NonarchimedeanGroup H] [SecondCountableTopology H]
  {P M U : Subgroup H}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set H))
  {A : SmoothRep.{0, u, uV} ℂ M} {B : SmoothRep.{0, u, uW} ℂ M}
  (e : A.representation.Equiv B.representation) (K : OpenSubgroup H)
  (huni : IsUnimodularModulus U hU)
  [T2Space H] [MeasurableSpace H] [BorelSpace H] [LocallyCompactSpace P]
  (hK : IsCompact (K : Set H)) (hP : IsClosed (P : Set H)) (hm : Continuous h.projection)
  (hPK : ∀ g : H, ∃ q ∈ P, ∃ k ∈ K, g = q * k)
  (hG : ∀ g : H, Measure.modularCharacter g = 1)
  (hδ : ∀ q : P, Measure.modularCharacter q =
    (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0))
  (hA : A.IsAdmissible) (hB : B.IsAdmissible)

/-- Inducing transport preserves the actual coefficient integral for the
same compact probability measure. -/
theorem leviCoefficientMap_transport (v : leviProductInducedCoefficientObject h hU A) :
    leviCoefficientMap h hU B K huni hK hP hm hPK hG hδ hB
        (coefficientCongr h hU huni e v) =
      leviCoefficientMap h hU A K huni hK hP hm hPK hG hδ hA v := by
  apply LocallyConstant.ext
  intro x
  rw [leviCoefficientMap_integral, leviCoefficientMap_integral]
  apply integral_congr_ae
  filter_upwards [] with k
  exact (congrArg (TensorProduct.lift (smoothDualPairing B.representation).flip)
    (coefficientCongr_eval h hU huni e v ((k : H) * x, k))).trans
      (productCoefficientLeviEquiv_pairing e _)

end CompactInduction

namespace ActualConjugateLeviCoherence

open StandardIntertwining DynamicOppositeStandardIntertwining
open DynamicCommonLeviComposition DynamicCommonLeviCompact ActualCommonLeviTensor
open ActualCommonLeviCoherence ActualConjugateLeviTwist

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  ActualCommonLeviV3.ambientMeasurable ActualCommonLeviV3.ambientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in
set_option quotPrecheck false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G
set_option hygiene false in
local notation "Gpts" => RationalPoint F G.X

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup Gpts) (hK : IsCompact (K : Set Gpts))
  (P : ParabolicPresentation χ K)

set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "pU" => ActualCommonLeviV3.unitaryParameter χ
set_option hygiene false in
local notation "Tw" A:max z:max => twistObject χ (pU z) A

section Transport

variable {A B : SmoothRep.{0, u, uV} ℂ (levi χ)}

/-- The equivalence of inducing objects after a shared unitary twist. -/
abbrev twistInducingTransport (e : A.representation.Equiv B.representation) (z : Xu) :
    (Tw A z).representation.Equiv (Tw B z).representation :=
  twistEquiv (parameterTransport χ (pU z)).val.toMonoidHom
    (rho := A.representation) (sigma := B.representation) e

/-- Transport between the actual fibers at one parabolic, along an
isomorphism of the displayed twisted inducing objects. -/
abbrev representativeTransport (z w : Xu)
    (e : (Tw A z).representation.Equiv (Tw B w).representation) :
    (fiber χ A K P z).representation.Equiv (fiber χ B K P w).representation :=
  coefficientCongr (commonDecomposition χ P.cocharacter P.centralizer_eq)
    (radical_isClosed P.cocharacter)
    (DynamicOppositeCanonicalScalar.radical_unimodular P.cocharacter hG) e

/-- The two coefficient maps agree after transport of the inducing object. -/
theorem representativeTransport_coefficientMap
    (d : LeviNormalization χ A) (d' : LeviNormalization χ B) (z w : Xu)
    (e : (Tw A z).representation.Equiv (Tw B w).representation) (v : fiber χ A K P z) :
    coefficientMap χ hG B d' K hK P w (representativeTransport χ hG K P z w e v) =
      coefficientMap χ hG A d K hK P z v := by
  delta coefficientMap ActualCommonLeviV3.coefficientMap
  have hA : (Tw A z).IsAdmissible := (ActualCommonLeviV3.unitaryTwist_squareIntegrable χ A
    d.center d.central d.quotientMeasure d.squareIntegrable z).1
  have hB : (Tw B w).IsAdmissible := (ActualCommonLeviV3.unitaryTwist_squareIntegrable χ B
    d'.center d'.central d'.quotientMeasure d'.squareIntegrable w).1
  have : T2Space Gpts := rationalPoint_t2Space F G
  with_reducible_and_instances
    exact CompactInduction.leviCoefficientMap_transport
      (commonDecomposition χ P.cocharacter P.centralizer_eq) (radical_isClosed P.cocharacter) e K
      (DynamicOppositeCanonicalScalar.radical_unimodular P.cocharacter hG) hK
      (DynamicOppositeCanonicalScalar.parabolic_isClosed P.cocharacter)
      (commonProjection_continuous χ P.cocharacter P.centralizer_eq)
      (ActualCommonLeviV3.iwasawa_sets K P.cocharacter P.iwasawa)
      (ActualCommonLeviV3.ambient_modularCharacter hG)
      (ActualCommonLeviV3.common_modularCharacter χ hG P.cocharacter P.centralizer_eq) hA hB v

/-- A fixed untwisted tensor transport induces a fixed map in the compact
charts, allowing the two parameter functions to differ. -/
theorem representativeTransport_chartValue_const {Z : Type*} (z w : Z → Xu)
    (e : ∀ t, (Tw A (z t)).representation.Equiv (Tw B (w t)).representation)
    (V : CoefficientTensor A → CoefficientTensor B)
    (hV : ∀ t v, untwistValue χ B (pU (w t)) (coefficientTensorCongr (e t) v) =
      V (untwistValue χ A (pU (z t)) v)) (t t' : Z) :
    chartValue (fun s => unitaryChart χ hG A K hK P (z s))
        (fun s => unitaryChart χ hG B K hK P (w s))
        (fun s => (representativeTransport χ hG K P (z s) (w s) (e s)).toLinearMap) t =
      chartValue (fun s => unitaryChart χ hG A K hK P (z s))
        (fun s => unitaryChart χ hG B K hK P (w s))
        (fun s => (representativeTransport χ hG K P (z s) (w s) (e s)).toLinearMap) t' := by
  refine compactValue_const_of_eval hG K hK χ P.cocharacter P.centralizer_eq P.iwasawa A
    χ P.cocharacter P.centralizer_eq P.iwasawa B (fun s => pU (z s)) (fun s => pU (w s))
    (fun s => (representativeTransport χ hG K P (z s) (w s) (e s)).toLinearMap)
    1 K.one_mem V ?_ t t'
  intro s f k
  have hk : ((1 : Gpts), (1 : Gpts))⁻¹ * (k : Gpts × Gpts) = k := by
    change (1 : Gpts × Gpts)⁻¹ * _ = _
    simp only [inv_one, one_mul]
  rw [hk]
  have he := coefficientCongr_eval (commonDecomposition χ P.cocharacter P.centralizer_eq)
    (radical_isClosed P.cocharacter)
    (DynamicOppositeCanonicalScalar.radical_unimodular P.cocharacter hG) (e s) f (k : Gpts × Gpts)
  with_reducible_and_instances
    exact (congrArg (untwistValue χ B (pU (w s))) he).trans (hV s _)

private theorem twist_chartValue_const_reindex
    (e : A.representation.Equiv B.representation) {Z : Type*} (f : Z → Xu) (z w : Z) :
    chartValue (fun s => unitaryChart χ hG A K hK P (f s))
        (fun s => unitaryChart χ hG B K hK P (f s))
        (fun s => (representativeTransport χ hG K P (f s) (f s)
          (twistInducingTransport χ e (f s))).toLinearMap) z =
      chartValue (fun s => unitaryChart χ hG A K hK P (f s))
        (fun s => unitaryChart χ hG B K hK P (f s))
        (fun s => (representativeTransport χ hG K P (f s) (f s)
          (twistInducingTransport χ e (f s))).toLinearMap) w :=
  representativeTransport_chartValue_const χ hG K hK P f f
    (fun s => twistInducingTransport χ e (f s))
    (coefficientTensorCongr e)
    (fun s => productCompactTwistTensorEquiv_natural (leviNormCharacters χ)
      (parameterTransport χ (pU (f s))) e) z w

/-- Twisting a fixed inducing isomorphism gives a fixed map in the compact
charts. -/
theorem representativeTransport_twist_chartValue_const
    (e : A.representation.Equiv B.representation) (z w : Xu) :
    chartValue (unitaryChart χ hG A K hK P) (unitaryChart χ hG B K hK P)
        (fun s => (representativeTransport χ hG K P s s (twistInducingTransport χ e s)).toLinearMap) z =
      chartValue (unitaryChart χ hG A K hK P) (unitaryChart χ hG B K hK P)
        (fun s => (representativeTransport χ hG K P s s (twistInducingTransport χ e s)).toLinearMap) w :=
  twist_chartValue_const_reindex χ hG K hK P e (fun z => z) z w

end Transport

section Comparison

variable (g : K) (A B : SmoothRep.{0, u, uV} ℂ (levi χ))

set_option hygiene false in
local notation "gG" => (g : Gpts)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso gG).hom)
set_option hygiene false in
local notation "Ag" => conjugateRepresentation χ gG A
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ gG B
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ gG
set_option hygiene false in
local notation "Twg" C:max z:max =>
  twistObject χg (ActualCommonLeviV3.unitaryParameter χg z) C

variable (Q : ParabolicPresentation χg K) (w : Xu → Xu)
  (S : ∀ z, (Tw B z).representation.Equiv (Tw A (w z)).representation)
  (T : ∀ z, (Twg Ag (zg (w z))).representation.Equiv (Twg Bg (zg z)).representation)

set_option hygiene false in
local notation "TrS" z:max => representativeTransport χ hG K P z (w z) (S z)
set_option hygiene false in
local notation "TrT" z:max => representativeTransport χg hG K Q (zg (w z)) (zg z) (T z)
set_option hygiene false in
local notation "cB" => unitaryChart χ hG B K hK P
set_option hygiene false in
local notation "cA" => unitaryChart χ hG A K hK P
set_option hygiene false in
local notation "cAg" => unitaryChart χg hG Ag K hK Q
set_option hygiene false in
local notation "cBg" => unitaryChart χg hG Bg K hK Q

/-- An actual comparison commutes with inducing transport and continuous
parameter change when the two transports have constant compact-chart values. -/
theorem actualComparison_representative_transport
    (dA : LeviNormalization χ A) (dgA : LeviNormalization χg Ag)
    (dB : LeviNormalization χ B) (dgB : LeviNormalization χg Bg)
    (UA : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ gG A K K P Q)
    (UB : ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ gG B K K P Q)
    (hUA : IsActualComparison χ hG A K hK g dA dgA P Q (by with_reducible_and_instances exact UA))
    (hUB : IsActualComparison χ hG B K hK g dB dgB P Q (by with_reducible_and_instances exact UB))
    (hw : Continuous w)
    (hS : ∀ z z', chartValue cB (fun s => cA (w s)) (fun s => (TrS s).toLinearMap) z =
      chartValue cB (fun s => cA (w s)) (fun s => (TrS s).toLinearMap) z')
    (hT : ∀ z z', chartValue (fun s => cAg (zg (w s))) (fun s => cBg (zg s))
        (fun s => (TrT s).toLinearMap) z =
      chartValue (fun s => cAg (zg (w s))) (fun s => cBg (zg s))
        (fun s => (TrT s).toLinearMap) z')
    (z : Xu) (v : fiber χ B K P z) :
    (TrT z) (UA (w z) ((TrS z) v)) = UB z v := by
  have hfinA := actualComparison_locallyFinite χ hG A K hK g P dA dgA Q UA hUA
  have hfinB := actualComparison_locallyFinite χ hG B K hK g P dB dgB Q UB hUB
  have hfinAw := isLocallyFiniteFamily_chartValue_reindex
    cA (fun z => cAg (zg z)) (fun z => (UA z).toLinearMap) hfinA w hw
  have hfin := isLocallyFiniteFamily_chartValue_comp₃ cB
    (fun z => cA (w z)) (fun z => cAg (zg (w z))) (fun z => cBg (zg z))
    (fun z => (TrS z).toLinearMap) (fun z => (UA (w z)).toLinearMap)
    (fun z => (TrT z).toLinearMap) hS hfinAw hT
  have hcoef (z : Xu) (v : fiber χ B K P z) :
      coefficientMap χg hG Bg dgB K hK Q (zg z) ((TrT z) (UA (w z) ((TrS z) v))) =
        coefficientMap χ hG B dB K hK P z v :=
    (representativeTransport_coefficientMap χg hG K hK Q dgA dgB (zg (w z)) (zg z)
      (T z) (UA (w z) ((TrS z) v))).trans
      ((actualComparison_coefficientMap χ hG A K hK g P dA dgA Q UA hUA (w z) ((TrS z) v)).trans
        (representativeTransport_coefficientMap χ hG K hK P dB dA z (w z) (S z) v))
  have hinj (z : Xu) (hz : z ∈ {w | Function.Injective (coefficientMap χ hG B dB K hK P w)}) :
      Function.Injective (coefficientMap χ hG B dB K hK P z) := hz
  have hsurj (z : Xu) : Function.Surjective (UB z) :=
    (actualComparison_bijective χ hG B K hK g P dB dgB Q UB hUB z).2
  unfold chartValue at hfin hfinB
  with_reducible_and_instances
    exact eq_of_coefficient_dense cB (fun z => cBg (zg z))
      (fun z => coefficientMap χ hG B dB K hK P z)
      (fun z => coefficientMap χg hG Bg dgB K hK Q (zg z))
      (fun z => (TrT z).toLinearMap.comp ((UA (w z)).toLinearMap.comp (TrS z).toLinearMap))
      (fun z => (UB z).toLinearMap) hcoef
      (actualComparison_coefficientMap χ hG B K hK g P dB dgB Q UB hUB) hsurj
      (coefficientMap_injective_dense χ hG B K hK dB P) hinj
      hfin.weaklyContinuous hfinB.weaklyContinuous z v

set_option maxHeartbeats 1600000 in
omit w S T in
/-- Actual comparisons commute with fixed inducing isomorphisms twisted by
the common unitary parameter on each side. -/
theorem actualComparison_inducing_transport
    (s : B.representation.Equiv A.representation)
    (t : (Ag).representation.Equiv (Bg).representation)
    (dA : LeviNormalization χ A) (dgA : LeviNormalization χg Ag)
    (dB : LeviNormalization χ B) (dgB : LeviNormalization χg Bg)
    (UA : ActualComparison χ hG A K hK g dA dgA P Q)
    (UB : ActualComparison χ hG B K hK g dB dgB P Q)
    (z : Xu) (v : fiber χ B K P z) :
    representativeTransport χg hG K Q (A := Ag) (B := Bg) (zg z) (zg z)
        (twistInducingTransport χg (A := Ag) (B := Bg) t (zg z))
        (by
          with_reducible_and_instances
            exact UA.val z (representativeTransport χ hG K P (A := B) (B := A) z z
              (twistInducingTransport χ (A := B) (B := A) s z) v)) =
      (by with_reducible_and_instances exact UB.val z v) := by
  have hc : Continuous (fun z : Xu => z) := continuous_id
  with_reducible_and_instances
    exact actualComparison_representative_transport χ hG K hK P g A B Q (fun z => z)
      (twistInducingTransport χ s) (fun z => twistInducingTransport χg t (zg z))
      dA dgA dB dgB UA.val UB.val UA.property UB.property hc
      (representativeTransport_twist_chartValue_const χ hG K hK P s)
      (twist_chartValue_const_reindex χg hG K hK Q t zg) z v

end Comparison

end ActualConjugateLeviCoherence
end Langlands.Plancherel
