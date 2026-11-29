import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionActual
import Langlands.Representation.Plancherel.ActualConjugateLeviRepresentativeTransport
import Langlands.Representation.Plancherel.TranslatedCoefficientNaturality

/-! # Inducing naturality for actual semistandard Weyl comparisons -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open WeylOrbits WeylComparison WeylSections ActualConjugateLeviCoherence
open ActualCommonLeviCoherence (fiber)
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviTwist
open ActualCommonLeviTensor (twistObject)
open DynamicOppositeStandardIntertwining (normCharacters)
open DynamicCommonLeviComposition (commonDecomposition)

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
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  {hG : IsConnectedReductive G}

set_option hygiene false in
local notation "Hpts" => rationalPoints G
set_option hygiene false in
set_option quotPrecheck false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

namespace CoefficientFiber

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology

variable (r : CocharacterPresentation hG p) (d : CompactData p)
  (χ : Cochar) (hχ : Dynamic.centralizer χ = p.levi)
  {A B : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ)}
  {X Y : SmoothRep.{0, u, uV} ℂ (levi p)}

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

private theorem fiberEquiv_eq (A : SmoothRep.{0, u, uV} ℂ
    (DynamicOppositeStandardIntertwining.levi χ))
    [CompactSpace (LeftQuotient (DynamicOppositeStandardIntertwining.parabolic r.hom))]
    [CompactSpace (LeftQuotient (parabolic p))]
    (hp : ∀ x : Hpts, x ∈ parabolic p ↔
      (1 : Hpts)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.parabolic r.hom)
    (hu : ∀ x : Hpts, x ∈ radical p ↔
      (1 : Hpts)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.radical r.hom) :
    fiberEquiv r d χ hχ A =
      (CoefficientConjugation.leviCoefficientLeftTranslation D₀ D₁ 1 hp
        (leviMembership χ hχ) hu hU₀ hU₁ hδ₀ hδ₁ A).trans
        (productInducedCoefficientLeviEquiv D₁ hU₁ (intrinsicInducing χ hχ A) hδ₁).symm :=
  rfl

set_option maxHeartbeats 500000 in
/-- The intrinsic change of presentation commutes with inducing transport
after identifying the two intrinsic inducing objects. -/
theorem fiberEquiv_natural (e : A.representation.Equiv B.representation)
    (a : (intrinsicInducing χ hχ A).representation.Equiv X.representation)
    (b : (intrinsicInducing χ hχ B).representation.Equiv Y.representation)
    (c : X.representation.Equiv Y.representation)
    (hX : X.IsAdmissible) (hi : X.representation.IsIrreducible)
    (v : leviProductInducedCoefficientObject D₀ hU₀ A) :
    ((fiberEquiv r d χ hχ B).trans (productInducedCoefficientTransport D₁ hU₁ b))
        (ActualConjugateLeviTensor.coefficientCongr D₀ hU₀ hδ₀ e v) =
      productInducedCoefficientTransport D₁ hU₁ c
        (((fiberEquiv r d χ hχ A).trans (productInducedCoefficientTransport D₁ hU₁ a)) v) := by
  let P := comparisonParabolic r d χ hχ
  let := ActualCommonLeviTensor.quotientCompact d.compact d.isCompact r.hom P.iwasawa
  let := Induction.compactSpace_leftQuotient_of_compact_representatives
    (parabolic p) d.isCompact (fun x => by
      obtain ⟨q, k, hx⟩ := d.factorization x
      exact ⟨q, q.property, k, k.property, hx⟩)
  have hp (x : Hpts) : x ∈ parabolic p ↔
      (1 : Hpts)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.parabolic r.hom := by
    have hpar : DynamicOppositeStandardIntertwining.parabolic r.hom = parabolic p :=
      congrArg (fun P : SubgroupFunctor G => P.carrier (Over.mk (𝟙 _))) r.parabolic_eq
    simp only [inv_one, one_mul, mul_one, hpar]
  have hu (x : Hpts) : x ∈ radical p ↔
      (1 : Hpts)⁻¹ * x * 1 ∈ DynamicOppositeStandardIntertwining.radical r.hom := by
    have hrad : DynamicOppositeStandardIntertwining.radical r.hom = radical p :=
      congrArg (fun U : SubgroupFunctor G => U.carrier (Over.mk (𝟙 _))) r.radical_eq
    simp only [inv_one, one_mul, mul_one, hrad]
  have h := TranslatedCoefficientValue.normalizedTranslated_natural
    1 (leviMembership χ hχ) D₀ D₁ hp hu hU₀ hU₁ hδ₀ hδ₁ e a b c hX hi v
  have hb := congrArg (fun f => (f.trans (productInducedCoefficientTransport D₁ hU₁ b))
    (ActualConjugateLeviTensor.coefficientCongr D₀ hU₀ hδ₀ e v))
    (fiberEquiv_eq r d χ hχ B hp hu)
  have ha := congrArg (fun f => productInducedCoefficientTransport D₁ hU₁ c
    ((f.trans (productInducedCoefficientTransport D₁ hU₁ a)) v))
    (fiberEquiv_eq r d χ hχ A hp hu)
  with_reducible_and_instances exact hb.trans (h.trans ha.symm)

end CoefficientFiber

namespace WeylSections

variable (m : LeviModel p) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))

set_option hygiene false in
local notation "Ω" => UnitaryOrbitRepresentative m.normCharacters π
set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (nK : Hpts)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "hc" => conjugateAnchor_eq hP K n χ r.levi_eq
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ g
set_option hygiene false in
local notation "Dyn" A:max => dynamicInducing r (A).val.obj
set_option hygiene false in
local notation "DynG" A:max => conjugateRepresentation χ g (Dyn A)
set_option hygiene false in
local notation "Tw" A:max z:max => twistObject χ (unitaryParameter χ z) (Dyn A)
set_option hygiene false in
local notation "TwG" A:max z:max => twistObject χg (unitaryParameter χg z) (DynG A)

variable {A B : Ω}
  (e : A.val.obj.representation.Equiv B.val.obj.representation)

private theorem sourceFiberEquiv_presentation (A : Ω) :
    ∃ a : (CoefficientFiber.intrinsicInducing χ r.levi_eq (Tw A 1)).representation.Equiv
        A.val.obj.representation,
      sourceFiberEquiv r d A.val.obj =
        (CoefficientFiber.fiberEquiv r d χ r.levi_eq (Tw A 1)).trans
          (productInducedCoefficientTransport (decomposition p) (isClosed_radical p) a) := by
  unfold sourceFiberEquiv
  dsimp only
  exact ⟨_, rfl⟩

private theorem sourceFiberEquiv_transport
    (E : (Tw A 1).representation.Equiv (Tw B 1).representation)
    (v : fiber χ (Dyn A) K P₀ 1) :
    sourceFiberEquiv r d B.val.obj (representativeTransport χ hG K P₀ 1 1 E v) =
      productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e
        (sourceFiberEquiv r d A.val.obj v) := by
  have hA : A.val.obj.IsIrreducible ∧ A.val.obj.IsAdmissible := A.val.property
  obtain ⟨a, ha⟩ := sourceFiberEquiv_presentation (m := m) (π := π) d r A
  obtain ⟨b, hb⟩ := sourceFiberEquiv_presentation (m := m) (π := π) d r B
  let hv : leviProductInducedCoefficientObject (commonDecomposition χ χ
      (r.levi_eq.trans r.levi_eq.symm))
      (DynamicOppositeStandardIntertwining.radical_isClosed χ) (Tw A 1) := v
  have h := CoefficientFiber.fiberEquiv_natural r d χ r.levi_eq E a b e hA.2 hA.1 hv
  have hTr : representativeTransport χ hG K P₀ 1 1 E v =
      ActualConjugateLeviTensor.coefficientCongr
        (commonDecomposition χ χ (r.levi_eq.trans r.levi_eq.symm))
        (DynamicOppositeStandardIntertwining.radical_isClosed χ)
        (DynamicOppositeCanonicalScalar.radical_unimodular χ hG) E hv := rfl
  have hB := congrArg₂ (fun f x => f x) hb hTr
  have hA := congrArg (fun f =>
    productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e (f v)) ha
  with_reducible_and_instances exact hB.trans (h.trans hA.symm)

set_option hygiene false in
local notation "Conj" A:max =>
  (conjugationFunctor g (WeylOrbits.conjugationMembership hP K n)).obj (A).val.obj

private theorem targetFiberEquiv_presentation (A : Ω) :
    ∃ a : (CoefficientFiber.intrinsicInducing χg hc (TwG A (zg 1))).representation.Equiv
        (Conj A).representation,
      targetFiberEquiv r r' d d' hP n A.val.obj =
        (CoefficientFiber.fiberEquiv r' d' χg hc (TwG A (zg 1))).trans
          (productInducedCoefficientTransport (decomposition q) (isClosed_radical q) a) := by
  unfold targetFiberEquiv
  dsimp only
  exact ⟨_, rfl⟩

private theorem targetFiberEquiv_transport
    (c : (Conj A).representation.Equiv
      (Conj B).representation)
    (E : (TwG A (zg 1)).representation.Equiv (TwG B (zg 1)).representation)
    (v : fiber χg (DynG A) K P₁ (zg 1)) :
    targetFiberEquiv r r' d d' hP n B.val.obj
        (representativeTransport χg hG K P₁ (zg 1) (zg 1) E v) =
      productInducedCoefficientTransport (decomposition q) (isClosed_radical q) c
        (targetFiberEquiv r r' d d' hP n A.val.obj v) := by
  have hA : (Conj A).IsIrreducible ∧ (Conj A).IsAdmissible := (conjugateBase hP K n A.val).property
  have ha := targetFiberEquiv_presentation (m := m) (π := π) d d' hP n r r' A
  have hb := targetFiberEquiv_presentation (m := m) (π := π) d d' hP n r r' B
  let hc' : Dynamic.centralizer χg = q.levi := hc
  let hv : leviProductInducedCoefficientObject (commonDecomposition χg r'.hom
      (r'.levi_eq.trans hc'.symm))
      (DynamicOppositeStandardIntertwining.radical_isClosed r'.hom) (TwG A (zg 1)) := v
  have h := CoefficientFiber.fiberEquiv_natural r' d' χg hc' E ha.choose hb.choose c hA.2 hA.1 hv
  have hTr : representativeTransport χg hG K P₁ (zg 1) (zg 1) E v =
      ActualConjugateLeviTensor.coefficientCongr
        (commonDecomposition χg r'.hom (r'.levi_eq.trans hc'.symm))
        (DynamicOppositeStandardIntertwining.radical_isClosed r'.hom)
        (DynamicOppositeCanonicalScalar.radical_unimodular r'.hom hG) E hv := rfl
  have hB := congrArg₂ (fun f x => f x) hb.choose_spec hTr
  have hA := congrArg (fun f =>
    productInducedCoefficientTransport (decomposition q) (isClosed_radical q) c (f v)) ha.choose_spec
  with_reducible_and_instances exact hB.trans (h.trans hA.symm)

set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χ)
set_option hygiene false in
local notation "Db" A:max => representativeNormalization m r π D A
set_option hygiene false in
local notation "Sf" A:max => sourceFiberEquiv r d (A).val.obj
set_option hygiene false in
local notation "Tf" A:max => targetFiberEquiv r r' d d' hP n (A).val.obj
set_option hygiene false in
local notation "Family" A:max =>
  CertifiedRepresentativeComparison m d d' hP n π r r' hK D A
set_option hygiene false in
local notation "F₁" A:max U:max =>
  certifiedUnitaryFamily m d d' hP n π r r' hK D A U
set_option hygiene false in
local notation "AtOne" A:max U:max =>
  comparisonAtOne r r' d d' hP n hK (A).val.obj (F₁ A U)

private def inducingTransport :
    (Dyn A).representation.Equiv (Dyn B).representation :=
  SmoothRep.equivOfIso ((conjugationFunctor 1 (reverseLeviMembership r)).mapIso (SmoothRep.mkIso e))

private def conjugateTransport
    (E : (Dyn A).representation.Equiv (Dyn B).representation) :
    (DynG B).representation.Equiv (DynG A).representation :=
  SmoothRep.equivOfIso ((SmoothRep.pullbackFunctor (leviConjugation χ g).symm).mapIso
    (SmoothRep.mkIso E.symm))

set_option hygiene false in
local notation "Gpts" => RationalPoint F G.X
set_option hygiene false in
local notation "gD" => (@Subtype.val Gpts
  (fun x => @Membership.mem Gpts
    (@OpenSubgroup Gpts _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace)
    (@SetLike.instMembership _ _ (@OpenSubgroup.instSetLike _ _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace))
    K x) nK)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χgD" => (χ ≫ (G.innerIso gD).hom)
set_option hygiene false in
local notation "zgD" => ActualConjugateLeviV3.unitaryConjugateParameter χ gD
set_option hygiene false in
local notation "DynGD" A:max => conjugateRepresentation χ gD (Dyn A)

private def dynamicFamily (A : Ω) (U : Family A) :
    ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ gD (Dyn A) K K P₀ P₁ := by
  with_reducible_and_instances exact U.val

set_option hygiene false in
local notation "FD" A:max U:max => dynamicFamily m d d' hP n π r r' hK D A U

private theorem certifiedUnitaryFamily_apply_eq_dynamic (A : Ω) (U : Family A)
    (z : Xu) (v : fiber χ (Dyn A) K P₀ z) :
    @Eq _ ((F₁ A U) z v) (by with_reducible_and_instances exact (FD A U) z v) :=
  rfl

set_option maxHeartbeats 1400000 in
private theorem certified_transport_dynamic (UA : Family A) (UB : Family B)
    (E : (Dyn A).representation.Equiv (Dyn B).representation)
    (EG : (DynGD B).representation.Equiv (DynGD A).representation)
    (z : Xu) (w : fiber χ (Dyn A) K P₀ z) :
    representativeTransport χgD hG K P₁ (A := DynGD B) (B := DynGD A)
        (zgD z) (zgD z) (twistInducingTransport χgD EG (zgD z))
        ((FD B UB) z
          (representativeTransport χ hG K P₀ (A := Dyn A) (B := Dyn B) z z
            (twistInducingTransport χ E z) w)) =
      (FD A UA) z w := by
  unfold dynamicFamily
  have h := actualComparison_inducing_transport χ hG K d.isCompact P₀
    nK (Dyn B) (Dyn A) P₁ E EG (Db B) (conjugateNormalization (Db B) gD)
    (Db A) (conjugateNormalization (Db A) gD)
    (by with_reducible_and_instances exact UB) (by with_reducible_and_instances exact UA) z w
  exact h

set_option maxHeartbeats 1200000 in
private theorem certified_transport (UA : Family A) (UB : Family B)
    (E : (Dyn A).representation.Equiv (Dyn B).representation)
    (EG : (DynG B).representation.Equiv (DynG A).representation)
    (w : fiber χ (Dyn A) K P₀ 1) :
    representativeTransport χg hG K P₁ (zg 1) (zg 1) (twistInducingTransport χg EG (zg 1))
        ((F₁ B UB) 1 (representativeTransport χ hG K P₀ 1 1 (twistInducingTransport χ E 1) w)) =
      (F₁ A UA) 1 w := by
  let s := representativeTransport χ hG K P₀ 1 1 (twistInducingTransport χ E 1)
  let t := representativeTransport χg hG K P₁ (zg 1) (zg 1) (twistInducingTransport χg EG (zg 1))
  have hb := certifiedUnitaryFamily_apply_eq_dynamic m d d' hP n π r r' hK D B UB 1 (s w)
  have ha := certifiedUnitaryFamily_apply_eq_dynamic m d d' hP n π r r' hK D A UA 1 w
  have h := certified_transport_dynamic m d d' hP n π r r' hK D UA UB E
    (by with_reducible_and_instances exact EG) 1 w
  with_reducible_and_instances exact (congrArg t hb).trans (h.trans ha.symm)

private theorem targetTransport_inverse
    (c : (Conj A).representation.Equiv (Conj B).representation)
    (x : orbitFiber (conjugateBase hP K n B.val)) :
    productInducedCoefficientTransport (decomposition q) (isClosed_radical q) c
      (productInducedCoefficientTransport (decomposition q) (isClosed_radical q) c.symm x) = x := by
  rw [← productInducedCoefficientTransport_trans, Representation.Equiv.symm_trans,
    productInducedCoefficientTransport_refl]

set_option maxHeartbeats 1200000 in
private theorem atOne_natural (UA : Family A) (UB : Family B)
    (v : orbitFiber A.val) :
    (AtOne B UB) (productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e v) =
      productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
        (conjugateInducingEquiv m d hP n π e) ((AtOne A UA) v) := by
  let E := inducingTransport m π r e
  let EG := conjugateTransport m d hP n π r E
  let s := twistInducingTransport χ E 1
  let t := twistInducingTransport χg EG (zg 1)
  let w := (Sf A).symm v
  let wB := representativeTransport χ hG K P₀ 1 1 s w
  let c : (Conj A).representation.Equiv (Conj B).representation :=
    conjugateInducingEquiv m d hP n π e
  let C := productInducedCoefficientTransport (decomposition q) (isClosed_radical q) c
  let C' := productInducedCoefficientTransport (decomposition q) (isClosed_radical q) c.symm
  have hv : (Sf A) w = v := (Sf A).apply_symm_apply v
  have hs := sourceFiberEquiv_transport (m := m) (π := π) d r e s w
  have hs' : (Sf B) wB =
      productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e v :=
    hs.trans (congrArg (productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e) hv)
  have hsrc : (Sf B).symm
      (productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e v) = wB :=
    (congrArg (Sf B).symm hs'.symm).trans ((Sf B).symm_apply_apply wB)
  have hcmp := certified_transport m d d' hP n π r r' hK D UA UB E EG w
  have ht := targetFiberEquiv_transport (m := m) (π := π) d d' hP n r r' hK
    c.symm t ((F₁ B UB) 1 wB)
  have ht' : C' ((Tf B) ((F₁ B UB) 1 wB)) = (Tf A) ((F₁ A UA) 1 w) :=
    ht.symm.trans (congrArg (Tf A) hcmp)
  have hfin := (targetTransport_inverse m d hP n π c ((Tf B) ((F₁ B UB) 1 wB))).symm.trans
    (congrArg C ht')
  change (Tf B) ((F₁ B UB) 1 ((Sf B).symm
      (productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e v))) =
    C ((Tf A) ((F₁ A UA) 1 w))
  exact (congrArg (fun x => (Tf B) ((F₁ B UB) 1 x)) hsrc).trans hfin

/-- The actual normalized comparison commutes with every isomorphism of the
inducing representatives. -/
theorem actualFamily_natural (T : ComparisonFamily m d hP n π)
    (hT : IsActualFamily m d d' hP n π r r' hK D T) :
    InducingNaturality m d hP n π T := by
  intro A B e v
  have hA := actualFamily_certified m d d' hP n π r r' hK D A T hT
  have hB := actualFamily_certified m d d' hP n π r r' hK D B T hT
  let sv := productInducedCoefficientTransport (decomposition p) (isClosed_radical p) e v
  let C := productInducedCoefficientTransport (decomposition q) (isClosed_radical q)
    (conjugateInducingEquiv m d hP n π e)
  have h₀ := congrArg (fun f : (orbitFiber B.val).representation.IntertwiningMap
      (orbitFiber (conjugateBase hP K n B.val)).representation => f sv) (eq_of_heq hB.choose_spec)
  have h₁ := congrArg (fun f : (orbitFiber A.val).representation.IntertwiningMap
      (orbitFiber (conjugateBase hP K n A.val)).representation => C (f v)) (eq_of_heq hA.choose_spec)
  exact h₀.trans ((atOne_natural m d d' hP n π r r' hK D e hA.choose hB.choose v).trans h₁.symm)

end WeylSections

end Langlands.HarishChandraSchwartz.RationalSemistandard
