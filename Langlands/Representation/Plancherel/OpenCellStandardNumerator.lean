import Langlands.Representation.Plancherel.CompactIntertwiningUniformNumerator
import Langlands.Representation.Plancherel.ContinuedIntertwiningCompactTest
import Langlands.Representation.Plancherel.UniversalCompactJacquetRepresentatives
import Langlands.Representation.Plancherel.JacquetSupportPolynomial
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.JacquetHalfModulusAndDualPullback

/-!
# Standard compact numerators from open-cell support
-/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false

open MeasureTheory MeasureTheory.Measure
open scoped NNReal

namespace Langlands.Plancherel

open Aubert.General Induction StandardIntertwining UnramifiedOperatorFamily

universe uG uI uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G]
  {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (hδ : IsUnimodularModulus U hU)
  (K : OpenSubgroup G) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hPK : ∀ g : G, ∃ p : P, ∃ k : K, g = (p : G) * (k : G))
  {I : Type uI} (ν : I → (M →* ℝ≥0ˣ)) (hν : ∀ i, Continuous (ν i))
  (hr : Continuous h.projection) (A : SmoothRep.{0, uG, uV} ℂ M)
  {P' U' : Subgroup G}
  (h' : IsSemidirectDecomposition P' M U') (hU' : IsClosed (U' : Set G))
  (hδ' : IsUnimodularModulus U' hU') (hP' : IsClosed (P' : Set G))
  (hP'K : ∀ g : G, ∃ p : P', ∃ k : K, g = (p : G) * (k : G))
  (hr' : Continuous h'.projection)
  [MeasurableSpace U'] [BorelSpace U']
  [MeasurableSpace (U.subgroupOf U')] [BorelSpace (U.subgroupOf U')]
  [MeasurableSpace (QuotientSpace (U := U) U')] [BorelSpace (QuotientSpace (U := U) U')]
  (qν : Measure (QuotientSpace (U := U) U'))
  (μU' : Measure U') (μI : Measure (U.subgroupOf U'))
  [IsHaarMeasure μU'] [μU'.Regular] [IsMulRightInvariant μU']
  [IsHaarMeasure μI] [μI.Regular] [IsMulRightInvariant μI]
  (hqν : QuotientIntegration.IsCompatible (U.subgroupOf U') μU' μI qν)
  (hM : IsClosed (M : Set G)) (hsq : SquaredModulusCompatibility h hU h' hU')
  (Ω : Set (unramifiedCharacters ν))
  (hfull : ∀ χ : Ω, domain h hU U'
    (A.twist χ.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ.val)) qν = ⊤)
  (b : unramifiedRegularFunctions ν)

local notation "Aop" => fun χ : Ω =>
  standardCompactOperator h hU hδ K hP hK hPK ν hν hr h' hU' hδ' hP' hP'K hr'
    qν μU' μI hqν hM hsq χ.val A (hfull χ)
local notation "Iop" => fun χ : Ω =>
  compactIdentityValue h hU hδ K hP hK hPK ν hν hr A U' qν hM χ.val (hfull χ)

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Polynomial identity values on all fixed inputs give a polynomial
operator on the full compact picture, with the same clearing scalar. -/
theorem isPolynomialOperatorOn_standardCompactOperator_of_identity
    (hb : ∀ v, IsPolynomialOn Ω (fun χ => b.val χ.val • (Iop) χ v)) :
    IsPolynomialOperatorOn Ω (fun χ => b.val χ.val • (Aop) χ) := by
  intro v
  obtain ⟨H, hH⟩ := v.property
  let L : OpenSubgroup G :=
    ⟨H.toSubgroup.map K.toSubgroup.subtype,
      K.isOpen.isOpenMap_subtype_val _ H.isOpen⟩
  have hl (x : K) (hx : (x : G) ∈ L) : x ∈ H := by
    obtain ⟨y, hy, he⟩ := hx
    have hxy : y = x := Subtype.ext he
    exact hxy ▸ hy
  let F (χ : Ω) : CompactInductionPicture h' K A := b.val χ.val • (Aop) χ v
  have hf (χ : Ω) : F χ ∈ CompactFixedVectors h' K A L := by
    intro x
    change compactPictureAction h' K A x.val (F χ) = F χ
    simp only [F, map_smul]
    congr 1
    have hc := standardCompactOperator_compactTranslate h hU hδ K hP hK hPK ν hν hr A
      h' hU' hδ' hP' hP'K hr' qν μU' μI hqν hM hsq χ.val (hfull χ) x.val.val v
    rw [compactTranslate_of_mem, compactTranslate_of_mem] at hc
    rw [← hc]
    congr 1
    exact Subtype.ext (hH ⟨x.val, hl x.val x.property⟩)
  let w (χ : Ω) : CompactFixedVectors h' K A L := ⟨F χ, hf χ⟩
  have hw : IsPolynomialOn Ω w := by
    apply isPolynomialOn_compactFixed_of_eval h' K hK ν A L w
    intro k
    have he (χ : Ω) : eval _ _ (w χ).val k =
        b.val χ.val • (Iop) χ (compactPictureAction h K A k v) := by
      change eval _ _ (b.val χ.val • (Aop) χ v) k = _
      rw [eval_compactPicture_smul, eval_standardCompactOperator_eq]
    simp only [he]
    exact hb _
  exact hw.linearMap (Submodule.subtype _)

section OpenCell

open UnramifiedNormalized
open scoped TensorProduct

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false

local notation "R" => unramifiedRegularFunctions ν
local notation "Iu" => UniversalInduced ν h hU A.representation
local notation "ρu" => universalInducedRepresentation ν h hU A.representation
local notation "evu" => Induction.eval P (universalInducingRepresentation ν h hU A.representation)
local notation "Q" => QuotientSpace (U := U) U'
local notation "Aχ" => fun χ : Ω =>
  A.twist χ.val.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ.val)
local notation "Jχ" => fun χ : Ω =>
  fullSourceIntertwiner h hU h' hU' ((Aχ) χ) qν μU' μI hqν hM hsq (hfull χ)

local instance openCellTensorAddCommGroup : AddCommGroup (R ⊗[ℂ] A) :=
  TensorProduct.addCommGroup

private def specializedLeviSection (χ : unramifiedCharacters ν) :
    Iu →ₛₗ[evaluation ν χ] UnramifiedLeviInduction h hU ν χ A :=
  (normalizedInductionLeviEquiv h hU hδ
    (A.twist χ.val.toMonoidHom (unramifiedCharacter_isOpen_ker ν χ))).toLinearEquiv.toLinearMap.comp
    (inducedEvaluation ν h hU A.representation χ)

omit [T2Space G] in
private theorem specializedLeviSection_eval (χ : Ω) (f : Iu) (x : G) :
    Induction.eval P (leviInflatedInducingRepresentation h hU ((Aχ) χ))
        (specializedLeviSection h hU hδ ν A χ.val f) x =
      unramifiedTensorEvaluation ν A (evu f x) χ.val := rfl

omit [T2Space G] in
private theorem specializedLeviSection_action (χ : Ω) (g : G) (f : Iu) :
    specializedLeviSection h hU hδ ν A χ.val (ρu g f) =
      (UnramifiedLeviInduction h hU ν χ.val A).representation g
        (specializedLeviSection h hU hδ ν A χ.val f) := by
  change normalizedInductionLeviEquiv h hU hδ ((Aχ) χ)
      (inducedEvaluation ν h hU A.representation χ.val (ρu g f)) = _
  rw [inducedEvaluation_action]
  exact (normalizedInductionLeviEquiv h hU hδ ((Aχ) χ)).toIntertwiningMap.isIntertwining
    _ _ g _

/-- At a parameter of full convergence, apply the standard integral to the
specialization of a universal section and evaluate at the identity. -/
private def universalIdentityValue (χ : Ω) : Iu →ₛₗ[evaluation ν χ.val] A :=
  ((LinearMap.proj (1 : G)).comp
    ((operator h hU U' ((Aχ) χ) qν hM).comp
      (sourceToDomain h hU ((Aχ) χ) qν (hfull χ)).toLinearMap)).comp
    (specializedLeviSection h hU hδ ν A χ.val)

private theorem universalIdentityValue_eval (χ : Ω) (f : Iu) :
    universalIdentityValue h hU hδ ν A qν hM Ω hfull χ f =
      Induction.eval P' (leviInflatedInducingRepresentation h' hU' ((Aχ) χ))
        ((Jχ) χ (specializedLeviSection h hU hδ ν A χ.val f)) 1 := rfl

private theorem universalIdentityValue_translate (χ : Ω) (g : G) (f : Iu) :
    universalIdentityValue h hU hδ ν A qν hM Ω hfull χ (ρu g f) =
      Induction.eval P' (leviInflatedInducingRepresentation h' hU' ((Aχ) χ))
        ((Jχ) χ (specializedLeviSection h hU hδ ν A χ.val f)) g := by
  rw [universalIdentityValue_eval h hU hδ ν A h' hU' qν μU' μI hqν hM hsq,
    specializedLeviSection_action, ((Jχ) χ).isIntertwining]
  exact (leviInflatedInduction_right_translation h' hU' ((Aχ) χ) g
    ((Jχ) χ (specializedLeviSection h hU hδ ν A χ.val f)) 1).trans
      (congrArg _ (one_mul g))

omit [T2Space G] [MeasurableSpace U'] [BorelSpace U']
  [MeasurableSpace (U.subgroupOf U')] [BorelSpace (U.subgroupOf U')]
  [BorelSpace Q] in
private theorem universalIdentityValue_compact (χ : Ω) (f : Iu) :
    universalIdentityValue h hU hδ ν A qν hM Ω hfull χ f =
      (Iop) χ (compactSpecialization h hU ν A K hP hK hPK hν hr f χ.val) := by
  let e := unramifiedLeviInductionCompactEquiv h hU hδ K hP hK hPK ν hν hr χ.val A
  have he : e (specializedLeviSection h hU hδ ν A χ.val f) =
      compactSpecialization h hU ν A K hP hK hPK hν hr f χ.val := by
    apply Subtype.ext
    apply Subtype.ext
    funext k
    rfl
  rw [← he]
  change operator h hU U' ((Aχ) χ) qν hM
      (sourceToDomain h hU ((Aχ) χ) qν (hfull χ)
        (specializedLeviSection h hU hδ ν A χ.val f)) 1 =
    operator h hU U' ((Aχ) χ) qν hM
      (sourceToDomain h hU ((Aχ) χ) qν (hfull χ)
        (e.symm (e (specializedLeviSection h hU hδ ν A χ.val f)))) 1
  rw [e.symm_apply_apply]

section CompactIntegral

variable [IsFiniteMeasureOnCompacts qν] [CompactSpace (LeftQuotient P)]

omit [T2Space G] [MeasurableSpace U'] [BorelSpace U']
  [MeasurableSpace (U.subgroupOf U')] [BorelSpace (U.subgroupOf U')] in
/-- Sections with universal support inside the open-cell chart have
polynomial identity values on the full-convergence region. -/
private theorem isPolynomialOn_universalIdentityValue_of_support [T2Space (QuotientSpace (U := U) U')]
    (j : Q → U') (hj : ∀ y, quotientMap (U.subgroupOf U') (j y) = y)
    {O : Set (LeftQuotient P)} (e : Q ≃ₜ O)
    (he : ∀ y, (e y).val = quotientMap P (j y : G))
    (f : Iu) (hf : quotientSupport P (evu f) ⊆ O) :
    IsPolynomialOn Ω (fun χ => universalIdentityValue h hU hδ ν A qν hM Ω hfull χ f) := by
  let F : Q → Ω → A := fun y χ =>
    integrand h hU U' ((Aχ) χ) 1 (specializedLeviSection h hU hδ ν A χ.val f) y
  have hmk (u : U') (χ : Ω) :
      F (quotientMap (U.subgroupOf U') u) χ =
        unramifiedTensorEvaluation ν A (evu f (u : G)) χ.val := by
    change Induction.eval P (leviInflatedInducingRepresentation h hU ((Aχ) χ))
        (specializedLeviSection h hU hδ ν A χ.val f) ((u : G) * 1) = _
    rw [mul_one, specializedLeviSection_eval]
  have hF (y : Q) (χ : Ω) :
      F y χ = unramifiedTensorEvaluation ν A (evu f (j y : G)) χ.val :=
    (congrArg (fun q => F q χ) (hj y)).symm.trans (hmk (j y) χ)
  have hloc : IsLocallyConstant F := by
    intro v
    apply (isQuotientMap_quotient_mk' (s := QuotientGroup.rightRel
      (U.subgroupOf U'))).isCoinducing.isOpen_preimage.mp
    have hloc' := ((eval_isLocallyConstant P _ f).comp_continuous
      (continuous_subtype_val : Continuous ((↑) : U' → G))).comp
      (fun t (χ : Ω) => unramifiedTensorEvaluation ν A t χ.val)
    have heq : F ∘ quotientMap (U.subgroupOf U') =
        fun (u : U') (χ : Ω) => unramifiedTensorEvaluation ν A (evu f (u : G)) χ.val :=
      funext fun u => funext (hmk u)
    change IsOpen ((F ∘ quotientMap (U.subgroupOf U')) ⁻¹' v)
    rw [heq]
    exact hloc' v
  have hcompact : HasCompactSupport F := by
    have hc := hasCompactSupport_universalChart h hU ν A (fun y => (j y : G)) e he f hf
    have hc' := hc.comp_left (g := fun v (χ : Ω) => v χ.val) rfl
    exact (show F = _ from funext fun y => funext (hF y)) ▸ hc'
  have hpoly := isPolynomialOn_compactParametricIntegral qν F hloc hcompact (fun y => by
    rw [funext (hF y)]
    exact unramifiedTensorEvaluation_isPolynomialOn ν A Ω (evu f (j y : G)))
  have hvalue (χ : Ω) :
      universalIdentityValue h hU hδ ν A qν hM Ω hfull χ f =
        compactParametricIntegral qν F hloc hcompact χ := by
    have hoperator := operator_spec h hU U' ((Aχ) χ) qν hM
      (sourceToDomain h hU ((Aχ) χ) qν (hfull χ)
        (specializedLeviSection h hU hδ ν A χ.val f)) 1
    apply hoperator.unique (compactCofinal hM) ((Aχ) χ).isSmooth
    intro ℓ
    have hh := compactParametricIntegral_spec qν F hloc hcompact χ ℓ.val
    exact ⟨hh.1, hh.2.symm⟩
  simpa only [hvalue] using hpoly

end CompactIntegral

open Polynomial

local notation "qu" => Langlands.Jacquet.Localization.mk ρu U' 1
local notation "Ju" => jacquetRepresentation ν ρu U' M hU' h'.levi_le_normalizer
local notation "Eχ" => universalIdentityValue h hU hδ ν A qν hM Ω hfull
local notation "Tu" => fun z : M =>
  ((jacquetCharacter ν U' M hU' h'.levi_le_normalizer).toMonoidHom z : R) • ρu (z : G)

include hqν hsq in
private theorem universalIdentityValue_eq_of_jacquet_eq (χ : Ω) (f g : Iu)
    (hfg : qu f = qu g) : Eχ χ f = Eχ χ g := by
  have hker : Langlands.Jacquet.Localization.relations ρu U' 1 ≤ LinearMap.ker (Eχ χ) := by
    apply Submodule.span_le.2
    rintro _ ⟨⟨u, v⟩, rfl⟩
    change Eχ χ (ρu (u : G) v - (1 : R) • v) = 0
    let w := (Jχ) χ (specializedLeviSection h hU hδ ν A χ.val v)
    let ev := Induction.eval P' (leviInflatedInducingRepresentation h' hU' ((Aχ) χ)) w
    have hu : Eχ χ (ρu (u : G) v) = Eχ χ v := calc
      _ = ev (u : G) :=
        universalIdentityValue_translate h hU hδ ν A h' hU' qν μU' μI hqν hM hsq
          Ω hfull χ (u : G) v
      _ = ev 1 := by
        simpa only [mul_one] using source_unipotent_invariant h' hU' ((Aχ) χ) w u 1
      _ = _ := (universalIdentityValue_eval h hU hδ ν A h' hU' qν μU' μI hqν hM hsq
        Ω hfull χ v).symm
    exact (congrArg (fun x : Iu => Eχ χ (ρu (u : G) v - x)) (one_smul R v)).trans
      ((map_sub (Eχ χ) (ρu (u : G) v) v).trans (sub_eq_zero.mpr hu))
  have hz := hker ((Langlands.Jacquet.Localization.mk_eq_iff ρu U' 1 f g).mp hfg)
  change Eχ χ (f - g) = 0 at hz
  exact sub_eq_zero.mp ((map_sub (Eχ χ) f g).symm.trans hz)

include hqν hsq in
private theorem universalIdentityValue_normalized_action (χ : Ω) (z : M) (f : Iu) :
    Eχ χ ((Tu) z f) = ((Aχ) χ).representation z (Eχ χ f) := by
  let g := (Jχ) χ (specializedLeviSection h hU hδ ν A χ.val f)
  let E := Induction.eval P' (leviInflatedInducingRepresentation h' hU' ((Aχ) χ)) g
  have hcov := (leviInflated_covariant_iff h' hU' ((Aχ) χ) E).mp g.1.2 z 1 1
  have hz : E z =
      (HaarModulus.closedHalfCharacter U' hU' M h'.levi_le_normalizer z : ℂ) •
        ((Aχ) χ).representation z (E 1) := by
    simpa only [Subgroup.coe_one, mul_one] using hcov
  have htrans : Eχ χ (ρu (z : G) f) = E z :=
    universalIdentityValue_translate h hU hδ ν A h' hU' qν μU' μI hqν hM hsq
      Ω hfull χ (z : G) f
  change Eχ χ
      (((jacquetCharacter ν U' M hU' h'.levi_le_normalizer).toMonoidHom z : R) •
        ρu (z : G) f) = _
  rw [(Eχ χ).map_smulₛₗ, htrans]
  change
    (HaarModulus.closedInverseHalfCharacter U' hU' M h'.levi_le_normalizer z : ℂ) • E z =
      ((Aχ) χ).representation z (E 1)
  rw [hz, smul_smul, mul_comm, closedHalfCharacter_mul_closedInverseHalfCharacter, one_smul]

/-- A polynomial that sends the normalized universal Jacquet module into
open-cell support gives a numerator for the standard compact operator.
Its clearing scalar is the evaluation of that polynomial at the target
inducing action of the same Levi element. -/
def OpenCellStandardNumeratorStatement (j : Q → U') {O : Set (LeftQuotient P)}
    (z : M) (p : R[X]) (a₀ : R) : Prop :=
  T2Space Q → IsFiniteMeasureOnCompacts qν → CompactSpace (LeftQuotient P) →
  (∀ y, quotientMap (U.subgroupOf U') (j y) = y) →
  (∃ e : Q ≃ₜ O, ∀ y, (e y).val = quotientMap P (j y : G)) →
  (∀ (χ : Ω) (a : A), ((Aχ) χ).representation z a = a₀.val χ.val • a) →
  (∀ f : Iu, ∃ f' : Iu, quotientSupport P (evu f') ⊆ O ∧
    qu f' = aeval (Ju z) p (qu f)) →
  IsPolynomialOperatorOn Ω (fun χ => (p.eval a₀).val χ.val • (Aop) χ)

theorem openCellStandardNumerator (j : Q → U') {O : Set (LeftQuotient P)}
    (z : M) (p : R[X]) (a₀ : R) :
    OpenCellStandardNumeratorStatement h hU hδ K hP hK hPK ν hν hr A
      h' hU' hδ' hP' hP'K hr' qν μU' μI hqν hM hsq Ω hfull j (O := O) z p a₀ := by
  intro hHaus hfinite hcompact hj he htarget hsupport
  let _ : T2Space Q := hHaus
  let _ : IsFiniteMeasureOnCompacts qν := hfinite
  let _ : CompactSpace (LeftQuotient P) := hcompact
  obtain ⟨e, he⟩ := he
  apply isPolynomialOperatorOn_standardCompactOperator_of_identity h hU hδ K hP hK hPK
    ν hν hr A h' hU' hδ' hP' hP'K hr' qν μU' μI hqν hM hsq Ω hfull (p.eval a₀)
  intro v
  let f := liftCompactSection h hU ν A K hP hK hPK hν hr v
  obtain ⟨f', hs, hq⟩ := hsupport f
  have hcomm (x : Iu) : qu ((Tu) z x) = Ju z (qu x) := by
    let c : R := (jacquetCharacter ν U' M hU' h'.levi_le_normalizer).toMonoidHom z
    change qu (c • ρu (z : G) x) = c • qu (ρu (z : G) x)
    exact map_smul qu c _
  have hclass : qu f' = qu (aeval ((Tu) z) p f) := by
    have h := aeval_semilinear_apply (σ := RingHom.id R) qu ((Tu) z) (Ju z) hcomm p f
    have hp : p.map (RingHom.id R) = p := Polynomial.map_id (p := p)
    exact hq.trans ((congrArg (fun q : R[X] => aeval (Ju z) q (qu f)) hp).symm.trans h.symm)
  have hvalue (χ : Ω) : Eχ χ f' = (p.eval a₀).val χ.val • (Iop) χ v := by
    have h₁ := universalIdentityValue_eq_of_jacquet_eq h hU hδ ν A h' hU' qν μU' μI
      hqν hM hsq Ω hfull χ f' (aeval ((Tu) z) p f) hclass
    have h₂ := aeval_semilinear_apply (Eχ χ) ((Tu) z) (((Aχ) χ).representation z)
      (universalIdentityValue_normalized_action h hU hδ ν A h' hU' qν μU' μI
        hqν hM hsq Ω hfull χ z) p f
    let φ := evaluation ν χ.val
    let q := p.map φ
    let x := φ a₀
    have hscalar : ((Aχ) χ).representation z =
        algebraMap ℂ (Module.End ℂ A) x :=
      LinearMap.ext (htarget χ)
    have hmap : q.eval x = (p.eval a₀).val χ.val := Polynomial.eval_map_apply (p := p) φ a₀
    have h₃ : aeval (((Aχ) χ).representation z) q (Eχ χ f) = q.eval x • Eχ χ f :=
      (congrArg (fun T : Module.End ℂ A => aeval T q (Eχ χ f)) hscalar).trans
        (congrArg (fun T : Module.End ℂ A => T (Eχ χ f))
          (aeval_algebraMap_apply_eq_algebraMap_eval x q))
    have h₄ : Eχ χ f = (Iop) χ v :=
      (universalIdentityValue_compact h hU hδ K hP hK hPK ν hν hr A qν hM Ω hfull χ f).trans
        (congrArg ((Iop) χ)
          (compactSpecialization_liftCompactSection h hU ν A K hP hK hPK hν hr v χ.val))
    exact h₁.trans (h₂.trans (h₃.trans (congrArg₂ (fun (c : ℂ) (a : A) => c • a) hmap h₄)))
  have hpoly := isPolynomialOn_universalIdentityValue_of_support h hU hδ ν A qν hM Ω hfull
    j hj e he f' hs
  simpa only [hvalue] using hpoly

end OpenCell

end Langlands.Plancherel
