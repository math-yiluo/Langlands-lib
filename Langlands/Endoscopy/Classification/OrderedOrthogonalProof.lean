import Langlands.Endoscopy.Classification.OrderedOrthogonal
import Langlands.Representation.Aubert.Twisted.StableInduction
import Langlands.Representation.Aubert.General.Endpoint
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof

/-! # The full parabolic term and its two component characters -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.Classification
open _root_.CategoryTheory HarmonicAnalysis MeasureTheory SmoothRep Aubert.General
  Aubert.Twisted BaseChange Packet
open scoped Classical CategoryTheory.MonObj NNReal
universe u v w i g r o a

namespace LocalGroup
namespace Orthogonal
open Jacquet.Localization Induction
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} [LocallyCompactSpace K.toSubgroup]
  [NonarchimedeanGroup K.toSubgroup] (D : IndexTwo K.toSubgroup)
  {M : Subgroup G} (R : IndexTwo.Parabolic K M) (A : SmoothRep.{0,g,max g r} ℂ G)

local notation "J" => Functor.obj (jacquetFunctor R.dec R.closed) A
local notation "J₀" => Functor.obj (jacquetFunctor R.dec₀ (R.closed.preimage continuous_subtype_val))
  (restrictSubgroup K.toSubgroup A)
local notation "resJ" => pullback (IndexTwo.leviIntersection K.toSubgroup M)
  (restrictSubgroup (K.toSubgroup.subgroupOf M) J)

/-- The radical has the same coinvariants and normalized Levi action on the intersection. -/
private def restrictJacquet : resJ ≅ J₀ := by
  let e := transportEquiv A.representation (A.representation.comp K.toSubgroup.subtype)
    R.U (R.U.subgroupOf K.toSubgroup) 1 1
    (subgroupOfContinuousEquiv R.inside).symm.toMulEquiv (LinearEquiv.refl ℂ A)
    (fun _ _ => rfl) (fun _ => rfl)
  refine mkIso (Representation.Equiv.mk e ?_)
  intro m
  apply Jacquet.Localization.hom_ext
  ext v
  have hh : HaarModulus.closedInverseHalfCharacter (R.U.subgroupOf K.toSubgroup)
        (R.closed.preimage continuous_subtype_val) _ R.dec₀.levi_le_normalizer m =
      HaarModulus.closedInverseHalfCharacter R.U R.closed _ R.dec.levi_le_normalizer
        (IndexTwo.leviIntersection K.toSubgroup M m).val := by
    unfold HaarModulus.closedInverseHalfCharacter Jacquet.inverseHalfCharacter
      Jacquet.complexCharacter Jacquet.positiveHalfCharacter
    simp only [MonoidHom.comp_apply, MonoidHom.inv_apply]
    have he := closedNormalizerCharacter_subgroupOf (M := K.toSubgroup) K.isClosed R.closed
      R.inside m.val (R.dec.levi_le_normalizer m.property)
    exact congrArg (fun x => ((Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom)
      ((Units.map NNReal.sqrtHom.toMonoidHom) x))⁻¹) he
  change e (((HaarModulus.closedInverseHalfCharacter R.U R.closed _ R.dec.levi_le_normalizer
      (IndexTwo.leviIntersection K.toSubgroup M m).val : ℂˣ) : ℂ) •
      Jacquet.Localization.mk A.representation R.U 1 (A.representation m.val.val v)) =
    ((HaarModulus.closedInverseHalfCharacter (R.U.subgroupOf K.toSubgroup)
      (R.closed.preimage continuous_subtype_val) _ R.dec₀.levi_le_normalizer m : ℂˣ) : ℂ) •
      Jacquet.Localization.mk (A.representation.comp K.toSubgroup.subtype) (R.U.subgroupOf K.toSubgroup) 1
        (A.representation m.val.val v)
  rw [hh, map_smul]
  rfl

omit [LocallyCompactSpace K.toSubgroup] [NonarchimedeanGroup K.toSubgroup] in
private theorem epsilonAction (hε : D.ε ∈ M) (v : A) :
    (J).representation ⟨D.ε,hε⟩ (Jacquet.Localization.mk A.representation R.U 1 v) =
      Jacquet.Localization.mk A.representation R.U 1 (A.representation D.ε v) := by
  let p : M := ⟨D.ε,hε⟩
  have hp : p * p = 1 := Subtype.ext D.mul_self
  have one (χ : M →* ℝ≥0ˣ) : (Jacquet.complexCharacter χ p : ℂ) = 1 := by
    have sq : (χ p : ℝ≥0) * (χ p : ℝ≥0) = 1 := by
      rw [← Units.val_mul, ← map_mul, hp, map_one, Units.val_one]
    have eq : (χ p : ℝ≥0) = 1 := by
      simpa only [NNReal.sqrt_mul_self, NNReal.sqrt_one] using congrArg NNReal.sqrt sq
    rw [Jacquet.complexCharacter_apply, eq, NNReal.coe_one, Complex.ofReal_one]
  have h : (HaarModulus.closedInverseHalfCharacter R.U R.closed _ R.dec.levi_le_normalizer p : ℂ) = 1 := by
    unfold HaarModulus.closedInverseHalfCharacter Jacquet.inverseHalfCharacter
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, one, inv_one]
  change (HaarModulus.closedInverseHalfCharacter R.U R.closed _ R.dec.levi_le_normalizer p : ℂ) •
    Jacquet.Localization.mk A.representation R.U 1 (A.representation D.ε v) = _
  rw [h, one_smul]

local notation "σ" => inducingRepresentation R.dec R.closed J
local notation "fullRep" => SmoothRep.representation (R.ind J)

/-- Restrict one full term to the connected group. The equivalence keeps
vector classes under evaluation and transports the outside action. -/
private theorem termEquiv (hε : D.ε ∈ M) {P₀ M₀ U₀ : Subgroup K.toSubgroup}
    (d : IsSemidirectDecomposition P₀ M₀ U₀) (hc : IsClosed (U₀ : Set K.toSubgroup))
    (hp : R.P.subgroupOf K.toSubgroup = P₀) (hm : M.subgroupOf K.toSubgroup = M₀)
    (hu : R.U.subgroupOf K.toSubgroup = U₀) :
    let τ := inducingRepresentation d hc ((jacquetFunctor d hc).obj (restrictSubgroup K.toSubgroup A))
    ∃ e : Representation.Equiv ((fullRep).comp K.toSubgroup.subtype) (smoothInduced P₀ τ),
      ∀ (f : R.ind J) (k : K.toSubgroup) (v : A),
        Induction.eval R.P σ f (D.conjugation k) = Jacquet.Localization.mk A.representation R.U 1 v →
        Induction.eval P₀ τ (e f) (D.conjugation k) =
          Jacquet.Localization.mk (A.representation.comp K.toSubgroup.subtype) U₀ 1 v ∧
        Induction.eval P₀ τ (e (fullRep D.ε f)) k =
          Jacquet.Localization.mk (A.representation.comp K.toSubgroup.subtype) U₀ 1 (A.representation D.ε v) := by
  subst P₀ M₀ U₀
  let j := R.stableIso D hε J
  let a := (normalizedInductionFunctor R.dec₀ (R.closed.preimage continuous_subtype_val)).mapIso
    (restrictJacquet R A)
  refine ⟨equivOfIso (j ≪≫ a), ?_⟩
  intro f k v hf
  let q := SmoothRep.hom (restrictJacquet R A).hom
  let π := inducingRepresentation R.dec₀ (R.closed.preimage continuous_subtype_val) resJ
  constructor
  · change q (Induction.eval _ π (SmoothRep.hom j.hom f) (D.conjugation k)) = _
    erw [R.stableIso_eval D hε J, hf]
    rfl
  · change q (Induction.eval _ π (SmoothRep.hom j.hom (fullRep D.ε f)) k) = _
    erw [R.stableIso_epsilon D hε J, R.stableIso_eval D hε J, hf, epsilonAction D R A hε]
    rfl

end Orthogonal

namespace Orthogonal
attribute [local instance] identity_locallyCompactSpace identityHaar_isHaarMeasure
variable {L : LocalGroup.{g}} {H : OpenSubgroup L.X}

private def full (hH : ∀ y, y ∈ H) : H.toSubgroup ≃ₜ* L.X where
  toFun := Subtype.val
  invFun := fun y => ⟨y,hH y⟩
  map_mul' := fun _ _ => rfl
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

private theorem fullMeasure (hH : ∀ y, y ∈ H) :
    MeasurePreserving (full hH) (Cut.measure L H) L.haar := by
  have hj : MeasurableEmbedding H.toSubgroup.subtype :=
    H.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hs : Function.Surjective H.toSubgroup.subtype := (full hH).surjective
  refine ⟨hj.measurable,?_⟩
  change (L.haar.comap H.toSubgroup.subtype).map H.toSubgroup.subtype = L.haar
  rw [hj.map_comap,hs.range_eq,Measure.restrict_univ]

private theorem fullTrace [NonarchimedeanGroup L.X]
    (hH : ∀ y, y ∈ H) (C : Cut L H) {M : Subgroup L.X} (R : IndexTwo.Parabolic L.identity M)
    (hP : ∀ y : H.toSubgroup, y ∈ C.P ↔ y.val ∈ R.P)
    (hM : ∀ y : H.toSubgroup, y ∈ C.M ↔ y.val ∈ M)
    (hU : ∀ y : H.toSubgroup, y ∈ C.U ↔ y.val ∈ R.U)
    (π : L.Irr.{g,max g r})
    (ha : IsAdmissible (R.ind ((jacquetFunctor R.dec R.closed).obj (L.model π))).representation)
    (hb : IsAdmissible (C.induce (C.jacquet π)).representation) (f : SchwartzBruhat L.X) :
    Character.distribution L.haar _ ha f = C.inducedTrace (C.jacquet π) hb f := by
  let := C.na
  let := C.lc
  let j := full hH
  let V := R.ind ((jacquetFunctor R.dec R.closed).obj (L.model π))
  let b := GroupTransport.jacquetIsoApp R.dec C.decomp j hM hU R.closed C.closedU (L.model π)
  let d : pullback j V ≅ C.induce (C.jacquet π) :=
    GroupTransport.inductionIsoApp R.dec C.decomp j hP hM hU R.closed C.closedU
      ((jacquetFunctor R.dec R.closed).obj (L.model π)) ≪≫
      (normalizedInductionFunctor C.decomp C.closedU).mapIso b
  have hv := isAdmissible_comp_continuousMulEquiv V.representation j ha
  have hf : Hecke.TestFunction.pullback j.symm.toHomeomorph (Cut.test L H f) = f := by
    ext x
    rfl
  have eq := JacquetLanglands.distribution_comp_continuousMulEquiv L.haar
    (Cut.measure L H) j (fullMeasure hH) V.representation ha hv (Cut.test L H f)
  rw [hf] at eq
  exact eq.symm.trans (LinearMap.congr_fun
    (Character.distribution_eq_of_equiv (Cut.measure L H) hv hb (equivOfIso d)) _)

private theorem compareCoset (D : IndexTwo L.identity.toSubgroup)
    {V W : Type (max g r)} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ L.X V) (τ : Representation ℂ L.identity.toSubgroup W)
    (B : Module.End ℂ W) (e : Representation.Equiv (ρ.comp L.identity.toSubgroup.subtype) τ)
    (ht : ∀ a, e (ρ D.ε a) = B (e a)) (had : IsAdmissible τ)
    (f : SchwartzBruhat L.X) (hf : ∀ y, y ∈ L.identity → f y = 0) :
    ∃ ha : IsAdmissible ρ, twistedDistribution (identityHaar L) τ had B
      (outerRestriction L.identity.isOpen D f) = Character.distribution L.haar ρ ha f := by
  have hc := isAdmissible_of_equiv e.symm had
  have ha := isAdmissible_of_comp_subtype L.identity.isOpen ρ hc
  refine ⟨ha,?_⟩
  have h : e.toLinearEquiv.conj (ρ D.ε) = B := by
    apply LinearMap.ext
    intro y
    obtain ⟨a,rfl⟩ := e.toLinearEquiv.surjective y
    change e (ρ D.ε (e.toLinearEquiv.symm (e.toLinearEquiv a))) = _
    rw [e.toLinearEquiv.symm_apply_apply]
    exact ht a
  have eq := twistedDistribution_eq_of_equivalent (identityHaar L) hc had e (ρ D.ε)
  rw [h] at eq
  rw [eq]
  exact (character_of_vanish_on L.identity.isOpen L.haar (identityHaar L) rfl D
    ρ ha hc f hf).symm

section Stable
variable [NonarchimedeanGroup L.X] [NonarchimedeanGroup L.identity.toSubgroup]
  {Roots : Type} [LinearOrder Roots] [Fintype Roots] {S : ExtensionData L Roots}
  (I : ExtensionSystem.{g,r} L Roots S)

omit [LinearOrder Roots] [Fintype Roots] in
set_option maxHeartbeats 4500000 in
private theorem termOnChart
    (s : Finset Roots) (hs : s.map S.F.a.toEmbedding = s)
    {M : Subgroup L.X} (R : IndexTwo.Parabolic L.identity M) (hε : S.D.ε ∈ M)
    (hp : R.P.subgroupOf L.identity.toSubgroup = S.P s)
    (hm : M.subgroupOf L.identity.toSubgroup = S.M s)
    (hu : R.U.subgroupOf L.identity.toSubgroup = S.U s)
    (π : L.Irr.{g,max g r}) :
    let V := R.ind ((jacquetFunctor R.dec R.closed).obj (L.model π))
    let τ := Complex.termRepresentation S.P S.M S.U S.h S.closed (L.restrictIdentity π) s
    let B := termTransport S.h S.closed S.F (L.restrictIdentity π) (L.restrictIdentity π)
      (S.epsilon π) (S.epsilon_spec π) hs
    ∃ e : Representation.Equiv (V.representation.comp L.identity.toSubgroup.subtype) τ,
      ∀ a, e (V.representation S.D.ε a) = B (e a) := by
  let V := R.ind ((jacquetFunctor R.dec R.closed).obj (L.model π))
  let τ := Complex.termRepresentation S.P S.M S.U S.h S.closed (L.restrictIdentity π) s
  let B := termTransport S.h S.closed S.F (L.restrictIdentity π) (L.restrictIdentity π)
    (S.epsilon π) (S.epsilon_spec π) hs
  obtain ⟨e₀,he⟩ := termEquiv S.D R (L.model π) hε (S.h s) (S.closed s) hp hm hu
  let e : Representation.Equiv (V.representation.comp L.identity.toSubgroup.subtype) τ := e₀
  refine ⟨e,?_⟩
  · intro a
    apply smoothFunctions_ext (σ := Complex.coefficientRepresentation S.P S.M S.U S.h S.closed
      (L.restrictIdentity π) s)
    intro k
    let ρ := inducingRepresentation R.dec R.closed ((jacquetFunctor R.dec R.closed).obj (L.model π))
    obtain ⟨v,hv⟩ := Jacquet.Localization.mk_surjective (L.model π).representation R.U 1
      (Induction.eval _ ρ a (S.D.conjugation k))
    obtain ⟨h₁,h₂⟩ := he a k v hv.symm
    have hk : S.F.θ.symm k = S.D.conjugation k := by
      apply S.F.θ.injective
      rw [ContinuousMulEquiv.apply_symm_apply, S.hF, S.D.conjugation_conjugation]
    refine h₂.trans ?_
    refine Eq.trans ?_ (termTransport_eval S.h S.closed S.F (L.restrictIdentity π)
      (L.restrictIdentity π) (S.epsilon π) (S.epsilon_spec π) hs (e a) k).symm
    rw [hk]
    refine Eq.trans ?_ (congrArg (valueMap S.F (L.restrictIdentity π) (L.restrictIdentity π)
      (S.epsilon π) (S.epsilon_spec π) hs) h₁.symm)
    rfl

set_option maxHeartbeats 3200000 in
private theorem naturalFull
    (s : Finset Roots) (hs : s.map S.F.a.toEmbedding = s)
    {M : Subgroup L.X} (R : IndexTwo.Parabolic L.identity M) (hε : S.D.ε ∈ M)
    (hp : R.P.subgroupOf L.identity.toSubgroup = S.P s)
    (hm : M.subgroupOf L.identity.toSubgroup = S.M s)
    (hu : R.U.subgroupOf L.identity.toSubgroup = S.U s)
    (π : L.Irr.{g,max g r}) (f : SchwartzBruhat L.X) (hf : ∀ y, y ∈ L.identity → f y = 0) :
    ∃ ha : IsAdmissible (R.ind ((jacquetFunctor R.dec R.closed).obj (L.model π))).representation,
      naturalTrace S.h S.closed (identityHaar L) S.F (S.epsilon π) (S.epsilon_spec π)
        (I.adm π) s (outerRestriction L.identity.isOpen S.D f) =
          Character.distribution L.haar _ ha f := by
  rw [naturalTrace, dite_eq_left hs]
  obtain ⟨e,ht⟩ := termOnChart (S := S) s hs R hε hp hm hu π
  exact compareCoset.{g,r} S.D _ _ _ e ht (termAdmissible (I.adm π) s) f hf

private theorem stableTrace (hH : ∀ y, y ∈ H) (C : Cut L H)
    (s : Finset Roots) (hs : s.map S.F.a.toEmbedding = s)
    {M : Subgroup L.X} (R : IndexTwo.Parabolic L.identity M) (hε : S.D.ε ∈ M)
    (hp : R.P.subgroupOf L.identity.toSubgroup = S.P s)
    (hm : M.subgroupOf L.identity.toSubgroup = S.M s)
    (hu : R.U.subgroupOf L.identity.toSubgroup = S.U s)
    (hP : ∀ y : H.toSubgroup, y ∈ C.P ↔ y.val ∈ R.P)
    (hM : ∀ y : H.toSubgroup, y ∈ C.M ↔ y.val ∈ M)
    (hU : ∀ y : H.toSubgroup, y ∈ C.U ↔ y.val ∈ R.U)
    (π : L.Irr.{g,max g r}) (hb : IsAdmissible (C.induce (C.jacquet π)).representation)
    (f : SchwartzBruhat L.X) (hf : ∀ y, y ∈ L.identity → f y = 0) :
    naturalTrace S.h S.closed (identityHaar L) S.F (S.epsilon π) (S.epsilon_spec π)
      (I.adm π) s (outerRestriction L.identity.isOpen S.D f) =
        C.inducedTrace (C.jacquet π) hb f := by
  obtain ⟨ha,heq⟩ := naturalFull I s hs R hε hp hm hu π f hf
  have hfull := fullTrace.{g,r} (L := L) (H := H) hH C R hP hM hU π ha hb f
  exact Eq.trans heq hfull

end Stable

variable {P : Type} [Fintype P] (E : L.ExtensionChart.{g,r})
  (C : Cuts.{g,max g r} L H P)

private theorem outer (h : E.OuterCuts C) (π : L.Irr.{g,max g r})
    (f : SchwartzBruhat L.X) (hf : ∀ y, y ∈ L.identity → f y = 0) :
    E.models.outer π f = C.alternating π f := by
  let := E.finite
  let := E.order
  let := E.nonarch
  obtain ⟨hH,na,t,ht⟩ := h
  let := na
  change E.system.outer π f = _
  rw [E.system.outer_apply, Finset.sum_subtype _
    (p := fun s : Finset E.Roots => s.map E.data.F.a.toEmbedding = s) (by simp)]
  simp only [Cuts.alternating, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  symm
  refine Fintype.sum_equiv t _ _ (fun p => ?_)
  obtain ⟨hr,M,R,hε,hp,hm,hu,hP,hM,hU⟩ := ht p
  rw [hr, pow_add, mul_assoc]
  exact congrArg (_ * ·) (congrArg (_ * ·)
    (stableTrace E.system hH (C.cut p) (t p).val (t p).property R hε hp hm hu hP hM hU
      π (C.induced p π) f hf).symm)

private theorem innerTrace [NonarchimedeanGroup L.identity.toSubgroup]
    (c : Cut L L.identity) {Q M U : Subgroup L.identity.toSubgroup}
    (d : IsSemidirectDecomposition Q M U) (hc : IsClosed (U : Set L.identity.toSubgroup))
    (hq : c.P = Q) (hm : c.M = M) (hu : c.U = U)
    (π : L.Irr.{g,max g r})
    (ha : IsAdmissible ((inductionJacquetFunctor.{g,r} d hc).obj
      (L.restrictIdentity π)).representation)
    (hb : IsAdmissible (c.induce (c.jacquet π)).representation) (f : SchwartzBruhat L.X) :
    Character.distribution (identityHaar L) _ ha (innerRestriction L.identity.isOpen f) =
      c.inducedTrace (c.jacquet π) hb f := by
  subst Q M U
  rfl

private theorem inner (h : E.InnerCuts C) (π : L.Irr.{g,max g r})
    (f : SchwartzBruhat L.X) : E.models.inner π f = C.alternating π f := by
  let := E.finite
  let := E.order
  let := E.nonarch
  obtain ⟨e,t,ht⟩ := h
  subst H
  change E.system.inner π f = _
  rw [E.system.inner_apply]
  simp only [Cuts.alternating, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  symm
  refine Fintype.sum_equiv t _ _ (fun p => ?_)
  obtain ⟨hr,hq,hm,hu⟩ := ht p
  rw [hr, pow_add, mul_assoc]
  exact congrArg (_ * ·) (congrArg (_ * ·)
    (innerTrace (C.cut p) (E.data.h (t p)) (E.data.closed (t p)) hq hm hu π
      (termAdmissible (E.system.adm π) (t p)) (C.induced p π) f).symm)

private theorem endpoint (hL : Subsingleton L.X) (h : Nonempty P ∧ Subsingleton P ∧ ∀ p, C.rank p = 0)
    (π : L.Irr.{g,max g r}) (f : SchwartzBruhat L.X) :
    L.theta π f = C.alternating π f := by
  obtain ⟨⟨p⟩,hP,hr⟩ := h
  let := hP
  let := hL
  let := (C.cut p).na
  let := (C.cut p).lc
  have hH : ∀ y, y ∈ H := fun y => (Subsingleton.elim (1 : L.X) y) ▸ H.one_mem
  let e := full hH
  have he := endpointInductionJacquetIso.{g,r} (C.cut p).decomp (C.cut p).closedU
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Cut.model L H π)
  have ha := isAdmissible_comp_continuousMulEquiv (L.model π).representation e π.property
  have hf : Hecke.TestFunction.pullback e.symm.toHomeomorph (Cut.test L H f) = f := by
    ext x
    rfl
  have eq := JacquetLanglands.distribution_comp_continuousMulEquiv L.haar (Cut.measure L H)
    e (fullMeasure hH) _ π.property ha (Cut.test L H f)
  rw [hf] at eq
  rw [Cuts.alternating, Fintype.sum_subsingleton _ p, hr, pow_zero, one_smul]
  exact eq.symm.trans (LinearMap.congr_fun (Character.distribution_eq_of_equiv
    (Cut.measure L H) ha (C.induced p π) (equivOfIso he.symm)) _)

end Orthogonal
end LocalGroup

theorem orderedOrthogonal : OrderedOrthogonalStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K k _ _ _ _ B T x s ho P _ C h π f hf
  unfold PacketTable.GeometricOperators.OrthogonalCuts at h
  by_cases hp : 0 < (B.index (B.P x).group).degree
  · rw [dite_eq_left hp] at h
    rw [PacketTable.Operators.models, dite_eq_left ho, T.positive _ ho hp]
    by_cases hs : s ∈ (B.P x).family.plus
    · rw [ite_eq_left hs] at h
      rw [ite_eq_right (fun a => a.2 hs)]
      exact LocalGroup.Orthogonal.inner (T.extension _ ho hp) C h π f
    · rw [ite_eq_right hs] at h
      rw [ite_eq_left ⟨ho,hs⟩]
      exact LocalGroup.Orthogonal.outer (T.extension _ ho hp) C h π f ((hf ho).2 hs)
  · rw [dite_eq_right hp] at h
    have hz : B.index (B.P x).group = Index.splitEven 0 := by
      rw [B.kind] at ho
      generalize B.index (B.P x).group = G at ho hp ⊢
      cases G with
      | evenO n disc v =>
        cases n with
        | zero => obtain rfl := v rfl; rfl
        | succ n => simp [Index.degree] at hp
      | _ => contradiction
    have ht := T.endpoint _ hz
    by_cases hs : s ∈ (B.P x).family.plus
    · rw [ite_eq_right (fun a => a.2 hs), T.zero _ hz]
      exact LocalGroup.Orthogonal.endpoint.{g,max (a+1) r} C ht (h hs) π f
    · have hzero : f = 0 := by
        ext y
        exact (hf ho).2 hs y ((ht.elim 1 y) ▸ (B.group x).identity.one_mem)
      rw [hzero, ite_eq_left ⟨ho,hs⟩, map_zero, map_zero]

end Langlands.Endoscopy.Classification
