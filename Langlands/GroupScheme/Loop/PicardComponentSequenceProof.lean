import Langlands.GroupScheme.Loop.PicardComponentSequence
import Langlands.GroupScheme.Loop.ComponentValuationProof
import Langlands.GroupScheme.Loop.SmoothAffineGrassmannianFiniteTypeProof
import Langlands.GroupScheme.CommutativeSubquotients
import Langlands.GroupScheme.IntegralModel.RelativeComponentConstruction
import Langlands.GroupScheme.Dynamic.UnipotentConnected

/-! # Construction of the component sequence and the connected model quotient -/

noncomputable section
universe u v

open CategoryTheory _root_.AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.Loop

open FppfTorsor IdentityComponent Langlands.Topology RelativeIdentityComponent
open scoped HenselianComponents

private theorem neutral_model {K : Type u} [Field K]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K)))))
    [IsCommMonObj G.X] [Smooth G.X.hom] [IsAffineHom G.X.hom] :
    ∃ (J : GroupScheme (Spec (CommRingCat.of (PowerSeries (CommRingCat.of K))))) (i : J ⟶ G),
      IsRelativeIdentityComponent G i ∧ IsCommMonObj J.X ∧ Smooth J.X.hom ∧ IsAffineHom J.X.hom := by
  obtain ⟨J, i, hi, hJ, _⟩ := smoothExistence _ G inferInstance
  have := hi.mono_hom
  exact ⟨J, i, hi, isCommMonObj_of_mono i, hJ,
    smoothDvrAffineness _ G inferInstance inferInstance J i hi⟩

private theorem quotient_unique {L Λ : Type*} [Group L] [Group Λ] {B : Subgroup L}
    (v : L →* Λ) (hv : Function.Surjective v) (h : B = v.ker) :
    ∃ _ : B.Normal, ∃! d : (L ⧸ B) ≃* Λ, ∀ x, d (QuotientGroup.mk x) = v x := by
  subst B
  refine ⟨inferInstance, QuotientGroup.quotientKerEquivOfSurjective v hv, fun _ => rfl, ?_⟩
  intro d hd
  apply MulEquiv.ext
  intro x
  induction x using QuotientGroup.induction_on with
  | _ x => exact hd x

set_option maxHeartbeats 2000000 in
theorem picardComponentSequence : PicardComponentSequenceStatement.{u,v} := by
  intro K _ _ ht G H _ _ _ _ _ _ f b hc hf R hR A Λ _ v hv hk
  have hcH := DynamicConnected.connectedSpace_of_iso (asIso ((baseChange b).map f)).symm
  obtain ⟨J, i, hi, hJc, hJs, hJa⟩ := neutral_model G
  obtain ⟨N, j, hj, hNc, hNs, hNa⟩ := neutral_model H
  obtain ⟨P, hP⟩ := smoothAffineGrassmannianFiniteType K J hJs hJa
  obtain ⟨U, hU⟩ := smoothAffineGrassmannianFiniteType K G inferInstance inferInstance
  obtain ⟨Q, hQ⟩ := smoothAffineGrassmannianFiniteType K N hNs hNa
  let X := (Picard.functorOfTwists ht J).obj A
  let Y := (Picard.functorOfTwists ht G).obj A
  let : TopologicalSpace X := P.geometricTopology
  let : TopologicalSpace Y := U.geometricTopology
  let : Algebra (PowerSeries K) K := PowerSeries.constantCoeff.toAlgebra
  obtain ⟨hfin, hr, hb, δ, p, hδ, hp, hinj, hker, hq, hseq⟩ :=
    neutralComponents.2 ht G J i hi hc P U hP
  obtain ⟨⟨g, hg, hgu⟩, hm, e, ⟨he, hd⟩, _⟩ :=
    componentValuation ht G J H N i j f hi hj hc hcH hf P Q R hQ hR v hv hk
  have hm' := picardTranslations ht G U
  have hseq' := hseq
  have hfk : Finite p.ker := by
    rw [← hker]
    exact Finite.of_surjective δ.rangeRestrict δ.rangeRestrict_surjective
  obtain ⟨hd', hr'⟩ := hd δ hδ
  refine ⟨J, i, hi, hJc, hJs, hJa, P, U, hP, hU, hfin, hr, hb, hm, hm', δ, p, hq,
    hδ, hp, hinj, hker, hfk, hq.surjective, hseq'.1, hseq'.2, e, he, ?_, hd', hr',
    N, j, hj, hNc, hNs, hNa, Q, hQ, g, hg, hgu, ?_⟩
  · intro e' he'
    apply MulEquiv.ext
    intro t
    obtain ⟨x, rfl⟩ := ((componentProjection_surjective X).comp (picardLoop_surjective J ht)) t
    exact (he' x).trans (he x).symm
  have hi' : IsIso ((baseChange b).map i) := hi.isIso_field (LaurentSeries K)
  have hj' : IsIso ((baseChange b).map j) := hj.isIso_field (LaurentSeries K)
  have hB : ((sectionLoop N).range.map (targetLoop j)).comap (targetLoop f) = v.ker := by
    have hs : Function.Surjective (algebraMap (PowerSeries K) K) :=
      fun y => ⟨PowerSeries.C y, PowerSeries.constantCoeff_C y⟩
    ext x
    rw [Subgroup.mem_comap, MonoidHom.mem_ker, hk]
    constructor
    · rintro ⟨_, ⟨z, rfl⟩, hz⟩
      refine ⟨rationalPoints.map j z, hz.symm.trans (targetLoop_sectionLoop j z), ?_⟩
      rw [← MonoidHom.mem_ker, reductionComponent_ker hs hj]
      exact ⟨z, rfl⟩
    · rintro ⟨y, hy, hred⟩
      rw [← MonoidHom.mem_ker, reductionComponent_ker hs hj] at hred
      obtain ⟨z, rfl⟩ := hred
      exact ⟨_, ⟨z, rfl⟩, (targetLoop_sectionLoop j z).trans hy.symm⟩
  refine ⟨bijective_loops f hf A, bijective_loops j hj' A, hB, quotient_unique v hv hB, ?_⟩
  have hg' : IsIso ((baseChange b).map g) := by
    apply (isIso_comp_right_iff _ ((baseChange b).map j)).mp
    rw [← Functor.map_comp, hg, Functor.map_comp]
    infer_instance
  obtain ⟨hdisc, hs, ho, hir, hz, _, eN, heN, _⟩ :=
    neronComponents ht J N H g j hj hcH hg' P Q R hQ hR
  let q := ((picardExtension ht g).app A).hom
  let r := eN.symm.trans e
  have hrq (z) : r (q z) = e (componentProjection X z) := by
    change e (eN.symm (q z)) = _
    rw [show q z = eN (componentProjection X z) from (heN z).symm, eN.symm_apply_apply]
  refine ⟨hdisc, hs, ho, ⟨⟨1, q.ker.one_mem⟩, hir⟩, hz, r, hrq, ?_⟩
  intro r' hr''
  apply MulEquiv.ext
  intro y
  obtain ⟨z, rfl⟩ := hs y
  exact (hr'' z).trans (hrq z).symm

end Langlands.GroupScheme.Loop
