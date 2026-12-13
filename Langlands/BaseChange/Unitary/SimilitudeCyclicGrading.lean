import Langlands.BaseChange.Unitary.PrincipalSeriesCyclicMatrix
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixModulus
import Langlands.BaseChange.Unitary.PrincipalSeriesPermutationRepresentatives
import Langlands.BaseChange.Unitary.SimilitudeCyclicActionContinuity
import Langlands.BaseChange.Unitary.SimilitudeNormComparison

/-! # The canonical cyclic grading for similitude groups -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open Langlands.Shimura
open PrincipalSeries

namespace PrincipalSeries.BorelData

variable {G : Type*} [Group G] [TopologicalSpace G] (B : BorelData G)
  (H : Subgroup G) (hH : IsClosed (H : Set G)) (hM : B.borel.M ≤ H)

/-- The inclusion of the restricted Borel into the ambient Borel. -/
def restrictedBorelInclusion : (B.restrict H hH hM).borel.P →* B.borel.P :=
  H.subtype.subgroupComap B.borel.P


theorem isIwasawa_restrict (hIw : B.IsIwasawa)
    (hpk : ∀ g ∈ H, ∃ k ∈ B.level.subgroup, k ∈ H ∧ g * k ∈ B.borel.P) :
    (B.restrict H hH hM).IsIwasawa where
  exists_mul_mem g := by
    obtain ⟨k, hk, hkH, h⟩ := hpk g g.2
    exact ⟨⟨k, hkH⟩, hk, h⟩
  projection_mem p hp := by
    let T := (B.restrict H hH hM).borel
    let u : B.borel.U := ⟨(T.decomposition p).1.val, (T.decomposition p).1.2⟩
    let m : B.borel.M := ⟨(T.decomposition p).2.val, (T.decomposition p).2.2⟩
    have he := B.borel.decomposition_unique (B.restrictedBorelInclusion H hH hM p) u m
      (congrArg Subtype.val (T.decomposition_val p))
    have hm := hIw.projection_mem (B.restrictedBorelInclusion H hH hM p) hp
    rw [B.borel.projection_apply, he] at hm
    exact hm

end PrincipalSeries.BorelData

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)
  [IsTopologicalRing S] [T2Space S] [NeZero n]

theorem standardLeviPrincipalSeriesBorel_isIwasawa (h2 : IsUnit (2 : S))
    (P : StandardLeviShape C.unitary) : (C.standardLeviPrincipalSeriesBorel P).IsIwasawa :=
  C.principalSeriesBorel.isIwasawa_restrict (C.standardLevi P) (C.isClosed_standardLevi P)
    (C.torus_le_standardLevi P) (C.principalSeriesBorel_isIwasawa h2)
    (fun _ hg => C.exists_mul_mem_B_of_mem_standardLevi P hg)

set_option maxHeartbeats 600000 in
theorem hasCanonicalGrading (h2 : IsUnit (2 : S)) (σ : CyclicBorelAction C.principalSeriesBorel)
    (hc : Continuous σ.automorphism)
    (hw : σ.weyl = weylMulAut σ.automorphism C.principalSeriesBorel.borel.M σ.preserves_torus)
    (he : ∀ g, (C.principalSeriesMatrixModel h2).IdempotentEntries g →
      (C.principalSeriesMatrixModel h2).IdempotentEntries (σ.automorphism g)) :
    σ.HasCanonicalGrading := by
  have := C.compactSpace_leftQuotient_B
  exact (C.principalSeriesMatrixModel h2).hasCanonicalGrading_of_inverseTranspose
    C.isClosedEmbedding_toPi.isEmbedding C.mem_oppositeRadical_iff
    C.inverseTransposeContinuousAut (fun g w => congrFun (C.toPi_inverseTransposeFun g) w)
    (fun x _ u hu a b ha ha' hb hb' hab =>
      (C.exists_toPi_eq_of_factorization x u hu a b ha ha' hb hb' hab).imp fun _ hg => hg.1)
    (C.principalSeriesBorel_isLimitOfCompactSubgroups h2)
    (C.continuous_principalSeriesBorel_projection h2)
    σ hc (C.principalSeriesBorel_isIwasawa h2) hw he
    (fun w => (C.weylRepresentative h2 w).element) (C.classOf_weylRepresentative h2)
    (fun w s => ⟨(C.fullMatrixChart h2).model.weylPerm w s,
      congrFun (C.toPi_permElement ((C.fullMatrixChart h2).isMirrorFamily_weylPerm w)) s⟩)

set_option maxHeartbeats 600000 in
theorem standardLevi_hasCanonicalGrading (h2 : IsUnit (2 : S)) (P : StandardLeviShape C.unitary)
    (σ : CyclicBorelAction (C.standardLeviPrincipalSeriesBorel P))
    (hc : Continuous σ.automorphism)
    (hw : σ.weyl = weylMulAut σ.automorphism (C.standardLeviPrincipalSeriesBorel P).borel.M
      σ.preserves_torus)
    (he : ∀ g, (C.standardLeviMatrixModel h2 P).IdempotentEntries g →
      (C.standardLeviMatrixModel h2 P).IdempotentEntries (σ.automorphism g)) :
    σ.HasCanonicalGrading := by
  have := C.compactSpace_leftQuotient_standardLevi P
  have : SecondCountableTopology C.G := C.secondCountableTopology
  have : SecondCountableTopology (C.standardLevi P) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  let θ : C.standardLevi P ≃ₜ* C.standardLevi P :=
    Aubert.General.GroupTransport.subgroupEquiv C.inverseTransposeContinuousAut
      (C.mem_standardLevi_iff_inverseTransposeFun P)
  exact (C.standardLeviMatrixModel h2 P).hasCanonicalGrading_of_inverseTranspose
    (C.isClosedEmbedding_toPi_comp_standardLevi P).isEmbedding
    (fun g => C.mem_oppositeRadical_iff g.val) θ
    (fun g w => congrFun (C.toPi_inverseTransposeFun g.val) w)
    (fun x _ u hu a b ha ha' hb hb' hab => by
      obtain ⟨g, hgL, hg⟩ := C.exists_toPi_eq_of_factorization_standardLevi P x.val u.val x.2
        hu u.2 a b ha ha' hb hb' hab
      exact ⟨⟨g, hgL⟩, hg⟩)
    (C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P)
    (C.continuous_standardLeviPrincipalSeriesBorel_projection h2 P)
    σ hc (C.standardLeviPrincipalSeriesBorel_isIwasawa h2 P) hw he
    (fun w => (C.leviWeylRepresentative h2 P w).element) (C.classOf_leviWeylRepresentative h2 P)
    (fun w s => ⟨(C.leviMatrixChart h2 P).model.weylPerm w s,
      congrFun (C.toPi_permElement ((C.leviMatrixChart h2 P).isMirrorFamily_weylPerm w)) s⟩)

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

theorem action_idempotentEntries (g : D.upper.G) (hg : D.upperMatrixModel.IdempotentEntries g) :
    D.upperMatrixModel.IdempotentEntries (D.action g) := by
  intro w i j
  have he : D.upper.linearMatrix g i j * D.upper.linearMatrix g i j = D.upper.linearMatrix g i j :=
    funext fun v => hg v i j
  have he' := congrArg D.coefficientAction he
  rw [map_mul] at he'
  exact congrFun he' w

theorem hasCanonicalGrading (h2 : IsUnit (2 : D.extension.L)) :
    D.cyclicBorelAction.HasCanonicalGrading :=
  D.upper.hasCanonicalGrading h2 _ D.continuous_action rfl D.action_idempotentEntries

variable (P : StandardLeviShape D.base.unitary) (Q : StandardLeviShape D.upper.unitary)

theorem continuous_leviCyclicBorelActionOf (hQ : Q = D.extendStandardLeviShape P) :
    Continuous (D.leviCyclicBorelActionOf P Q hQ).automorphism :=
  (D.continuous_action.comp continuous_subtype_val).subtype_mk _

theorem levi_hasCanonicalGrading (hQ : Q = D.extendStandardLeviShape P)
    (h2 : IsUnit (2 : D.extension.L)) : (D.leviCyclicBorelActionOf P Q hQ).HasCanonicalGrading :=
  D.upper.standardLevi_hasCanonicalGrading h2 Q _ (D.continuous_leviCyclicBorelActionOf P Q hQ)
    rfl (fun g => D.action_idempotentEntries g.val)

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
