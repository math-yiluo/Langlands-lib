import Langlands.Stabilization.Local.Weighted.MainTermsStatement
import Langlands.Stabilization.Local.Weighted.SourceStabilityProof
import Langlands.Stabilization.Local.Weighted.WeightedQuotientProof

/-! # Testing stable and endoscopic weighted integrals -/

open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

private theorem subtract_eval {A B : Tests.{0,0}} {W : Type} [Group W] [TopologicalSpace W]
    {K : Type} [Fintype K] (E : K → WeightedTransfer B W)
    (hel : ∀ i, (E i).datum.IsElliptic) (D : Submodule ℂ (Dist A))
    (I : Dist A →ₗ[ℂ] Dist B) (S : ∀ i, D →ₗ[ℂ] Dist (E i).target)
    (δ : D) (f : B.Q) :
    stableWeighted E I (fun i => (S i).exists_extend.choose) δ.val f =
      I δ.val f - ∑ i, (matrixCenterIndex (E i).datum : ℂ)⁻¹ * S i δ ((E i).transfer f) := by
  have he (i : K) : (S i).exists_extend.choose δ.val = S i δ :=
    LinearMap.congr_fun (S i).exists_extend.choose_spec δ
  simp only [stableWeighted, endoscopicWeighted, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply, he, LinearMap.dualMap_apply, smul_eq_mul]
  apply congrArg (I δ.val f - ·)
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [endoscopicFactor, ite_eq_left (hel i), Nat.cast_one, one_div]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
  {t : LocalTriplet X} {L : SourceLevi X M}

private theorem annihilator_test {A : Tests.{0,0}} (s : A.Index → A.Index →₀ ℂ)
    (T : Dist A) : T ∈ stableDual A s ↔ ∀ f ∈ stableKernel A s, T f = 0 := by
  rw [stableDual, Submodule.mem_dualAnnihilator]

set_option maxHeartbeats 900000 in
private theorem kernel_test (S : StableInputs t L) (B : LocalSystemB X)
    (δ : stableSourceGeom M S.levi) :
    S.integral B δ.val ∈ stableDual X.tests (sourceRows X S.ambient) ↔
    ∀ f ∈ stableKernel X.tests (sourceRows X S.ambient),
      (S.invariant B).integral δ.val f =
        ∑ i, (matrixCenterIndex (S.E.entry i).datum : ℂ)⁻¹ *
          S.lower B i δ ((S.E.entry i).transfer f) := by
  refine (annihilator_test _ _).trans (forall_congr' fun f => forall_congr' fun _ => ?_)
  exact (iff_of_eq (congrArg (· = 0) (subtract_eval (fun i => (S.E.entry i).entry)
    S.E.elliptic (stableSourceGeom M S.levi) (S.invariant B).integral (S.lower B) δ f))).trans
    sub_eq_zero

private theorem transfer_test (E : LeviTransfers L) (S : E.rows) (hd : E.Descends S)
    (I : Dist M.tests →ₗ[ℂ] Dist X.tests) (D : Submodule ℂ (Dist M.tests))
    (hle : D ≤ sourceGeom M) :
    MeasuredAgreement M X D (E.integral S) I ↔
      ∀ d, E.transfer d ∈ D → E.weighted S d = I (E.transfer d) := by
  have he (d : E.inputs) : E.integral S (E.transfer d) = E.weighted S d :=
    endoscopicIntegral_transfer (fun i => (E.levi i).entry)
      (fun i => stableGeom (E.levi i).Y)
      (fun i => (E.ambient i).individual (S i)) hd d
  rw [((sourceStabilityLaws M X).2.2 D _).1]
  constructor
  · intro h d hmem
    exact (he d).symm.trans (h _ hmem)
  · intro h T hT
    have hm : T ∈ LinearMap.range E.transfer := E.image.symm ▸ hle hT
    obtain ⟨d, rfl⟩ := hm
    exact (he d).trans (h d hT)

private theorem geometric_test (E : LeviTransfers L) (S : E.rows) (hd : E.Descends S)
    (I : Dist M.tests →ₗ[ℂ] Dist X.tests) :
    MeasuredAgreement M X (sourceGeom M) (E.integral S) I ↔
      ∀ d, E.weighted S d = I (E.transfer d) := by
  rw [transfer_test E S hd I _ le_rfl]
  refine ⟨fun h d => h d ?_, fun h d _ => h d⟩
  have hr : LinearMap.range E.transfer = sourceGeom M := E.image
  exact hr ▸ (show E.transfer d ∈ LinearMap.range E.transfer from ⟨d, rfl⟩)

set_option maxHeartbeats 900000 in
theorem mainTermsLaws : MainTermsLaws := by
  intro F _ _ _ _ _ X M t L
  refine ⟨?_, ?_, ?_⟩
  · intro S
    unfold StableWeightedStability
    refine forall_congr' fun B => ?_
    rw [((sourceStabilityLaws M X).2.2 _ _).2]
    exact ⟨fun h δ => (kernel_test S B δ).mp (h _ δ.property),
      fun h T hT => (kernel_test S B ⟨T, hT⟩).mpr (h ⟨T, hT⟩)⟩
  · intro C
    have h := geometric_test C.E C.stable C.descends C.invariant.integral
    have r := transfer_test C.E C.stable C.descends C.invariant.integral (regularGeom L)
      ((sourceStabilityLaws M X).1 L).1
    exact ⟨h, r, fun hall => r.mpr fun d _ => h.mp hall d⟩
  · intro C
    unfold EndoscopicWeightedIdentityB
    exact forall_congr' fun B => geometric_test C.E (C.variant B) (C.descends B)
      (C.inner.invariant B).integral

end Langlands.Stabilization.Local.Weighted
