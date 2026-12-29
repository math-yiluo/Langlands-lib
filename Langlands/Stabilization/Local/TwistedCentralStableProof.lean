import Langlands.Stabilization.Local.TwistedCentralStable
import Langlands.Stabilization.Local.TwistedCentralGeomProof

/-! # Descent on both arguments of the auxiliary compact term -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis Endoscopy.Weighted.OrbitalGerm
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w

private theorem testKernel (M : Tests.{0,0}) (u : M.Test) :
    u ∈ M.kernel ↔ ∀ p, M.orbital p u = 0 := by
  rw [Tests.kernel, Submodule.mem_iInf]
  exact Iff.rfl

private theorem zeroTest (M : Tests.{0,0}) (u : M.Test) :
    M.classOf u = 0 ↔ ∀ p, M.orbital p u = 0 := by
  rw [← LinearMap.mem_ker, Tests.classOf, Submodule.ker_mkQ, testKernel]

private theorem factorPair {X V U : Type} [AddCommGroup X] [Module ℂ X]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
    (M : Tests.{0,0}) (q : X →ₗ[ℂ] U) (i : V →ₗ[ℂ] U)
    (T : X →ₗ[ℂ] Module.Dual ℂ M.Test)
    (surj : ∀ v, ∃ c, q c = i v) (hq : LinearMap.ker q ≤ LinearMap.ker T)
    (ht : ∀ c, M.kernel ≤ LinearMap.ker (T c)) :
    ∃ J : V →ₗ[ℂ] Dist M, ∀ v c, q c = i v → ∀ u, J v (M.classOf u) = T c u := by
  choose s hs using surj
  have eq (c d : X) (e : q c = q d) : T c = T d :=
    LinearMap.sub_mem_ker_iff.mp (hq (LinearMap.sub_mem_ker_iff.mpr e))
  let L : V →ₗ[ℂ] Module.Dual ℂ M.Test :=
    { toFun := fun v => T (s v)
      map_add' := by
        intro v w
        rw [← map_add]
        exact eq _ _ (by rw [hs, map_add, map_add, hs, hs])
      map_smul' := by
        intro a v
        change T (s (a • v)) = a • T (s v)
        rw [← map_smul]
        exact eq _ _ (by rw [hs, map_smul, map_smul, hs]) }
  let J : V →ₗ[ℂ] Dist M :=
    { toFun := fun v => M.kernel.liftQ (L v) (ht (s v))
      map_add' := by
        intro v w
        apply LinearMap.ext
        intro x
        obtain ⟨u, rfl⟩ := M.kernel.mkQ_surjective x
        exact LinearMap.congr_fun (map_add L v w) u
      map_smul' := by
        intro a v
        apply LinearMap.ext
        intro x
        obtain ⟨u, rfl⟩ := M.kernel.mkQ_surjective x
        exact LinearMap.congr_fun (map_smul L a v) u }
  exact ⟨J, fun v c e u => LinearMap.congr_fun (eq (s v) c ((hs v).trans e.symm)) u⟩

set_option maxHeartbeats 2000000 in
theorem twistedCentralStable : TwistedCentralStableStatement.{w} := by
  intro F _ _ _ _ _ Y
  constructor
  · have hk : (auxOrdinary Y).kernel ≤ LinearMap.ker Y.tests.classOf := by
      rw [Tests.classOf, Submodule.ker_mkQ]
      intro u hu
      apply (testKernel Y.tests u).mpr
      intro p
      change (∑ q ∈ (Y.S.representatives p).reps, Y.S.normalized Y.s q) u = 0
      erw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun q _ => (testKernel (auxOrdinary Y) u).mp hu q
    refine ⟨(auxOrdinary Y).kernel.liftQ Y.tests.classOf hk, ?_, fun _ => rfl⟩
    intro x
    obtain ⟨u, rfl⟩ := Y.tests.kernel.mkQ_surjective x
    exact ⟨(auxOrdinary Y).classOf u, rfl⟩
  intro N _ _ B D S H A P C h hc g
  obtain ⟨I, hi, _, hr, hs, cut⟩ := twistedCentralGeom A P h g
  let i : stableGeom Y →ₗ[ℂ] (Y.E.testSpace Y.S.χ → ℂ) :=
    { toFun := fun d u => d.val (Y.tests.classOf u)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have surj (d : stableGeom Y) : ∃ c, C.project P c = i d := by
    obtain ⟨O, _, ho⟩ := d.property
    obtain ⟨c, _, he, _, _⟩ := hc.lift d O ho
    exact ⟨c, funext he⟩
  have hq : LinearMap.ker (C.project P) ≤ LinearMap.ker (I.comp P.combine) := by
    intro c he
    change I (P.combine c) = 0
    change C.project P c = 0 at he
    exact hr (hc.relations c he)
  have ht (c : rationalPoints B.U.space.G →₀ ℂ) :
      (auxOrdinary (B.V g)).kernel ≤ LinearMap.ker (I (P.combine c)) := by
    intro u hu
    change I (P.combine c) u = 0
    let E : Set (HeightImage (B.V g).φ) :=
      (fun p => imageHeight B.levi p g) '' (c.support : Set _)
    let b := E.indicator (fun _ => (1 : ℂ))
    have hb : (Function.support b).Finite :=
      (c.support.finite_toSet.image (fun p => imageHeight B.levi p g)).subset
        Set.support_indicator_subset
    have hone : ∀ p ∈ c.support, b (imageHeight B.levi p g) = 1 :=
      fun p hp => Set.indicator_of_mem (show imageHeight B.levi p g ∈ E from ⟨p, hp, rfl⟩) _
    obtain ⟨v, hv, _⟩ := twistedCentralSlice A g u b hb
    have hz : (B.W g).space.tests.classOf v = 0 := by
      apply (zeroTest (B.W g).space.tests v).mpr
      intro p
      obtain ⟨a, _, ha⟩ := hc.regular g p
      have he : (B.V g).S.normalized (B.V g).s p u = 0 :=
        (testKernel (auxOrdinary (B.V g)) u).mp hu p
      erw [ha b hb u v hv, he, mul_zero]
    erw [cut u c b hb hone v hv, hz, map_zero]
  obtain ⟨J, hj⟩ := factorPair (auxOrdinary (B.V g)) (C.project P) i (I.comp P.combine)
    surj hq ht
  have eval : A.Evaluates P C g J := by
    intro d c he u
    rw [hj d c (funext he) u]
    change I (P.combine c) u = _
    erw [PointMeasures.combine, Finsupp.linearCombination_apply]
    unfold Finsupp.sum
    erw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p _ => ?_
    erw [map_smul, LinearMap.smul_apply, hi, smul_eq_mul]
    rfl
  refine ⟨J, eval, ?_, ?_⟩
  · intro J' hj'
    apply LinearMap.ext
    intro d
    obtain ⟨c, he⟩ := surj d
    have hc' : C.represents P d c := congrFun he
    apply LinearMap.ext
    intro f
    obtain ⟨u, rfl⟩ := (auxOrdinary (B.V g)).kernel.mkQ_surjective f
    exact (hj' d c hc' u).trans (eval d c hc' u).symm
  · intro f
    obtain ⟨u, rfl⟩ := (auxOrdinary (B.V g)).kernel.mkQ_surjective f
    obtain ⟨K, hK, hz⟩ := hs u
    obtain ⟨Ω, hΩ, hsub⟩ := exists_compact_superset hK
    refine ⟨Ω, hΩ, ?_⟩
    intro d O hd ho
    obtain ⟨c, R, he, hR, hp⟩ := hc.lift d O hd
    refine (hj d c (funext he) u).trans (hz (P.combine c) R hR ?_)
    refine Set.disjoint_left.mpr ?_
    rintro p h ⟨z, y, hy, eq⟩
    exact closure_avoids_conjugate hsub ho (hp h) (MulOpposite.unop z) y hy eq

end Langlands.Stabilization.Local.Twisted
