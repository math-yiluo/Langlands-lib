import Langlands.Stabilization.Local.TwistedCentralGeom
import Langlands.Stabilization.Local.TwistedCentralSliceProof
import Langlands.Stabilization.Local.TwistedGeometricProof

/-! # Finite presentations of the auxiliary point integral -/

noncomputable section
open Classical
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer
open Langlands.Stabilization.Local.Weighted HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w

private theorem present {V W X : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
    (B : V →ₗ[ℂ] W) (R : V →ₗ[ℂ] X) (hb : LinearMap.range B = ⊤)
    (h : LinearMap.ker B ≤ LinearMap.ker R) :
    ∃ I : W →ₗ[ℂ] X, ∀ v, I (B v) = R v := by
  obtain ⟨s, hs⟩ := B.exists_rightInverse_of_surjective hb
  refine ⟨R.comp s, fun v => ?_⟩
  have hz : s (B v) - v ∈ LinearMap.ker B := by
    rw [LinearMap.mem_ker, map_sub]
    exact sub_eq_zero.mpr (LinearMap.congr_fun hs (B v))
  have hv := LinearMap.mem_ker.mp (h hz)
  rw [map_sub] at hv
  exact sub_eq_zero.mp hv

set_option maxHeartbeats 1800000 in
theorem twistedCentralGeom : TwistedCentralGeomStatement.{w} := by
  intro F _ _ _ _ _ Y N _ _ B D S H A P h g
  obtain ⟨T, ⟨ht, hχ, hs⟩, _⟩ := (twistedCentral A g).2
  have avg (u : B.TestsAt g) (p : rationalPoints Y.J) : T u p = A.average g u p := by
    have e : A.proj g (A.lift g u) = u := ((A.relations g).1 u).choose_spec
    exact (congrArg (fun v => T v p) e.symm).trans (ht _ p)
  have hpt := ((twistedGeometric P).2 h S H).2.1
  let t (p : rationalPoints B.U.space.G) : Module.Dual ℂ (B.TestsAt g) :=
    (LinearMap.proj (p : rationalPoints Y.J)).comp T
  let R := Finsupp.linearCombination ℂ t
  have cut (u : B.TestsAt g) (c : rationalPoints B.U.space.G →₀ ℂ)
      (b : HeightImage (B.V g).φ → ℂ) (hb : (Function.support b).Finite)
      (hone : ∀ p ∈ c.support, b (imageHeight B.levi p g) = 1)
      (v : SchwartzBruhat (rationalPoints (B.V g).J))
      (hv : ∀ x, v x = b ((twistedHeight (B.V g).φ).height x) * u.val x) :
      R c u = P.compact S g (P.combine c) ((B.W g).space.tests.classOf v) := by
    obtain ⟨v', hv', he⟩ := twistedCentralSlice A g u b hb
    have eq : v' = v := Hecke.TestFunction.ext fun x => (hv' x).trans (hv x).symm
    subst v'
    unfold R PointMeasures.combine
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
    unfold Finsupp.sum
    erw [map_sum, LinearMap.sum_apply, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun p hp => ?_
    erw [map_smul, LinearMap.smul_apply, LinearMap.smul_apply, hpt]
    apply congrArg (c p • ·)
    have e := he p
    erw [hone p hp, one_mul] at e
    exact (avg u p).trans e.symm
  have hk : LinearMap.ker P.combine ≤ LinearMap.ker R := by
    intro c hc
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro u
    let E : Set (HeightImage (B.V g).φ) :=
      (fun p => imageHeight B.levi p g) '' (c.support : Set _)
    let b := E.indicator (fun _ => (1 : ℂ))
    have hb : (Function.support b).Finite :=
      (c.support.finite_toSet.image (fun p => imageHeight B.levi p g)).subset
        Set.support_indicator_subset
    have hone : ∀ p ∈ c.support, b (imageHeight B.levi p g) = 1 :=
      fun p hp => Set.indicator_of_mem (show imageHeight B.levi p g ∈ E from ⟨p, hp, rfl⟩) _
    obtain ⟨v, hv, _⟩ := twistedCentralSlice A g u b hb
    erw [cut u c b hb hone v hv, LinearMap.mem_ker.mp hc, map_zero, LinearMap.zero_apply]
  have hspan : Submodule.span ℂ (Set.range P.generator) = ⊤ := by
    refine top_unique fun d _ => ?_
    obtain ⟨O, ho⟩ := d.property
    exact Submodule.span_mono (Set.image_subset_range P.generator (closure O)) (h.1 d O ho)
  have htop : LinearMap.range P.combine = ⊤ := by
    rw [PointMeasures.combine, Finsupp.range_linearCombination, hspan]
  obtain ⟨I, hI⟩ := present P.combine R htop hk
  have hi (p : rationalPoints B.U.space.G) : I (P.generator p) = t p := by
    simpa only [R, PointMeasures.combine, Finsupp.linearCombination_single, one_smul] using
      hI (Finsupp.single p 1)
  have eval (p : rationalPoints B.U.space.G) (u : B.TestsAt g) :
      I (P.generator p) u = T u p := LinearMap.congr_fun (hi p) u
  refine ⟨I, fun p u => (eval p u).trans (avg u p), ?_, ?_, ?_, ?_⟩
  · intro J hJ
    have hz : Submodule.span ℂ (Set.range P.generator) ≤ LinearMap.ker (J - I) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨p, rfl⟩
      apply LinearMap.mem_ker.mpr
      rw [LinearMap.sub_apply, sub_eq_zero]
      exact LinearMap.ext fun u => (hJ p u).trans ((eval p u).trans (avg u p)).symm
    rw [hspan] at hz
    exact sub_eq_zero.mp (LinearMap.ker_eq_top.mp (top_unique hz))
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, z, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [map_sub, map_smul, sub_eq_zero]
    apply LinearMap.ext
    intro u
    erw [LinearMap.smul_apply, eval, eval]
    exact hχ u z p
  · intro u
    obtain ⟨K, hK, hz⟩ := hs u
    obtain ⟨Ω, hΩ, hsub⟩ := exists_compact_superset hK
    refine ⟨Ω, hΩ, ?_⟩
    intro d O hd ho
    change d ∈ LinearMap.ker (I.flip u)
    refine (Submodule.span_le.mpr ?_) (h.1 d O hd)
    rintro _ ⟨p, hp, rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.flip_apply, eval]
    apply hz p
    rintro ⟨z, y, hy, he⟩
    have hcl : Y.E.project p ∈ closure (Y.E.project '' O) :=
      image_closure_subset_closure_image Y.E.continuous_project ⟨p, hp, rfl⟩
    exact closure_avoids_conjugate hsub ho hcl (MulOpposite.unop z) y hy he
  · intro u c b hb hone v hv
    rw [hI]
    exact cut u c b hb hone v hv

end Langlands.Stabilization.Local.Twisted
