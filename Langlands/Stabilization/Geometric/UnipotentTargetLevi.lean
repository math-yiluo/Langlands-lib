import Langlands.Stabilization.Geometric.UnipotentJointDescent
import Langlands.Endoscopy.Global.JointConjugacy

/-! # Stable target integrals under parabolic restriction -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical NNReal CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.RegularOrbit

attribute [local instance] Component.pointTopology

variable {F : Type} [Field F] [NumberField F] {v : Place F}
    {D B : LocalTestData v} {d : D.StableInputs} {b : B.StableInputs}
    {z : D.Index} {q : B.Index}

/-- A Levi inclusion on a stable class in the transfer target. The selected
representatives in the two groups can be unrelated. -/
structure TargetLevi (d : D.StableInputs) (b : B.StableInputs) (z : D.Index) (q : B.Index) where
  chart : Parabolic D B z.1 q.1
  point : chart.i z.2.val = q.2.val
  lift : ↥(d.R z.1 z.2).reps → B.Reg q.1
  common : ∀ s, chart.Common d.toOrbitalInputs b.toOrbitalInputs s.val (lift s)
  stable : ∀ s, geometricConjugate (CategoryTheory.Iso.refl (B.C q.1).G) q.2.val (lift s).val
  reflect : ∀ s t, (∃ x : (B.C q.1).points, x⁻¹ * (lift s).val * x = (lift t).val) →
    ∃ y : (D.C z.1).points, y⁻¹ * s.val.val * y = t.val.val
  covers : ∀ r ∈ (b.R q.1 q.2).reps, ∃ s, ∃ x : (B.C q.1).points, x⁻¹ * (lift s).val * x = r.val
  jac : ↥(d.R z.1 z.2).reps → ℝ≥0
  jacobian : ∀ s, chart.Jacobian s.val (jac s)
  weight : ∀ s, B.weight q.1 q.2 = D.weight z.1 z.2 * (chart.root s.val.val * (jac s : ℝ))

namespace TargetLevi

variable (R : TargetLevi d b z q)

theorem align : ∃ e : ↥(d.R z.1 z.2).reps ≃ ↥(b.R q.1 q.2).reps,
    ∀ s, ∃ x : (B.C q.1).points, x⁻¹ * (e s).val.val * x = (R.lift s).val := by
  choose r hr x hx using fun s => (b.R q.1 q.2).covers _ (R.stable s)
  let e : ↥(d.R z.1 z.2).reps → ↥(b.R q.1 q.2).reps := fun s => ⟨r s,hr s⟩
  have hi : Function.Injective e := by
    intro s t h
    have he : r s = r t := congrArg Subtype.val h
    have hc : ∃ u : (B.C q.1).points, u⁻¹ * (R.lift s).val * u = (R.lift t).val := by
      refine ⟨(x s)⁻¹ * x t,?_⟩
      rw [← hx s,← hx t,he]
      group
    obtain ⟨y,hy⟩ := R.reflect s t hc
    exact Subtype.ext ((d.R _ _).unique _ s.property _ t.property y hy)
  have hs : Function.Surjective e := by
    intro t
    obtain ⟨s,y,hy⟩ := R.covers t.val t.property
    refine ⟨s,Subtype.ext ((b.R _ _).unique _ (hr s) _ t.property (x s * y) ?_)⟩
    rw [← hy,← hx s]
    group
  exact ⟨Equiv.ofBijective e ⟨hi,hs⟩,fun s => ⟨x s,hx s⟩⟩

def classes := R.align.choose

theorem scale (s : ↥(d.R z.1 z.2).reps) :
    (D.weight z.1 z.2 : ℂ) * ((R.chart.root s.val.val : ℂ) * (R.jac s : ℂ)) =
      (B.weight q.1 q.2 : ℂ) := by
  rw [R.weight s]
  push_cast
  rfl

/-- Compare each term using the discriminants of the stable base points. -/
theorem value (g : B.Test) (u : D.Test) (hg : Continuous (g q.1).val)
    (hu : ∀ y, D.eval z.1 y u = R.chart.constant g y) (s : ↥(d.R z.1 z.2).reps) :
    (D.weight z.1 z.2 : ℂ) * d.toOrbitalInputs.classical ⟨z.1,s.val⟩ u =
      (B.weight q.1 q.2 : ℂ) * b.toOrbitalInputs.classical ⟨q.1,(R.classes s).val⟩ g := by
  obtain ⟨x,hx⟩ := R.align.choose_spec s
  have h := b.measures.classical_conj b.converges b.coherent
    (s := (R.classes s).val) (t := R.lift s) x hx
  rw [(R.common s).classical (R.jacobian s) g u hg hu,← mul_assoc,R.scale]
  exact congrArg ((B.weight q.1 q.2 : ℂ) * ·) (DFunLike.congr_fun h g)

theorem stable_value (g : B.Test) (u : D.Test) (hg : Continuous (g q.1).val)
    (hu : ∀ y, D.eval z.1 y u = R.chart.constant g y) :
    (D.weight z.1 z.2 : ℂ) * d.classical z u = (B.weight q.1 q.2 : ℂ) * b.classical q g := by
  simp only [LocalTestData.StableInputs.classical,LocalTestData.Measures.stableClassical,
    LinearMap.sum_apply,Finset.mul_sum]
  rw [← Finset.sum_attach,← Finset.sum_attach (s := (b.R q.1 q.2).reps)]
  exact Fintype.sum_equiv R.classes _ _ (R.value g u hg hu)

section Joint

open InfiniteData

variable {U T : InfiniteData F} {h : ∀ w, (U w).StableInputs} {k : ∀ w, (T w).StableInputs}
    {p : U.Index} {r : T.Index} (L : ∀ w, TargetLevi (h w) (k w) (p w) (r w))

private def coordinates (h : ∀ w, (U w).StableInputs) (p : U.Index) :
    ↥(InfiniteData.representatives h p) ≃ (∀ w, ↥((h w).R (p w).1 (p w).2).reps) where
  toFun s w := ⟨s.val w,Fintype.mem_piFinset.mp s.property w⟩
  invFun s := ⟨fun w => (s w).val,Fintype.mem_piFinset.mpr fun w => (s w).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def jointClasses : ↥(InfiniteData.representatives h p) ≃ ↥(InfiniteData.representatives k r) :=
  (coordinates h p).trans ((Equiv.piCongrRight fun w => (L w).classes).trans (coordinates k r).symm)

variable (a : Integrals (fun w => (h w).toOrbitalInputs))
    (c : Integrals (fun w => (k w).toOrbitalInputs))
    (g : T.Test) (u : U.Test)
    (hg : Continuous (g (fun w => (r w).1)).val)
    (hu : ∀ y, (u (fun w => (p w).1)).val y =
      Parabolic.jointConstant (C := U) (A := T) (j := fun w => (p w).1)
        (l := fun w => (r w).1) (fun w => (L w).chart) g y)

include hg hu in
theorem joint_value (s : ↥(InfiniteData.representatives h p)) :
    InfiniteData.weight p * a.classical (fun w => ⟨(p w).1,s.val w⟩) u =
      InfiniteData.weight r * c.classical (fun w => ⟨(r w).1,(jointClasses L s).val w⟩) g := by
  let t := coordinates h p s
  let y : U.Index := fun w => ⟨(p w).1,s.val w⟩
  let z' : T.Index := fun w => ⟨(r w).1,(L w).lift (t w)⟩
  have he : InfiniteData.Conjugate (A := T)
      (fun w => ⟨(r w).1,(jointClasses L s).val w⟩) z' :=
    fun w => ⟨_,rfl,(L w).align.choose_spec (t w)⟩
  have eq := Parabolic.joint_classical a c y z' (fun w => (L w).chart)
    (fun w => (L w).common (t w)) (fun w => (L w).jacobian (t w)) g u hg hu
  change InfiniteData.weight p * a.classical y u = _
  rw [eq,c.classical_conj he,← mul_assoc]
  apply congrArg (· * _)
  unfold InfiniteData.weight
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun w _ => (L w).scale (t w)

include hg hu in
theorem joint_stable : InfiniteData.stable h a p u = InfiniteData.stable k c r g := by
  simp only [InfiniteData.stable,InfiniteData.stableClassical,LinearMap.smul_apply,smul_eq_mul,
    LinearMap.sum_apply,Finset.mul_sum]
  rw [← Finset.sum_attach,← Finset.sum_attach (s := InfiniteData.representatives k r)]
  exact Fintype.sum_equiv (jointClasses L) _ _ (joint_value L a c g u hg hu)

end Joint
end TargetLevi
end Langlands.Stabilization.Geometric.RegularOrbit
