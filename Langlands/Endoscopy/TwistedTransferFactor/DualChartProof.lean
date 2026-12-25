import Langlands.Endoscopy.TwistedTransferFactor.DualChart

/-! # The two orbit sums and their evaluations -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme SimultaneousTransfer Parameter Generic Data

universe u v

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H} (N : NormChart α θ)

private theorem sum_fixed {M : Type*} [AddCommGroup M] (f : N.P.rootIndex → M)
    (e : M ≃+ M) (he : ∀ j, e (f j) = f (N.a.indexEquiv j)) (i : N.P.rootIndex) :
    e (∑ j ∈ twistOrbit N i, f j) = ∑ j ∈ twistOrbit N i, f j := by
  have mem (j : N.P.rootIndex) : j ∈ twistOrbit N i ↔ Equiv.Perm.SameCycle N.a.indexEquiv i j :=
    Set.Finite.mem_toFinset _
  rw [map_sum]
  refine Finset.sum_bij' (fun j _ => N.a.indexEquiv j) (fun j _ => N.a.indexEquiv.symm j)
    (fun j hj => (mem _).mpr ((mem j).mp hj).apply_right) ?_ (fun _ _ => Equiv.symm_apply_apply _ _)
    (fun _ _ => Equiv.apply_symm_apply _ _) (fun j _ => he j)
  intro j hj
  exact (mem _).mpr (Equiv.Perm.sameCycle_symm_apply_right.mpr ((mem j).mp hj))

theorem orbitRoot_fixed (i : N.P.rootIndex) :
    characterLattice.congr N.a.torusIso (orbitRoot N i) = orbitRoot N i :=
  sum_fixed N N.P.rootDatum.root _ N.a.root_eq i

theorem orbitCoroot_fixed (i : N.P.rootIndex) :
    cocharacterLattice.congr N.a.torusIso (orbitCoroot N i) = orbitCoroot N i :=
  sum_fixed N N.P.rootDatum.coroot _ N.a.coroot_eq i

theorem rootNorm_eq {t t' : rationalPoints N.P.torus.toGrp} (ht : N.ξPoints t = N.ξPoints t')
    (i : N.P.rootIndex) : rootNorm N t i = rootNorm N t' i := by
  let r := orbitRoot N i
  have hr : N.a.torusIso.hom ≫ r = r := by
    have h : N.a.torusIso.inv ≫ r = r := orbitRoot_fixed N i
    calc
      N.a.torusIso.hom ≫ r = N.a.torusIso.hom ≫ N.a.torusIso.inv ≫ r := by rw [h]
      _ = r := by simp
  let f := rationalPoints.map (CommGroupScheme.groupHom r)
  have key (s : rationalPoints N.P.torus.toGrp) :
      f (rationalPoints.map (CommGroupScheme.groupHom N.a.torusIso.hom) s) = f s := by
    change (s ≫ _) ≫ _ = s ≫ _
    rw [Category.assoc]
    exact congrArg (fun χ : characterLattice N.P.torus =>
      s ≫ (CommGroupScheme.groupHom χ).hom.hom) hr
  have h : N.ξPoints (t * t'⁻¹) = 1 := by rw [map_mul, map_inv, ht, mul_inv_cancel]
  obtain ⟨s, hs⟩ := (N.kernel _).mp h
  have he : f t = f t' := by
    apply mul_inv_eq_one.mp
    rw [← map_inv, ← map_mul, hs, map_mul, map_inv, key, mul_inv_cancel]
  unfold rootNorm
  rw [show rationalPoints.map (CommGroupScheme.groupHom (orbitRoot N i)) t = _ from he]

variable {N} {W : Type v} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {a : W → ComplexGL L.n} {D : EndoscopicDatum L a} (C : DualChart N D)

theorem DualChart.fixed (u : DualPoints N.Q.torus) :
    D.s * C.jH u = C.jH u * D.s ∧
    dualTwist L (C.jG (pullDual N.ξ u)) = C.jG (pullDual N.ξ u) := by
  obtain ⟨_, _, h⟩ := C.splitH
  have hu : C.jH u ∈ connectedComponentIn {g | g ∈ L.dual ∧ D.s * g = g * D.s} 1 := by
    rw [← D.dual_eq]
    exact h.torus_mem u
  have hc := (connectedComponentIn_subset _ _ hu).2
  refine ⟨hc, ?_⟩
  let t := pullDual N.ξ u
  have h₁ : C.jG C.s * L.twist * C.jG t = C.jG t * (C.jG C.s * L.twist) := by
    rw [← C.coordinate, show C.jG t = _ from (C.compatible u).symm]
    simp only [mul_assoc, inv_mul_cancel_left, ← mul_assoc D.s (C.jH u), hc]
  have h₂ : C.jG t * C.jG C.s = C.jG C.s * C.jG t := by
    rw [← map_mul, mul_comm t C.s, map_mul]
  change L.twist * C.jG t * L.twist⁻¹ = C.jG t
  rw [mul_inv_eq_iff_eq_mul]
  apply mul_left_cancel (a := C.jG C.s)
  rw [← mul_assoc, h₁, ← mul_assoc, h₂, mul_assoc]

theorem DualChart.corootNorm_eq (v s' : DualPoints N.P.torus)
    (h : C.jG v * (C.g * D.s * C.g⁻¹) * (C.jG v)⁻¹ = C.jG s' * L.twist)
    (i : N.P.rootIndex) : corootNorm N C.s i = corootNorm N s' i := by
  obtain ⟨_, _, hs⟩ := C.splitG
  have hc : v * C.s * (pullDual N.a.torusIso.hom v)⁻¹ = s' := by
    apply hs.injective
    rw [map_mul, map_mul, map_inv C.jG (pullDual N.a.torusIso.hom v), ← C.twist, dualTwist]
    rw [C.coordinate] at h
    apply mul_right_cancel (b := L.twist)
    rw [← h]
    group
  have hv : corootNorm N (pullDual N.a.torusIso.hom v) i = corootNorm N v i :=
    congrArg (fun y => v (Multiplicative.ofAdd y)) (orbitCoroot_fixed N i)
  rw [← hc]
  change _ = corootNorm N v i * corootNorm N C.s i * (corootNorm N (pullDual N.a.torusIso.hom v) i)⁻¹
  rw [hv, mul_comm, inv_mul_eq_div, mul_comm (corootNorm N v i), mul_div_cancel_right]

theorem dualChart : DualChartStatement.{u,v} := by
  intro K _ G H _ _ α θ N
  refine ⟨fun i => ⟨orbitRoot_fixed N i, orbitCoroot_fixed N i⟩, fun _ _ => rootNorm_eq N, ?_⟩
  intro W _ _ L a D C
  exact ⟨C.fixed, C.corootNorm_eq⟩

end Langlands.Endoscopy.TwistedTransferFactor
