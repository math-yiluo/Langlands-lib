import Langlands.Stabilization.Local.CentralRestriction

/-! # Constructing the two-term cocycle in endoscopic matrix coordinates -/

namespace Langlands.Stabilization.Local.MatrixParameter

open Endoscopy Endoscopy.Nonstandard Endoscopy.Data Endoscopy.Parameter
open DualTwist TwistedTerms WeilLocalization PairFiniteness

universe u v i x y

variable {W Γ : Type*} [Group W] [TopologicalSpace W] [Group Γ]
  {D : BasedDatum} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {q : W →* Γ} {L : TwistedMatrixLGroup W}
  {b : W → ComplexGL L.n} {R : Frame D θ σ q L} {N : EndoscopicDatum L b}
  {k : ComplexGL L.n} (C : Coordinates R N k) (H : Compatible R)

private theorem map_inv_torus {G : Type*} [Group G] (p : DualTorus D →* G) (t : DualTorus D) :
    p t⁻¹ = (p t)⁻¹ := map_inv p t

include H in
private theorem mul_lift (w v : W) (t u : DualTorus D) (ht : project D θ t = C.f w)
    (hu : project D θ u = C.f v) :
    C.f (w * v) = project D θ t * project D θ (dualAction D (σ (q w)) u) := by
  obtain ⟨a, ha, hd⟩ := H.defect w v
  let r := a⁻¹ * dualAction D (σ (q w)) u * t
  have he : R.lift w * (R.e u)⁻¹ = (R.e (dualAction D (σ (q w)) u))⁻¹ * R.lift w := by
    have h := R.action w u⁻¹
    rw [map_inv_torus, show dualAction D (σ (q w)) u⁻¹ =
      (dualAction D (σ (q w)) u)⁻¹ from map_inv (dualAction D (σ (q w))) u, map_inv_torus] at h
    exact h
  have hr : project D θ r = C.f (w * v) := by
    apply (C.fibre _ _).mp
    have h := N.group.mul_mem ((C.fibre w t).mpr ht) ((C.fibre v u).mpr hu)
    have e : (R.e t)⁻¹ * R.lift w * ((R.e u)⁻¹ * R.lift v) =
        (R.e r)⁻¹ * R.lift (w * v) := by
      unfold r
      rw [mul_assoc (R.e t)⁻¹, ← mul_assoc (R.lift w), he,
        mul_assoc (R.e (dualAction D (σ (q w)) u))⁻¹, hd, map_mul, map_mul, map_inv_torus]
      group
    rw [← e]
    convert h using 2
    rw [Prod.fst_mul]
    group
  have hp : project D θ a = 1 := (QuotientGroup.eq_one_iff _).mpr ha
  rw [← hr]
  unfold r
  rw [map_mul, map_mul, map_inv_torus, hp, inv_one, one_mul, mul_comm]

private theorem transported_conj (w : W) (t : DualTorus D) (ht : project D θ t = C.f w) :
    R.e C.s * L.twist * ((R.e t)⁻¹ * R.lift w) =
      N.cocycle w * ((R.e t)⁻¹ * R.lift w) * (R.e C.s * L.twist) := by
  let r := (R.e t)⁻¹ * R.lift w
  have h := congrArg Prod.fst (N.conj _ ((C.fibre w t).mpr ht))
  change N.s * (k⁻¹ * r * k) * N.s⁻¹ = N.cocycle w * (k⁻¹ * r * k) at h
  have hc := Subgroup.mem_centralizer_iff.mp (N.isCocycle.2.1 w).2 k C.dual
  rw [← C.element]
  calc
    _ = k * (N.s * (k⁻¹ * r * k) * N.s⁻¹) * N.s * k⁻¹ := by unfold r; group
    _ = k * N.cocycle w * (k⁻¹ * r * k) * N.s * k⁻¹ := by rw [h, mul_assoc k (N.cocycle w)]
    _ = _ := by rw [hc]; unfold r; group

include H in
private theorem torus_relation (w : W) (t : DualTorus D) (ht : project D θ t = C.f w) :
    R.e (C.s * difference D θ t) = N.cocycle w * R.e (dualAction D (σ (q w)) C.s) := by
  have he := transported_conj C w t ht
  have hτ : L.twist * (R.e t)⁻¹ = (R.e (dualAction D θ.val t))⁻¹ * L.twist := by
    have h := R.twist t⁻¹
    rw [map_inv_torus, show dualAction D θ.val t⁻¹ = (dualAction D θ.val t)⁻¹ from
      map_inv (dualAction D θ.val) t, map_inv_torus] at h
    exact h
  have hc := Subgroup.mem_centralizer_iff.mp (N.isCocycle.2.1 w).2 (R.e t) (R.dual t)
  have hd : R.e (difference D θ t) = R.e t * (R.e (dualAction D θ.val t))⁻¹ :=
    (map_div R.e t (dualAction D θ.val t)).trans (div_eq_mul_inv _ _)
  apply mul_right_cancel (b := L.twist * R.lift w)
  calc
    _ = R.e t * (R.e C.s * L.twist * ((R.e t)⁻¹ * R.lift w)) := by
      rw [map_mul, hd, mul_assoc (R.e C.s) L.twist, ← mul_assoc L.twist, hτ,
        ← mul_assoc (R.e C.s) (R.e t), ← map_mul, mul_comm C.s, map_mul]
      group
    _ = R.e t * N.cocycle w * ((R.e t)⁻¹ * R.lift w) * (R.e C.s * L.twist) := by
      rw [he]; group
    _ = N.cocycle w * (R.lift w * R.e C.s) * L.twist := by rw [hc]; group
    _ = _ := by rw [R.action, mul_assoc _ (R.e _ * _), mul_assoc (R.e _), H.commute]; group

include H in
private theorem twist_on_kernel (w : q.ker) : N.cocycle w = b w := by
  obtain ⟨z, hz, he⟩ := N.cohomologous
  obtain ⟨s, _, rfl⟩ := H.centre z hz
  have hc := R.action w s
  rw [MonoidHom.mem_ker.mp w.property, map_one, map_one, MulAut.one_apply] at hc
  have h := he _ (R.mem w)
  change N.cocycle w = b w * (R.e s * (R.lift w * (R.e s)⁻¹ * (R.lift w)⁻¹)) at h
  rw [h, ← mul_assoc (R.e s), ← mul_assoc (R.e s), ← hc]
  group

theorem parameter : Statement.{u,v,i,x,y} := by
  intro W _ _ Γ _ D θ σ hσ q L b R hθ H N k C
  let p := QuotientGroup.mk' (dualCentre D)
  have law (w v : W) : C.f (w * v) = C.f w * (terms D θ σ hσ).first (q w) (C.f v) := by
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (neutral D θ) (C.f w)
    obtain ⟨u, hu⟩ := QuotientGroup.mk'_surjective (neutral D θ) (C.f v)
    rw [mul_lift C H w v t u ht hu, ← ht, ← hu]
    rfl
  have compat (w : W) :
      (terms D θ σ hσ).second (q w) (p C.s) = p C.s * (terms D θ σ hσ).d (C.f w) := by
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (neutral D θ) (C.f w)
    have he := torus_relation C H w t ht
    obtain ⟨z, hz, hze⟩ := H.centre _ (N.isCocycle.2.1 w)
    rw [← hze, ← map_mul] at he
    have hp := congrArg p (R.injective he)
    have hz' : p z = 1 := (QuotientGroup.eq_one_iff _).mpr hz
    rw [map_mul, map_mul, hz', one_mul] at hp
    rw [← ht]
    exact hp.symm
  let z : Cocycle (terms D θ σ hσ) q := ⟨C.f, C.continuous, law, p C.s, compat⟩
  refine ⟨z, rfl, rfl, ⟨C.dual, ?_, fun w t ht => (C.fibre w t).mpr ht⟩, ?_⟩
  · intro s hs
    have hc : C.s / s ∈ dualCentre D := QuotientGroup.eq_iff_div_mem.mp hs.symm
    refine ⟨_, R.central _ hc, ?_⟩
    have hd : R.e (C.s / s) = R.e C.s / R.e s := map_div R.e C.s s
    rw [C.element, hd, ← mul_assoc, div_mul_cancel]
  · intro w
    obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (neutral D θ) (C.f w)
    have he := torus_relation C H w t ht
    rw [MonoidHom.mem_ker.mp w.property, map_one, map_one, MulAut.one_apply,
      mul_comm C.s, map_mul] at he
    have hd := mul_right_cancel he
    have hc : difference D θ t ∈ dualCentre D := by
      obtain ⟨a, ha, he'⟩ := H.centre _ (N.isCocycle.2.1 w)
      rw [R.injective (hd.trans he'.symm)]
      exact ha
    change C.f w ∈ U D θ ∧ R.e (reduced D θ (C.f w)) = b w
    rw [← ht]
    exact ⟨central_representative D θ hθ t hc, hd.trans (twist_on_kernel (N := N) H w)⟩

end Langlands.Stabilization.Local.MatrixParameter
