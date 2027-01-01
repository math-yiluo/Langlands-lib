import Langlands.Stabilization.Descent.LevelComparison

/-! # Transport of the level tests on classes of pairs -/

noncomputable section

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableParameters

universe u

namespace LevelChart

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
  {C B : Coordinates (Geometric.AtPlace F (.inr v))} (L : LevelChart v C)

private theorem representative_iff (T : Pair C → Prop)
    (h : ∀ a b, Related a b → (T a ↔ T b)) (p : Pair C) :
    (∃ q : Pair C, q.classOf = p.classOf ∧ T q) ↔ T p := by
  refine ⟨?_, fun hp => ⟨p, rfl, hp⟩⟩
  rintro ⟨q, e, hq⟩
  let test : Stab C → Prop := Quot.lift T fun a b h' => propext (h a b h')
  have he : T q = T p := congrArg test e
  exact he ▸ hq

theorem integral_iff (p : Pair C) : L.Integral p.classOf ↔ p.mu ∈ L.orbit := by
  apply representative_iff (fun q => q.mu ∈ L.orbit) _ p
  rintro a b ⟨w, hw, _⟩
  rw [← hw]
  exact (L.invariant w a.mu).symm

private theorem conjugate_iff (m : C.Mu) (w t : C.W) :
    w * t * w⁻¹ ∈ C.central (C.act w m) ↔ t ∈ C.central m := by
  refine ⟨fun h => ?_, C.conjugate m w t⟩
  have h' := C.conjugate _ w⁻¹ _ h
  rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply,
    inv_inv, ← mul_assoc, inv_mul_cancel_left, mul_assoc, inv_mul_cancel, mul_one] at h'
  exact h'

include L in
theorem inertial_iff (p : Pair C) : Inertial v p.classOf ↔
    ∀ σ ∈ Endoscopy.Global.inertia v, p.omega σ ∈ C.central p.mu := by
  apply representative_iff (fun q => ∀ σ ∈ Endoscopy.Global.inertia v,
    q.omega σ ∈ C.central q.mu) _ p
  rintro a b ⟨w, hw, h⟩
  refine forall_congr' fun σ => forall_congr' fun hσ => ?_
  obtain ⟨t, ht, he⟩ := h σ
  rw [he, L.unramified σ hσ, MulAut.one_apply, Subgroup.mul_mem_cancel_left _ ht, ← hw]
  exact (conjugate_iff _ _ _).symm

include L in
theorem inertial_iff_one (p : Pair C) (H : Subgroup C.W) (hd : Disjoint H (C.central p.mu))
    (hH : ∀ σ ∈ Endoscopy.Global.inertia v, p.omega σ ∈ H) :
    Inertial v p.classOf ↔ ∀ σ ∈ Endoscopy.Global.inertia v, p.omega σ = 1 := by
  rw [L.inertial_iff]
  constructor
  · exact fun h σ hσ => Subgroup.disjoint_def.mp hd (hH σ hσ) (h σ hσ)
  · intro h σ hσ
    rw [h σ hσ]
    exact Subgroup.one_mem _

variable {L} {M : LevelChart v B} {f : Change C B}

theorem Compatible.tests (h : L.Compatible M f) (x : Stab C) :
    (L.Integral x ↔ M.Integral (f.onStab x)) ∧ (Inertial v x → Inertial v (f.onStab x)) := by
  refine Quot.inductionOn x ?_
  intro p
  change (L.Integral p.classOf ↔ M.Integral (f.onPair p).classOf) ∧
    (Inertial v p.classOf → Inertial v (f.onPair p).classOf)
  rw [L.integral_iff, M.integral_iff, L.inertial_iff, M.inertial_iff]
  constructor
  · rw [← h.2.1]
    refine ⟨fun hp => ⟨p.mu, hp, rfl⟩, ?_⟩
    rintro ⟨m, hm, he⟩
    exact (show m = p.mu from h.1.2.1 he) ▸ hm
  · intro hp σ hσ
    change f.weyl (p.omega (f.restrict σ)) * f.shift σ ∈ B.central (f.torus p.mu)
    rw [h.1.1, MonoidHom.id_apply, h.2.2 σ hσ, mul_one]
    exact f.central _ _ (hp σ hσ)

end LevelChart

namespace System.Parameters

theorem levelComparison : LevelComparisonStatement.{u} := by
  constructor
  · intro F _ _ v C L
    exact ⟨fun p => ⟨L.integral_iff p, L.inertial_iff p, L.inertial_iff_one p⟩,
      fun _ _ _ h => h.tests⟩
  · intro F _ _ V S P R E i j y hg hy
    apply (E.criterion i _ hg).mpr
    intro v h
    rw [E.localize i j v h y]
    have hp := (E.criterion (S.child i j).val y hy.1).mp hy v h
    obtain ⟨ht, hi⟩ := (E.compatible i j v h).tests (((R (S.child i j).val).restriction v).onStab y)
    exact ⟨ht.mp hp.1, hi hp.2⟩

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients
