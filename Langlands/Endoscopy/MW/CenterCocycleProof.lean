import Langlands.Endoscopy.MW.CenterCocycle
import Langlands.Endoscopy.MW.CenterEvaluationProof
import Mathlib.Tactic.Group

/-! # Descent of central coboundaries and normalization in the matrix L-group -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Parameter Generic Data

universe u
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}
  {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]
  {M : DualSubgroup L} {S : StandardLevi H Γ}

namespace LeviCenterChart

section Algebra
variable {G : Type*} [Group G]

private def diff (t x : G) := t * (x * t⁻¹ * x⁻¹)

private theorem diff_cancel {t v x : G} (h : x * v = v * x) :
    diff (t * v⁻¹) x = diff t x := by
  unfold diff
  rw [mul_inv_rev, inv_inv, ← mul_assoc x v, h]
  group

private theorem translate {s x a t : G} (h : s * x * s⁻¹ = a * x)
    (hc : t * a = a * t) :
    (t * s) * x * (t * s)⁻¹ * x⁻¹ = a * diff t x := by
  calc
    _ = t * (s * x * s⁻¹) * t⁻¹ * x⁻¹ := by group
    _ = a * diff t x := by
      rw [h, ← mul_assoc t a, hc]
      unfold diff
      group

private theorem remove_diff {s x a t : G} (h : s * x * s⁻¹ = a * diff t x * x)
    (hc : t * a = a * t) :
    (t⁻¹ * s) * x * (t⁻¹ * s)⁻¹ = a * x := by
  calc
    _ = t⁻¹ * (s * x * s⁻¹) * t := by group
    _ = a * x := by
      rw [h]
      unfold diff
      rw [← mul_assoc a t, ← hc]
      group

end Algebra

/-- The action on the ambient center only depends on the Weil coordinate. -/
theorem same_conj {x y : ComplexGL L.n × W} (hx : x ∈ L.group) (hy : y ∈ L.group)
    (h : y.2 = x.2) {z : ComplexGL L.n} (hz : z ∈ center L.toMatrixLGroup) :
    x.1 * z * x.1⁻¹ = y.1 * z * y.1⁻¹ := by
  have hm : y.1⁻¹ * x.1 ∈ L.dual := by
    change (y.1⁻¹ * x.1, (1 : W)) ∈ L.group
    have hg := L.group.mul_mem (L.group.inv_mem hy) hx
    change (y.1⁻¹ * x.1, y.2⁻¹ * x.2) ∈ L.group at hg
    rwa [h, inv_mul_cancel] at hg
  have hc := Subgroup.mem_centralizer_iff.mp hz.2 _ hm
  calc
    _ = y.1 * (y.1⁻¹ * x.1 * z) * x.1⁻¹ := by group
    _ = _ := by rw [hc]; group

variable (c : LeviCenterChart M S)
include c

theorem center_le : center L.toMatrixLGroup ≤ center M.model.toMatrixLGroup := by
  rw [← c.ambient, ← c.levi]
  exact Subgroup.map_mono (show dualCentre H ≤ S.center from fun _ h i _ => h i)

private theorem map_diff {t : DualTorus H} (ht : t ∈ S.center)
    {x : ComplexGL L.n × W} (hx : x ∈ M.group) :
    c.torus (t / dualAction H (S.ρ (c.quotient x.2)).val t) = diff (c.torus t) x.1 := by
  rw [map_div c.torus, c.action x hx t ht, div_eq_mul_inv]
  unfold diff
  group

private theorem ambient_diff {t : ComplexGL L.n} (ht : t ∈ center L.toMatrixLGroup)
    {x : ComplexGL L.n × W} (hx : x ∈ M.group) :
    diff t x.1 ∈ center L.toMatrixLGroup := by
  rw [← c.ambient] at ht ⊢
  obtain ⟨z, hz, rfl⟩ := ht
  exact ⟨_, (dualCentre H).div_mem hz
    ((dualAction_mem_dualCentre_iff H (S.ρ (c.quotient x.2)).val z).mpr hz),
    c.map_diff (fun i _ => hz i) hx⟩

private theorem fixed_mem {u : DualTorus H} (hu : u ∈ S.fixed) :
    c.torus u ∈ M.fixedCenter := by
  constructor
  · rw [← c.levi]
    exact ⟨u, hu.1, rfl⟩
  · apply Subgroup.mem_centralizer_iff.mpr
    rintro _ ⟨x, hx, rfl⟩
    have e := c.action x hx u hu.1
    rw [hu.2] at e
    exact mul_inv_eq_iff_eq_mul.mp e.symm

/-- It suffices to test the coboundary on any subgroup over the whole Weil group. -/
private theorem descent [Finite Γ] {C : Subgroup (ComplexGL L.n × W)}
    (hC : C ≤ M.group) (onto : ∀ w : W, ∃ x ∈ C, x.2 = w)
    {t : ComplexGL L.n} (ht : t ∈ center M.model.toMatrixLGroup) :
    (∀ x ∈ C, diff t x.1 ∈ center L.toMatrixLGroup) ↔
      ∃ v ∈ M.fixedCenter, t * v⁻¹ ∈ center L.toMatrixLGroup := by
  constructor
  · intro hd
    rw [← c.levi] at ht
    obtain ⟨z, hz, rfl⟩ := ht
    have h (γ : Γ) : z / dualAction H (S.ρ γ).val z ∈ dualCentre H := by
      obtain ⟨w, rfl⟩ := c.surjective γ
      obtain ⟨x, hx, rfl⟩ := onto w
      have hm := hd x hx
      rw [← c.ambient, ← c.map_diff hz (hC hx)] at hm
      obtain ⟨u, hu, he⟩ := hm
      exact c.injective he ▸ hu
    obtain ⟨u, hu, he⟩ := (S.descent z hz).mp h
    refine ⟨c.torus u, c.fixed_mem hu, ?_⟩
    rw [← c.ambient]
    exact ⟨_, he, by rw [map_div c.torus, div_eq_mul_inv]⟩
  · rintro ⟨v, hv, h⟩ x hx
    have hc := Subgroup.mem_centralizer_iff.mp hv.2 x.1 ⟨x, hC hx, rfl⟩
    rw [← diff_cancel hc]
    exact c.ambient_diff h (hC hx)

theorem isCocycle_iff [TopologicalSpace W] (a : W → ComplexGL L.n) :
    IsCocycle L.toMatrixLGroup a ↔ IsCocycle M.model.toMatrixLGroup a ∧
      ∀ w, a w ∈ center L.toMatrixLGroup := by
  constructor
  · intro h
    exact ⟨⟨h.1, fun w => c.center_le (h.2.1 w),
      fun x hx => h.2.2 x (M.le hx)⟩, h.2.1⟩
  · rintro ⟨h, ha⟩
    refine ⟨h.1, ha, fun x hx w => ?_⟩
    obtain ⟨y, hy, he⟩ := c.onto x.2
    rw [same_conj (L := L) hx (M.le hy) he (ha w), ← he]
    exact h.2.2 y hy w

theorem cohomologous_iff [Finite Γ] (a b : W → ComplexGL L.n)
    (ha : ∀ w, a w ∈ center L.toMatrixLGroup) (hb : ∀ w, b w ∈ center L.toMatrixLGroup) :
    Cohomologous L.toMatrixLGroup a b ↔ Cohomologous M.model.toMatrixLGroup a b := by
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t, c.center_le ht, fun x hx => he x (M.le hx)⟩
  · rintro ⟨t, ht, he⟩
    have hd (x) (hx : x ∈ M.group) : diff t x.1 ∈ center L.toMatrixLGroup := by
      have h := (center L.toMatrixLGroup).mul_mem
        ((center L.toMatrixLGroup).inv_mem (ha x.2)) (hb x.2)
      rw [he x hx, inv_mul_cancel_left] at h
      exact h
    obtain ⟨v, hv, htv⟩ := (c.descent le_rfl c.onto ht).mp hd
    refine ⟨_, htv, fun x hx => ?_⟩
    obtain ⟨y, hy, e⟩ := c.onto x.2
    rw [same_conj (L := L) hx (M.le hy) e ((center L.toMatrixLGroup).inv_mem htv), ← e]
    have hc := Subgroup.mem_centralizer_iff.mp hv.2 y.1 ⟨y, hy, rfl⟩
    change b y.2 = a y.2 * diff (t * v⁻¹) y.1
    rw [diff_cancel hc]
    exact he y hy

theorem normalize [Finite Γ] [TopologicalSpace W] (a : W → ComplexGL L.n)
    (ha : IsCocycle L.toMatrixLGroup a) (D : EndoscopicDatum M.model a) :
    ∃ z ∈ center M.model.toMatrixLGroup,
      (∀ x ∈ D.group, (z * D.s) * x.1 * (z * D.s)⁻¹ = a x.2 * x.1) ∧
      ∀ t ∈ center M.model.toMatrixLGroup,
        (∀ x ∈ D.group, (t * (z * D.s)) * x.1 * (t * (z * D.s))⁻¹ * x.1⁻¹ ∈
          center L.toMatrixLGroup) ↔
        ∃ v ∈ M.fixedCenter, t * v⁻¹ ∈ center L.toMatrixLGroup := by
  obtain ⟨u, hu, he⟩ := D.cohomologous
  have hc (w) (t) (ht : t ∈ center M.model.toMatrixLGroup) : t * a w = a w * t :=
    Subgroup.mem_centralizer_iff.mp (ha.2.1 w).2 _ (M.le ht.1)
  have hz (x) (hx : x ∈ D.group) :
      (u⁻¹ * D.s) * x.1 * (u⁻¹ * D.s)⁻¹ = a x.2 * x.1 := by
    have h : D.s * x.1 * D.s⁻¹ = D.cocycle x.2 * x.1 := congrArg Prod.fst (D.conj x hx)
    rw [he x (D.le hx)] at h
    exact remove_diff h (hc _ _ hu)
  refine ⟨u⁻¹, (center _).inv_mem hu, hz, ?_⟩
  intro t ht
  obtain ⟨s, _, hs⟩ := D.split
  rw [← c.descent D.le (fun w => ⟨s w, hs w⟩) ht]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  rw [translate (hz x hx) (hc x.2 t ht)]
  exact (center L.toMatrixLGroup).mul_mem_cancel_left (ha.2.1 x.2)

end LeviCenterChart

theorem centerCocycle : CenterCocycleStatement.{u} := by
  intro W _ _ L M H Γ _ _ S c
  exact ⟨c.isCocycle_iff, c.cohomologous_iff, c.normalize⟩

end Langlands.Endoscopy.MW
