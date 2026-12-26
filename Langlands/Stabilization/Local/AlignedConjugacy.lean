import Langlands.Stabilization.Local.PairFiniteness
import Langlands.Endoscopy.Data.Out

/-! # Conjugacy from a common two-term class -/

namespace Langlands.Stabilization.Local.PairFiniteness

open Endoscopy Endoscopy.Nonstandard Endoscopy.Data Endoscopy.Parameter
open DualTwist TwistedTerms WeilLocalization
open scoped Pointwise

variable {W Γ : Type*} [Group W] [TopologicalSpace W] [Group Γ]
  {D : BasedDatum} {θ : basedAutomorphisms D.datum D.base}
  {σ : Γ →* D.datum.Aut} {hσ : ∀ g, Commute (σ g) θ.val}
  {q : W →* Γ} {L : TwistedMatrixLGroup W} {b : W → ComplexGL L.n}
  {R : Frame D θ σ q L} {N M : EndoscopicDatum L b} {k l : ComplexGL L.n}
  {x y : Cocycle (terms D θ σ hσ) q}

private theorem move_dual {a : ComplexGL L.n} (ha : a ∈ L.dual)
    (hs : ∃ z ∈ center L.toMatrixLGroup, a * N.s * a⁻¹ = z * M.s)
    {u : ComplexGL L.n} (hu : u ∈ N.dual) : a * u * a⁻¹ ∈ M.dual := by
  obtain ⟨z, hz, hs⟩ := hs
  let f := fun v : ComplexGL L.n => a * v * a⁻¹
  let C := {v | v ∈ L.dual ∧ N.s * v = v * N.s}
  have hc : Continuous f := (continuous_const.mul continuous_id).mul continuous_const
  have him : f '' connectedComponentIn C 1 ⊆
      connectedComponentIn {v | v ∈ L.dual ∧ M.s * v = v * M.s} 1 := by
    apply (isPreconnected_connectedComponentIn.image f hc.continuousOn).subset_connectedComponentIn
    · exact ⟨1, mem_connectedComponentIn (show (1 : ComplexGL L.n) ∈ C from
        ⟨L.dual.one_mem, by simp⟩), by simp [f]⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hv, he⟩ := connectedComponentIn_subset C 1 hv
      have hfv : f v ∈ L.dual := L.dual.mul_mem (L.dual.mul_mem ha hv) (L.dual.inv_mem ha)
      have hzv := Subgroup.mem_centralizer_iff.mp hz.2 (f v) hfv
      refine ⟨hfv, mul_left_cancel (a := z) ?_⟩
      calc
        z * (M.s * f v) = (a * N.s * a⁻¹) * f v := by rw [hs, mul_assoc]
        _ = a * (N.s * v) * a⁻¹ := by unfold f; group
        _ = f v * (a * N.s * a⁻¹) := by rw [he]; unfold f; group
        _ = z * (f v * M.s) := by rw [hs, ← mul_assoc, hzv, mul_assoc]
  exact M.mem_dual_iff.mpr (him ⟨u, N.mem_dual_iff.mp hu, rfl⟩)

private theorem element_conj (hx : Aligned R N k x) (hy : Aligned R M l x) :
    ∃ z ∈ center L.toMatrixLGroup, (l⁻¹ * k) * N.s * (l⁻¹ * k)⁻¹ = z * M.s := by
  obtain ⟨s, hs⟩ := QuotientGroup.mk'_surjective (dualCentre D) x.b
  obtain ⟨z, hz, hz'⟩ := hx.element s hs
  obtain ⟨t, ht, ht'⟩ := hy.element s hs
  have hzt := (center L.toMatrixLGroup).mul_mem hz ((center L.toMatrixLGroup).inv_mem ht)
  have hc := Subgroup.mem_centralizer_iff.mp hzt.2 l⁻¹ (L.dual.inv_mem hy.dual)
  refine ⟨_, hzt, ?_⟩
  calc
    _ = l⁻¹ * (k * N.s * k⁻¹) * l := by group
    _ = l⁻¹ * (z * t⁻¹) * (l * M.s * l⁻¹) * l := by rw [hz', ht']; group
    _ = _ := by rw [hc]; group

private theorem move_group (hx : Aligned R N k x) (hy : Aligned R M l x)
    {u : ComplexGL L.n} {w : W} (hu : (u, w) ∈ N.group) :
    ((l⁻¹ * k) * u * (l⁻¹ * k)⁻¹, w) ∈ M.group := by
  obtain ⟨t, ht⟩ := QuotientGroup.mk'_surjective (neutral D θ) (x.f w)
  let v := (R.e t)⁻¹ * R.lift w
  have h : u * (k⁻¹ * v * k)⁻¹ ∈ N.dual := by
    have he := N.group.mul_mem hu (N.group.inv_mem (hx.lifts w t ht))
    change (u * (k⁻¹ * v * k)⁻¹, w * w⁻¹) ∈ N.group at he
    rw [mul_inv_cancel] at he
    exact he
  have hh := move_dual (L.dual.mul_mem (L.dual.inv_mem hy.dual) hx.dual) (element_conj hx hy) h
  have eq := M.group.mul_mem (show (_, (1 : W)) ∈ M.group from hh) (hy.lifts w t ht)
  change ((l⁻¹ * k) * (u * (k⁻¹ * v * k)⁻¹) * (l⁻¹ * k)⁻¹ * (l⁻¹ * v * l), 1 * w) ∈ M.group at eq
  rw [one_mul, show (l⁻¹ * k) * (u * (k⁻¹ * v * k)⁻¹) * (l⁻¹ * k)⁻¹ * (l⁻¹ * v * l) =
    (l⁻¹ * k) * u * (l⁻¹ * k)⁻¹ by group] at eq
  exact eq

private theorem same_cocycle (hx : Aligned R N k x) (hy : Aligned R M l x) :
    N.IsEquivalence M (l⁻¹ * k) := by
  refine ⟨L.dual.mul_mem (L.dual.inv_mem hy.dual) hx.dual, ?_, element_conj hx hy⟩
  apply Subgroup.ext
  rintro ⟨u, w⟩
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, ← map_inv,
    ConjAct.toConjAct_smul]
  change ((l⁻¹ * k)⁻¹ * u * (l⁻¹ * k)⁻¹⁻¹, 1 * w * 1⁻¹) ∈ N.group ↔ (u, w) ∈ M.group
  rw [one_mul, inv_one, mul_one, show (l⁻¹ * k)⁻¹ = k⁻¹ * l by group]
  refine ⟨fun hu => ?_, move_group hy hx⟩
  have h := move_group hx hy hu
  rwa [show (l⁻¹ * k) * (k⁻¹ * l * u * (k⁻¹ * l)⁻¹) * (l⁻¹ * k)⁻¹ = u by group] at h

private theorem map_triple {G : Type*} [Group G] (p : DualTorus D →* G)
    (a s b : DualTorus D) : p (a⁻¹ * s * b) = (p a)⁻¹ * p s * p b := by
  have hi : p a⁻¹ = (p a)⁻¹ := map_inv p a
  rw [map_mul, map_mul, hi]

private theorem cancel_triple {G : Type*} [CommGroup G] (a s b : G) :
    a⁻¹ * (s * (a / b)) * b = s := by
  rw [div_eq_mul_inv, ← mul_assoc s, mul_assoc a⁻¹, mul_assoc _ b⁻¹ b, inv_mul_cancel, mul_one,
    mul_comm s, inv_mul_cancel_left]

private theorem change_coordinates (hx : Aligned R N k x) (a : DualTorus D)
    (hb : y.b = x.b * QuotientGroup.mk' (dualCentre D) (difference D θ a))
    (hf : ∀ w, y.f w = (project D θ a)⁻¹ * x.f w *
      project D θ (dualAction D (σ (q w)) a)) :
    Aligned R N (R.e a * k) y := by
  refine ⟨L.dual.mul_mem (R.dual a) hx.dual, ?_, ?_⟩
  · intro s hs
    have ht : QuotientGroup.mk' (dualCentre D) (a⁻¹ * s * dualAction D θ.val a) = x.b := by
      let p := QuotientGroup.mk' (dualCentre D)
      have hd : p (difference D θ a) = p a / p (dualAction D θ.val a) :=
        map_div p a (dualAction D θ.val a)
      rw [map_triple, hs, hb, hd]
      exact cancel_triple _ _ _
    obtain ⟨z, hz, he⟩ := hx.element _ ht
    have hc := Subgroup.mem_centralizer_iff.mp hz.2 (R.e a) (R.dual a)
    refine ⟨z, hz, ?_⟩
    calc
      _ = R.e a * (k * N.s * k⁻¹) * (R.e a)⁻¹ := by group
      _ = R.e a * z * (R.e (a⁻¹ * s * dualAction D θ.val a) * L.twist) * (R.e a)⁻¹ :=
        by rw [he, mul_assoc (R.e a) z]
      _ = _ := by
        rw [hc, map_triple, mul_assoc ((R.e a)⁻¹ * R.e s), ← R.twist]
        group
  · intro w t ht
    have hv : project D θ ((dualAction D (σ (q w)) a)⁻¹ * t * a) = x.f w := by
      rw [map_triple, ht, hf]
      rw [mul_comm ((project D θ a)⁻¹ * x.f w), ← mul_assoc _ (project D θ (dualAction D (σ (q w)) a)),
        inv_mul_cancel, one_mul, mul_comm (project D θ a)⁻¹, mul_assoc, inv_mul_cancel, mul_one]
    have he := hx.lifts w _ hv
    rw [map_triple, mul_inv_rev, mul_inv_rev, inv_inv,
      mul_assoc (R.e a)⁻¹, mul_assoc (R.e t)⁻¹, ← R.action] at he
    convert he using 2
    group

/-- An equivalence respecting the two embeddings of the dual torus. -/
theorem aligned_equivalence (hx : Aligned R N k x) (hy : Aligned R M l y)
    (he : Equivalent x y) :
    ∃ u, N.IsEquivalence M u ∧ l * u * k⁻¹ ∈ R.e.range := by
  obtain ⟨t, hb, hf⟩ := he
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective (neutral D θ) t
  have h := change_coordinates (y := y) hx a hb hf
  exact ⟨_, same_cocycle h hy, a, by group⟩

end Langlands.Stabilization.Local.PairFiniteness
