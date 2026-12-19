import Langlands.Endoscopy.Weighted.StandardCorootFace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Localization

/-! # The span and face criteria for an adapted first base -/

namespace Langlands.Endoscopy.Weighted

open Nonstandard Submodule

noncomputable section

namespace StandardCorootFace

/-- Rationalized simple coroots. -/
private def vec (D : BasedDatum) (i : D.simple) : D.YQ := ratMap D.Y (D.datum.coroot i)

private theorem independent (D : BasedDatum) : LinearIndependent ℚ (vec D) :=
  Module.Flat.linearIndependent_one_tmul (S := ℚ) D.base.linearIndepOn_coroot.linearIndependent

/-- Linear independence allows arbitrary values on the simple coroots. -/
private theorem prescribe (D : BasedDatum) (w : D.simple → ℚ) :
    ∃ q : D.YQ →ₗ[ℚ] ℚ, ∀ i : D.simple, q (vec D i) = w i := by
  let b := Module.Basis.span (independent D)
  obtain ⟨g, hg⟩ := LinearMap.exists_extend (b.constr ℚ w)
  refine ⟨g, fun i => ?_⟩
  have h := LinearMap.congr_fun hg (b i)
  rw [LinearMap.comp_apply, Submodule.subtype_apply, Module.Basis.constr_basis,
    Module.Basis.span_apply] at h
  exact h

/-- A form vanishing on the simple coroots in `S` vanishes on their span. -/
private theorem vanish (D : BasedDatum) (S : Set D.I) (q : D.YQ →ₗ[ℚ] ℚ)
    (hq : ∀ j ∈ D.simple ∩ S, q (ratMap D.Y (D.datum.coroot j)) = 0) {x : D.YQ}
    (hx : x ∈ span ℚ (D.coroots (D.simple ∩ S))) : q x = 0 := by
  have hle : span ℚ (D.coroots (D.simple ∩ S)) ≤ LinearMap.ker q := by
    rw [span_le]
    rintro _ ⟨j, hj, rfl⟩
    exact hq j hj
  exact hle hx

/-- A coroot on which a nonnegative form vanishes is spanned by the simple
coroots on which it vanishes, since its simple coordinates have one sign. -/
private theorem face (D : BasedDatum) (S : Set D.I) (q : D.YQ →ₗ[ℚ] ℚ)
    (hn : ∀ j ∈ D.simple, 0 ≤ q (ratMap D.Y (D.datum.coroot j)))
    (hz : ∀ j ∈ D.simple, q (ratMap D.Y (D.datum.coroot j)) = 0 → j ∈ S) (i : D.I)
    (hi : q (ratMap D.Y (D.datum.coroot i)) = 0) :
    ratMap D.Y (D.datum.coroot i) ∈ span ℚ (D.coroots (D.simple ∩ S)) := by
  let L := span ℚ (D.coroots (D.simple ∩ S))
  have aux (x : D.Y) (hx : x ∈ AddSubmonoid.closure (D.datum.coroot '' D.simple)) :
      0 ≤ q (ratMap D.Y x) ∧ (q (ratMap D.Y x) = 0 → ratMap D.Y x ∈ L) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      exact ⟨hn j hj, fun h => subset_span ⟨j, ⟨hj, hz j hj h⟩, rfl⟩⟩
    | zero =>
      rw [map_zero, map_zero]
      exact ⟨le_rfl, fun _ => L.zero_mem⟩
    | add x y _ _ hx hy =>
      rw [map_add, map_add]
      refine ⟨add_nonneg hx.1 hy.1, fun h => ?_⟩
      obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).mp h
      exact L.add_mem (hx.2 hx0) (hy.2 hy0)
  rcases D.base.coroot_mem_or_neg_mem i with hp | hneg
  · exact (aux _ hp).2 hi
  · have h := (aux _ hneg).2 (by rw [map_neg, map_neg, hi, neg_zero])
    rw [map_neg] at h
    exact L.neg_mem_iff.mp h

/-- The span criterion and the face criterion agree for every subset. -/
theorem span_iff_face (D : BasedDatum) (S : Set D.I) :
    StandardLeviCoroots D S ↔ LeviCorootFace D S := by
  classical
  constructor
  · intro hS
    obtain ⟨q, hq⟩ := prescribe D (fun j => if j.val ∈ S then 0 else 1)
    have hs (j : D.I) (hj : j ∈ D.simple) :
        q (ratMap D.Y (D.datum.coroot j)) = if j ∈ S then 0 else 1 := hq ⟨j, hj⟩
    have hz (j : D.I) (hj : j ∈ D.simple) (h : q (ratMap D.Y (D.datum.coroot j)) = 0) :
        j ∈ S := by
      by_contra hn
      rw [hs j hj] at h
      simp [hn] at h
    have hn (j : D.I) (hj : j ∈ D.simple) : 0 ≤ q (ratMap D.Y (D.datum.coroot j)) := by
      rw [hs j hj]
      split_ifs <;> norm_num
    refine ⟨q, ?_, fun i => ⟨fun hi => vanish D S q ?_ ((hS i).mp hi),
      fun hi => (hS i).mpr (face D S q hn hz i hi)⟩⟩
    · rintro _ ⟨j, hj, rfl⟩
      exact hn j hj
    · intro j hj
      rw [hs j hj.1]
      simp [hj.2]
  · rintro ⟨q, hn, hz⟩ i
    have hn' (j : D.I) (hj : j ∈ D.simple) : 0 ≤ q (ratMap D.Y (D.datum.coroot j)) :=
      hn _ ⟨j, hj, rfl⟩
    exact ⟨fun hi => face D S q hn' (fun j _ h => (hz j).mpr h) i ((hz i).mp hi),
      fun hi => (hz i).mpr (vanish D S q (fun j hj => (hz j).mp hj.2) hi)⟩

private theorem ratMap_injective (D : BasedDatum) : Function.Injective (ratMap D.Y) :=
  Module.Flat.tensorProduct_mk_injective ℤ D.Y ℚ

/-- Two coroots on one rational line lie in the same Levi set. The flip of a
reduced datum is reduced, so they agree up to sign, and the Levi condition is
unchanged under negation. -/
private theorem levi_line (D : BasedDatum) {S : Set D.I}
    (hS : ∃ y : D.Y, S = {i | D.datum.toLinearMap (D.datum.root i) y = 0}) {i k : D.I}
    (hk : k ∈ S) (r : ℚ)
    (h : ratMap D.Y (D.datum.coroot i) = r • ratMap D.Y (D.datum.coroot k)) : i ∈ S := by
  obtain ⟨y, rfl⟩ := hS
  have hk' : D.datum.toLinearMap (D.datum.root k) y = 0 := hk
  have dep : ¬ LinearIndependent ℤ ![D.datum.flip.root i, D.datum.flip.root k] := by
    intro hlin
    have rel : (r.den : ℤ) • D.datum.coroot i + (-r.num) • D.datum.coroot k = 0 := by
      apply ratMap_injective D
      rw [map_add, map_smul, map_smul, map_zero, h, neg_smul, natCast_zsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num,
        Int.cast_smul_eq_zsmul, add_neg_cancel]
    exact (Int.ofNat_ne_zero.mpr r.den_nz) ((LinearIndependent.pair_iff.mp hlin _ _ rel).1)
  show D.datum.toLinearMap (D.datum.root i) y = 0
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := D.datum.flip) i k dep with he | he
  · rw [RootPairing.flip_root] at he
    rw [D.datum.coroot.injective he]
    exact hk'
  · rw [RootPairing.flip_root, RootPairing.coroot_eq_neg_iff] at he
    rw [(RootPairing.root_eq_neg_iff (P := D.datum)).mpr he, map_neg, LinearMap.neg_apply, hk',
      neg_zero]

/-- A vector of the target set lies on the line of a transported vector of the source set. -/
private theorem line_of_target {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {e : V ≃ₗ[ℚ] W} {s : Set V} {t : Set W} (h : CarriesLines e s t) {y : W}
    (hy : y ∈ t) : ∃ x ∈ s, ℚ ∙ e x = ℚ ∙ y := by
  have hm : ℚ ∙ y ∈ (fun x => ℚ ∙ e x) '' s := by
    rw [h]
    exact ⟨y, hy, rfl⟩
  obtain ⟨x, hx, hxy⟩ := hm
  exact ⟨x, hx, hxy⟩

/-- A transported vector of the source set lies on the line of a vector of the target set. -/
private theorem line_of_source {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ W] {e : V ≃ₗ[ℚ] W} {s : Set V} {t : Set W} (h : CarriesLines e s t) {x : V}
    (hx : x ∈ s) : ∃ y ∈ t, ℚ ∙ e x = ℚ ∙ y := by
  have hm : ℚ ∙ e x ∈ (fun y => ℚ ∙ y) '' t := by
    rw [← h]
    exact ⟨x, hx, rfl⟩
  obtain ⟨y, hy, hxy⟩ := hm
  exact ⟨y, hy, hxy.symm⟩

private theorem mem_of_line {V : Type*} [AddCommGroup V] [Module ℚ V] {u v : V}
    (h : ℚ ∙ u = ℚ ∙ v) : ∃ r : ℚ, v = r • u := by
  have hv : v ∈ ℚ ∙ u := h ▸ mem_span_singleton_self v
  obtain ⟨r, hr⟩ := mem_span_singleton.mp hv
  exact ⟨r, hr.symm⟩

end StandardCorootFace

open StandardCorootFace

/-- The rational span and face criteria agree, and under a positive based
correspondence they are equivalent to the compatible chamber and face of
`StandardCorootPair`. -/
theorem standardCorootFace {A B : BasedDatum} {ψ : Isogeny A B}
    {Γ : Type*} [Group Γ] [Finite Γ] {ρ : CommonAction ψ Γ} (M : LeviPair ρ) :
    StandardCorootFaceStatement M := by
  refine ⟨span_iff_face A M.first, fun e he hscale => ⟨fun hstd => ?_, fun hpair => ?_⟩⟩
  · obtain ⟨q, hqn, hqz⟩ := (span_iff_face A M.first).mp hstd
    obtain ⟨p, hp⟩ := prescribe A (fun _ => 1)
    have hp' (i : A.I) (hi : i ∈ A.simple) : p (ratMap A.Y (A.datum.coroot i)) = 1 :=
      hp ⟨i, hi⟩
    have hq' (i : A.I) (hi : i ∈ A.simple) : 0 ≤ q (ratMap A.Y (A.datum.coroot i)) :=
      hqn _ ⟨i, hi, rfl⟩
    refine ⟨p.comp ψ.push.symm.toLinearMap, q.comp ψ.push.symm.toLinearMap, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨i, hi, rfl⟩
      simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_apply_apply]
      rw [hp' i hi]
      exact ⟨one_pos, hq' i hi⟩
    · rintro _ ⟨j, hj, rfl⟩
      rw [← he] at hj
      obtain ⟨i, hi, rfl⟩ := hj
      obtain ⟨k, hk, hpush⟩ := hscale i hi
      have hsymm : ψ.push.symm (ratMap B.Y (B.datum.coroot (e i))) =
          k⁻¹ • ratMap A.Y (A.datum.coroot i) := by
        rw [LinearEquiv.symm_apply_eq, map_smul, hpush, inv_smul_smul₀ hk.ne']
      simp only [Function.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, hsymm,
        map_smul, smul_eq_mul]
      rw [hp' i hi, mul_one]
      exact ⟨inv_pos.mpr hk, mul_nonneg (inv_nonneg.mpr hk.le) (hq' i hi)⟩
    · intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      exact hqz i
    · intro i
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
      constructor
      · intro hi
        obtain ⟨_, ⟨i', hi', rfl⟩, hline⟩ :=
          line_of_target (y := ratMap B.Y (B.datum.coroot i)) M.coroots ⟨i, hi, rfl⟩
        simp only [Function.comp_apply] at hline
        obtain ⟨r, hr⟩ := mem_of_line hline
        rw [hr, map_smul, LinearEquiv.symm_apply_apply, map_smul, (hqz i').mp hi',
          smul_zero]
      · intro hi
        obtain ⟨_, ⟨i', -, rfl⟩, hline⟩ :=
          line_of_target (y := ratMap B.Y (B.datum.coroot i)) ψ.coroots
            ⟨i, Set.mem_univ i, rfl⟩
        simp only [Function.comp_apply] at hline
        obtain ⟨r, hr⟩ := mem_of_line hline.symm
        have hi' : i' ∈ M.first := by
          rw [hqz i']
          have h := congrArg (fun z => q (ψ.push.symm z)) hr
          simp only [LinearEquiv.symm_apply_apply, map_smul, hi, smul_zero] at h
          exact h
        obtain ⟨_, ⟨k, hk, rfl⟩, hline'⟩ :=
          line_of_source (x := ratMap A.Y (A.datum.coroot i')) M.coroots ⟨i', hi', rfl⟩
        simp only [Function.comp_apply] at hline'
        obtain ⟨r', hr'⟩ := mem_of_line (hline'.symm.trans hline)
        exact levi_line B M.levi₂.1 hk r' hr'
  · obtain ⟨p, q, ha, -, h₁, -⟩ := hpair
    exact (span_iff_face A M.first).mpr ⟨q.comp ψ.push.toLinearMap, fun y hy => (ha y hy).2, h₁⟩

end
end Langlands.Endoscopy.Weighted
