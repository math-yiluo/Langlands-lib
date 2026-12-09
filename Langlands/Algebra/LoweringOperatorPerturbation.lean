import Langlands.Algebra.Sl2NegativeSpectrum
import Mathlib.LinearAlgebra.Trace

/-! # A lowering operator plus a weight-preserving operator -/

open Function LieModule Module Polynomial

set_option autoImplicit false

namespace Langlands.Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The shift relation for an operator that lowers the weights of `H` by `a`. -/
def LowersWeightBy (Y H : End ℂ V) (a : ℂ) : Prop :=
  SemiconjBy Y H (H + a • 1)

private theorem commute_end_smul_one (H : End ℂ V) (a : ℂ) :
    Commute H (a • (1 : End ℂ V)) := by
  show H * (a • 1) = (a • 1) * H
  rw [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- A locally finite weight operator separates the action of an injective
lowering operator from that of a weight-preserving one. -/
theorem eq_zero_of_lowering_eq_commuting {H Y C : End ℂ V} {a : ℂ}
    (ha : a ≠ 0) (hY : Injective Y) (hshift : LowersWeightBy Y H a)
    (hC : Commute H C)
    (hfin : ∀ v : V, ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧
      ∀ x ∈ U, H x ∈ U) {v : V} (hv : Y v = C v) : v = 0 := by
  by_contra hv₀
  let Z := H + a • 1
  let W := Submodule.span ℂ (Set.range fun n : ℕ ↦ (H ^ n) v)
  have hvW : v ∈ W := Submodule.subset_span ⟨0, by simp⟩
  have hW (x : V) (hx : x ∈ W) : H x ∈ W := by
    suffices h : W ≤ W.comap H from h hx
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    exact Submodule.subset_span ⟨n + 1, by
      change (H ^ (n + 1)) v = H ((H ^ n) v)
      rw [pow_succ', Module.End.mul_apply]⟩
  obtain ⟨U, hUfin, hvU, hU⟩ := hfin v
  let : FiniteDimensional ℂ U := hUfin
  have hWU : W ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change (H ^ n) v ∈ U
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hvU
    | succ n ih => simpa only [pow_succ', Module.End.mul_apply] using hU _ ih
  let : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le hWU
  have hZ (n : ℕ) : (Z ^ n) v ∈ W := by
    induction n with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hvW
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply]
      exact W.add_mem (hW _ ih) (W.smul_mem a ih)
  have hCZ : Commute C Z := hC.symm.add_right (commute_end_smul_one C a)
  have hpow (n : ℕ) : Y ((H ^ n) v) = C ((Z ^ n) v) := by
    have h := LinearMap.congr_fun (SemiconjBy.pow_right hshift n).eq v
    change Y ((H ^ n) v) = (Z ^ n) (Y v) at h
    rw [h, hv]
    exact LinearMap.congr_fun (hCZ.pow_right n).symm.eq v
  have hle : W.map Y ≤ W.map C := by
    apply Submodule.map_le_iff_le_comap.mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨n, rfl⟩
    change Y ((H ^ n) v) ∈ W.map C
    rw [hpow]
    exact ⟨_, hZ n, rfl⟩
  let eY := Submodule.equivMapOfInjective Y hY W
  have hmap : W.map Y = W.map C :=
    Submodule.eq_of_le_of_finrank_le hle ((Submodule.finrank_map_le C W).trans eY.finrank_eq.le)
  let B : W →ₗ[ℂ] W.map Y := LinearMap.codRestrict _ (C.comp W.subtype) (fun w ↦
    hmap.symm ▸ (Submodule.mem_map_of_mem w.property : C (w : V) ∈ W.map C))
  let S : End ℂ W := eY.symm.toLinearMap.comp B
  have hS (w : W) : Y (S w : V) = C (w : V) :=
    congrArg Subtype.val (eY.apply_symm_apply (B w))
  have hBsurj : Surjective B := by
    intro w
    have hw : (w : V) ∈ W.map C := hmap ▸ w.property
    obtain ⟨x, hx, he⟩ := Submodule.mem_map.mp hw
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hSsurj : Surjective S := eY.symm.surjective.comp hBsurj
  let e := LinearEquiv.ofBijective S ⟨LinearMap.injective_iff_surjective.mpr hSsurj, hSsurj⟩
  let T := H.restrict hW
  have hconj : e.symm.conj T = T + a • 1 := by
    apply LinearMap.ext
    intro w
    apply e.injective
    change e (e.symm (T (e w))) = e ((T + a • 1) w)
    rw [e.apply_symm_apply]
    apply Subtype.ext
    apply hY
    change Y (H (S w : V)) = Y (S ((T + a • 1) w) : V)
    calc
      _ = Z (Y (S w : V)) := LinearMap.congr_fun hshift.eq _
      _ = Z (C (w : V)) := by rw [hS]
      _ = C (Z (w : V)) := LinearMap.congr_fun hCZ.symm.eq _
      _ = _ := by
        have he : (((T + a • 1) w : W) : V) = Z (w : V) := by
          simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
            Submodule.coe_add, Submodule.coe_smul]
          rfl
        rw [← he, hS]
  have htr := LinearMap.trace_conj' T e.symm
  rw [hconj, map_add, map_smul, LinearMap.trace_one] at htr
  have hdim : (Module.finrank ℂ W : ℂ) ≠ 0 := by
    have hn : Nontrivial W := ⟨⟨⟨v, hvW⟩, 0, fun h ↦ hv₀ (congrArg Subtype.val h)⟩⟩
    exact_mod_cast (Module.finrank_pos (R := ℂ) (M := W)).ne'
  exact (mul_ne_zero ha hdim) (by simpa only [smul_eq_mul, add_eq_left] using htr)

private theorem injective_aeval_of_injective_sub (D : End ℂ V)
    (hD : ∀ c : ℂ, Injective (D - algebraMap ℂ (End ℂ V) c)) {p : ℂ[X]} (hp : p ≠ 0) :
    Injective (aeval D p) := by
  classical
  have hprod (s : Multiset ℂ) :
      Injective (aeval D ((s.map (X - C ·)).prod : ℂ[X])) := by
    induction s using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, map_one]
      exact (injective_id : Injective (id : V → V))
    | cons c s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub, aeval_X, aeval_C]
      exact (hD c).comp ih
  have hlead : Injective (aeval D (C p.leadingCoeff)) := by
    rw [aeval_C, Algebra.algebraMap_eq_smul_one]
    exact smul_right_injective V (leadingCoeff_ne_zero.mpr hp)
  have he : aeval D p =
      aeval D (C p.leadingCoeff) * aeval D ((p.roots.map (X - C ·)).prod) :=
    (congrArg (aeval D) (IsAlgClosed.splits p).eq_prod_roots).trans (map_mul _ _ _)
  rw [he]
  exact hlead.comp (hprod p.roots)

/-- No nonzero polynomial in an injective lowering operator plus a
weight-preserving operator has a kernel on a locally finite weight space. -/
theorem injective_aeval_add_of_lowering {H Y C : End ℂ V} {a : ℂ}
    (ha : a ≠ 0) (hY : Injective Y) (hshift : LowersWeightBy Y H a)
    (hC : Commute H C)
    (hfin : ∀ v : V, ∃ U : Submodule ℂ V, FiniteDimensional ℂ U ∧ v ∈ U ∧
      ∀ x ∈ U, H x ∈ U)
    {p : ℂ[X]} (hp : p ≠ 0) : Injective (aeval (Y + C) p) := by
  refine injective_aeval_of_injective_sub (Y + C) (fun c ↦ ?_) hp
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  let C₀ := c • (1 : End ℂ V) - C
  have hc : Commute H C₀ := (commute_end_smul_one H c).sub_right hC
  apply eq_zero_of_lowering_eq_commuting ha hY hshift hc hfin
  change Y v + C v - algebraMap ℂ (End ℂ V) c v = 0 at hv
  change Y v = c • v - C v
  rw [Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply, Module.End.one_apply] at hv
  exact eq_sub_of_add_eq (sub_eq_zero.mp hv)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the negative spectrum of an `sl₂` triple, adding a Cartan-commuting
operator to the lowering operator retains injectivity of every nonzero
polynomial in the resulting operator. -/
theorem sl2_injective_aeval_lowering_add {L : Type*} [LieRing L] [LieAlgebra ℂ L]
    [LieRingModule L V] [LieModule ℂ L V] {h e f : L} (t : IsSl2Triple h e f)
    (hH : HasLocallyFiniteNegativeSpectrum (toEnd ℂ L V h)) (C : End ℂ V)
    (hC : Commute (toEnd ℂ L V h) C) {p : ℂ[X]} (hp : p ≠ 0) :
    Injective (aeval (toEnd ℂ L V f + C) p) := by
  let H := toEnd ℂ L V h
  let Y := toEnd ℂ L V f
  have hrel := (toEnd ℂ L V).map_lie h f
  rw [t.lie_h_f_nsmul, map_neg, map_nsmul] at hrel
  change -(2 • Y) = H * Y - Y * H at hrel
  have hshift : LowersWeightBy Y H 2 := by
    change Y * H = (H + (2 : ℂ) • 1) * Y
    rw [add_mul, smul_mul_assoc, one_mul, two_smul, ← two_nsmul]
    have hneg : Y * H - H * Y = 2 • Y := by rw [← neg_sub, ← hrel, neg_neg]
    calc
      Y * H = (Y * H - H * Y) + H * Y := (sub_add_cancel _ _).symm
      _ = H * Y + 2 • Y := by rw [hneg, add_comm]
  exact injective_aeval_add_of_lowering (by norm_num) (sl2_lowering_injective t hH)
    hshift hC hH.1 hp

end Langlands.Algebra
