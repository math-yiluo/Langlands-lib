import Langlands.Algebra.PolynomialNegativeSpectrum
import Langlands.Algebra.SubquotientEndomorphisms

/-! # Injectivity after multiplication by the raising operator -/

noncomputable section

open Function Module Polynomial

set_option autoImplicit false

namespace Langlands.Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Separation of an injective weight-preserving map from a map of nonzero
weight. The trace argument uses the finite cyclic subspace of the input. -/
theorem eq_zero_of_commuting_eq_raising {H Y C : End ℂ V} {a : ℂ}
    (ha : a ≠ 0) (hY : Injective Y) (hYH : Commute Y H)
    (hC : SemiconjBy C (H + a • 1) H)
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
  have hCZ : SemiconjBy C Z H := hC
  have hpow (n : ℕ) : Y ((H ^ n) v) = C ((Z ^ n) v) := by
    have h := LinearMap.congr_fun (SemiconjBy.pow_right hYH n).eq v
    change Y ((H ^ n) v) = (H ^ n) (Y v) at h
    rw [h, hv]
    exact (LinearMap.congr_fun (hCZ.pow_right n).eq v).symm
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
      _ = H (Y (S w : V)) := LinearMap.congr_fun hYH.eq _
      _ = H (C (w : V)) := by rw [hS]
      _ = C (Z (w : V)) := (LinearMap.congr_fun hCZ.eq _).symm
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

attribute [local instance] LieRing.ofAssociativeRing

/-- The composite raising after lowering for a pair of complex endomorphisms. -/
def raisingAfterLowering (e f : End ℂ V) : End ℂ V := e * f

section Triple

variable {H e f : End ℂ V} (hef : ⁅e, f⁆ = H) (hhe : ⁅H, e⁆ = 2 • e)
    (hhf : ⁅H, f⁆ = -(2 • f)) (hH : HasLocallyFiniteNegativeSpectrum H)

include hhe hhf in
theorem commute_raisingAfterLowering : Commute (raisingAfterLowering e f) H := by
  have h : ⁅H, e * f⁆ = 0 := by
    rw [Ring.lie_def] at hhe hhf ⊢
    rw [← mul_assoc, show H * e = 2 • e + e * H from sub_eq_iff_eq_add.mp hhe,
      add_mul, mul_assoc e H, show H * f = -(2 • f) + f * H from sub_eq_iff_eq_add.mp hhf,
      mul_add, mul_neg, two_nsmul, two_nsmul, mul_add, add_mul, mul_assoc]
    abel
  exact (sub_eq_zero.mp h).symm

include hef hhe hH in
private theorem raisingAfterLowering_ne_zero_of_eigenvector {v : V} {c : ℂ}
    (hv : H.HasEigenvector c v) : raisingAfterLowering e f v ≠ 0 := by
  intro hzero
  let w (n : ℕ) := (e ^ n) v
  have hw (n : ℕ) : H (w n) = (c + 2 * n : ℂ) • w n := by
    induction n with
    | zero => simpa [w] using hv.apply_eq_smul
    | succ n ih =>
      have hn : w (n + 1) = e (w n) := by simp [w, pow_succ']
      have he := LinearMap.congr_fun hhe (w n)
      change H (e (w n)) - e (H (w n)) = (2 : ℕ) • e (w n) at he
      rw [hn, sub_eq_iff_eq_add.mp he, ih, map_smul, two_nsmul, ← two_smul ℂ, ← add_smul]
      congr 1
      push_cast
      ring
  have hneg (n : ℕ) (hn : w n ≠ 0) : c.re + 2 * n < 0 := by
    have hev : H.HasEigenvector (c + 2 * n) (w n) :=
      ⟨Module.End.mem_eigenspace_iff.mpr (hw n), hn⟩
    simpa [Complex.mul_re] using hH.2 _ (Module.End.hasEigenvalue_of_hasEigenvector hev)
  obtain ⟨N, hN⟩ := exists_nat_gt (-c.re)
  have hNzero : w N = 0 := by
    by_contra hn
    linarith [hneg N hn, Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨n, hn, hnnext⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists (p := fun n => w n = 0)
    (show w 0 ≠ 0 by simpa [w] using hv.2) ⟨N, hNzero⟩
  have hf (k : ℕ) : f (w (k+1)) = (-((k : ℂ) + 1) * (c + k)) • w k := by
    have hstep (j : ℕ) : f (w (j+1)) = e (f (w j)) - (c + 2 * j : ℂ) • w j := by
      have he := LinearMap.congr_fun hef (w j)
      change e (f (w j)) - f (e (w j)) = H (w j) at he
      rw [show w (j+1) = e (w j) by simp [w, pow_succ'], ← hw j, ← he, sub_sub_cancel]
    induction k with
    | zero =>
      rw [hstep, show w 0 = v by simp [w], show e (f v) = 0 from hzero]
      simp
    | succ k ih =>
      rw [hstep, ih, map_smul, show e (w k) = w (k+1) by simp [w, pow_succ'], ← sub_smul]
      congr 1
      push_cast
      ring
  have he := hf n
  rw [hnnext, map_zero, eq_comm, smul_eq_zero_iff_left hn, mul_eq_zero] at he
  have hc : c + n = 0 := he.resolve_left (neg_ne_zero.mpr (Nat.cast_add_one_ne_zero n))
  have hre : c.re + n = 0 := by simpa using congrArg Complex.re hc
  linarith [hneg n hn, Nat.cast_nonneg (α := ℝ) n]

include hef hhe hhf hH in
/-- Negative Cartan spectrum precludes a nonzero vector whose lowering is primitive. -/
theorem injective_raisingAfterLowering : Injective (raisingAfterLowering e f) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  by_contra hv₀
  obtain ⟨W, hWfin, hvW, hW⟩ := hH.1 v
  let K := W ⊓ LinearMap.ker (raisingAfterLowering e f)
  have hvK : v ∈ K := ⟨hvW, hv⟩
  have hKne : K ≠ ⊥ := fun hK => hv₀ ((Submodule.mem_bot ℂ).mp (hK ▸ hvK))
  let : FiniteDimensional ℂ W := hWfin
  let : FiniteDimensional ℂ K := Submodule.finiteDimensional_of_le (inf_le_left : K ≤ W)
  let : Nontrivial K := Submodule.nontrivial_iff_ne_bot.mpr hKne
  have hK : ∀ x ∈ K, H x ∈ K := by
    intro x hx
    refine ⟨hW x hx.1, LinearMap.mem_ker.mpr ?_⟩
    have he := LinearMap.congr_fun (commute_raisingAfterLowering hhe hhf).eq x
    exact he.trans (by rw [Module.End.mul_apply, LinearMap.mem_ker.mp hx.2, map_zero])
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (H.restrict hK)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  have hx' : H.HasEigenvector c (x : V) :=
    ⟨Module.End.mem_eigenspace_iff.mpr (congrArg Subtype.val hx.apply_eq_smul),
      fun hz => hx.2 (Subtype.ext hz)⟩
  exact raisingAfterLowering_ne_zero_of_eigenvector hef hhe hH hx' (LinearMap.mem_ker.mp x.property.2)

include hef hhe hhf hH in
/-- A weight-preserving perturbation of lowering retains injectivity after raising. -/
theorem injective_raisingAfterLowering_add {C : End ℂ V} (hC : Commute H C) :
    Injective (raisingAfterLowering e (f + C)) := by
  apply LinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr
  intro v hv
  apply eq_zero_of_commuting_eq_raising (a := 2) (C := -(e * C)) (by norm_num)
    (injective_raisingAfterLowering hef hhe hhf hH) (commute_raisingAfterLowering hhe hhf) _ hH.1
  · have he := LinearMap.mem_ker.mp hv
    unfold raisingAfterLowering at *
    rw [mul_add, LinearMap.add_apply, add_eq_zero_iff_eq_neg] at he
    exact he
  · change -(e * C) * (H + (2 : ℂ) • 1) = H * -(e * C)
    rw [neg_mul, mul_neg, mul_add, mul_smul_comm, mul_one, ← mul_assoc H e,
      show H * e = 2 • e + e * H from sub_eq_iff_eq_add.mp hhe, add_mul, mul_assoc e H,
      hC.eq, ← mul_assoc, two_smul ℂ, two_nsmul, add_mul, add_comm]

end Triple

variable {U N : Submodule ℂ V}

/-- The subquotient version uses local monic polynomial annihilators of the
unshifted Cartan operator, with negative roots after the indicated translation. -/
theorem injective_subquotient_raisingAfterLowering_add
    (t e f c : submodulePairStabilizer U N) (a : ℂ)
    (hef : ⁅e, f⁆ = t + a • 1)
    (hhe : ⁅t + a • 1, e⁆ = 2 • e) (hhf : ⁅t + a • 1, f⁆ = -(2 • f))
    (hc : Commute (t + a • 1) c)
    (hann : ∀ v ∈ U, ∃ p : ℂ[X], p.Monic ∧ aeval (t : End ℂ V) p v ∈ N ∧
      ∀ z : ℂ, p.eval z = 0 → (z + a).re < 0)
    : Injective (subquotientEndomorphism U N (e * (f + c))) := by
  let Φ := subquotientEndomorphism U N
  let h := t + a • (1 : submodulePairStabilizer U N)
  have hshift : Φ h = Φ t + a • 1 := by
    change Φ (t + a • 1) = _
    rw [map_add, map_smul, map_one]
  have hH : HasLocallyFiniteNegativeSpectrum (Φ h) := by
    rw [hshift]
    apply hasLocallyFiniteNegativeSpectrum_add_smul_one_of_monic
    intro v
    obtain ⟨w, rfl⟩ := (N.comap U.subtype).mkQ_surjective v
    obtain ⟨p, hp, hpw, hroot⟩ := hann w w.2
    exact ⟨p, hp, (subquotientEndomorphism_aeval_mkQ_eq_zero_iff U N t p w).mpr hpw, hroot⟩
  change Injective (Φ (e * (f + c)))
  rw [map_mul, map_add]
  change ⁅e, f⁆ = h at hef
  change ⁅h, e⁆ = 2 • e at hhe
  change ⁅h, f⁆ = -(2 • f) at hhf
  apply injective_raisingAfterLowering_add (H := Φ h) (e := Φ e) (f := Φ f) (C := Φ c)
  · simpa only [Ring.lie_def, map_sub, map_mul] using congrArg Φ hef
  · simpa only [Ring.lie_def, map_sub, map_mul, map_nsmul] using congrArg Φ hhe
  · simpa only [Ring.lie_def, map_sub, map_mul, map_neg, map_nsmul] using congrArg Φ hhf
  · exact hH
  · exact hc.map Φ

end Langlands.Algebra
