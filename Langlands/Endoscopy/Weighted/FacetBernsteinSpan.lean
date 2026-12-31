import Langlands.Endoscopy.Weighted.FacetHeckePresentation

/-! # Spanning the Bernstein quotient by the finite Weyl vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard Filter

universe i x y r w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8000

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ c₀ : ToralPoint D ℚ}

/-- A fixed displacement followed by high powers of one strictly dominant
translation is eventually dominant, simultaneously at every positive root. -/
theorem eventually_dominant_shift {d : ToralPoint D ℚ}
    (hd : ∀ a : R, 0 < (c₀ - v₀) (D.datum.root a) → 0 < d (D.datum.root a))
    (l : ToralPoint D ℚ) : ∀ᶠ N : ℕ in atTop, Dominant R v₀ c₀ (l + N • d) := by
  have h : ∀ᶠ N : ℕ in atTop, ∀ a : R, 0 < (c₀ - v₀) (D.datum.root a) →
      0 ≤ (l + N • d) (D.datum.root a) := by
    apply eventually_all.mpr
    intro a
    by_cases ha : 0 < (c₀ - v₀) (D.datum.root a)
    · obtain ⟨m, hm⟩ := exists_nat_gt (-l (D.datum.root a) / d (D.datum.root a))
      filter_upwards [eventually_ge_atTop m] with N hN
      intro _
      have h' := (div_lt_iff₀ (hd a ha)).mp
        (hm.trans_le (show (m : ℚ) ≤ N by exact_mod_cast hN))
      simp only [LinearMap.add_apply, LinearMap.smul_apply, nsmul_eq_mul]
      linarith
    · exact Eventually.of_forall fun _ hp => (ha hp).elim
  exact h.mono fun _ hN a ha => hN ⟨a, ha⟩

variable {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  (e : V ≃ₗ[ℝ] RealCocharacters D) (T : Set D.I)

/-- Right multiplication by a dominant translation in the *algebra* becomes
scalar multiplication after taking the left module quotient. -/
theorem bernstein_mk_mul {a : t.iwahoriWeyl v₀} {l : ToralPoint D ℚ}
    (ha : t.IsTranslation a l) (hl : Dominant R v₀ c₀ l)
    (h : t.Hecke v₀ c₀ (t.Heights e T)) :
    Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) (h * t.heckeBasis v₀ c₀ _ a) =
      (AddMonoidAlgebra.single (t.flatHeight e T l) 1 : t.Heights e T) •
        Submodule.Quotient.mk h := by
  let z : t.Heights e T := AddMonoidAlgebra.single (t.flatHeight e T l) 1
  let I := t.bernsteinIdeal v₀ c₀ e T
  have hgen : t.heckeBasis v₀ c₀ _ a - algebraMap _ _ z ∈ I :=
    Submodule.subset_span ⟨l, a, ha, hl, rfl⟩
  have hm := I.smul_mem h hgen
  rw [smul_eq_mul, mul_sub, ← Algebra.commutes, ← Algebra.smul_def] at hm
  rw [← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.eq I).mpr hm

/-- The left multiplication rule follows from the quadratic relation and a
left descent. -/
theorem heckeBasis_left_descent (A : Type w) [CommRing A] [Algebra ℝ A]
    (s n : t.iwahoriWeyl v₀) (hs : t.IsReflection c₀ s)
    (hn : t.length c₀ ↑n = t.length c₀ ↑(s * n) + 1) :
    t.heckeBasis v₀ c₀ A s * t.heckeBasis v₀ c₀ A n =
      algebraMap ℝ A (t.param c₀ s - 1) • t.heckeBasis v₀ c₀ A n +
      algebraMap ℝ A (t.param c₀ s) • t.heckeBasis v₀ c₀ A (s * n) := by
  have hss : s * s = 1 := Subtype.ext hs.1
  have hm := t.heckeBasis_mul v₀ c₀ A s (s * n) (by
    rw [← mul_assoc, hss, one_mul, hs.2.1, hn, add_comm])
  rw [← mul_assoc, hss, one_mul] at hm
  conv_lhs => rhs; rw [← hm]
  rw [← mul_assoc, t.heckeBasis_quadratic v₀ c₀ A s hs, add_mul, smul_mul_assoc,
    smul_mul_assoc, one_mul, hm]

/-- Suppose the usual length rules hold, and the product of a spherical
motion with a dominant translation has additive length. The images of the
spherical standard elements then span Bernstein's module. -/
theorem bernstein_span
    (hpos : ∀ n : t.iwahoriWeyl v₀, ∀ v, t.Position v → t.Position (n.val v))
    (hdec : ∀ n : t.iwahoriWeyl v₀, ∃ (w : t.Spherical v₀) (a : t.iwahoriWeyl v₀)
      (l : ToralPoint D ℚ), n = w.val * a ∧ t.IsTranslation a l)
    (hadd : ∀ (w : t.Spherical v₀) (a : t.iwahoriWeyl v₀) (l : ToralPoint D ℚ),
      t.IsTranslation a l → Dominant R v₀ c₀ l →
      t.length c₀ ↑(w.val * a) = t.length c₀ w.val + t.length c₀ a)
    (hinv : ∀ n : t.iwahoriWeyl v₀, t.length c₀ ↑n⁻¹ = t.length c₀ n)
    (hzero : ∀ n z : t.iwahoriWeyl v₀, t.length c₀ z = 0 → t.length c₀ ↑(n * z) = t.length c₀ n)
    (hstep : ∀ n s : t.iwahoriWeyl v₀, t.IsReflection c₀ s →
      t.length c₀ ↑(n * s) = t.length c₀ n + 1 ∨ t.length c₀ n = t.length c₀ ↑(n * s) + 1)
    (hdesc : ∀ n : t.iwahoriWeyl v₀, 0 < t.length c₀ n →
      ∃ s : t.iwahoriWeyl v₀, t.IsReflection c₀ s ∧ t.length c₀ n = t.length c₀ ↑(n * s) + 1)
    (b : t.iwahoriWeyl v₀) (d : ToralPoint D ℚ) (hb : t.IsTranslation b d)
    (hd : ∀ a : R, 0 < (c₀ - v₀) (D.datum.root a) → 0 < d (D.datum.root a))
    (h : t.Hecke v₀ c₀ (t.Heights e T)) :
    Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) h ∈
      Submodule.span (t.Heights e T) (Set.range fun w : t.Spherical v₀ =>
        Submodule.Quotient.mk (p := t.bernsteinIdeal v₀ c₀ e T) (t.heckeBasis v₀ c₀ _ w.val)) := by
  let A := t.Heights e T
  let I := t.bernsteinIdeal v₀ c₀ e T
  let B := t.heckeBasis v₀ c₀ A
  let q := Submodule.Quotient.mk (p := I)
  let M := Submodule.span A (Set.range fun w : t.Spherical v₀ => q (B w.val))
  have hbN (N : ℕ) : t.IsTranslation ↑(b ^ N) (N • d) := by
    induction N with
    | zero => intro v _; simp
    | succ N ih =>
      intro v hv
      rw [pow_succ', succ_nsmul]
      change b.val ((b ^ N : t.iwahoriWeyl v₀).val v) = _
      rw [hb _ (hpos _ _ hv), ih _ hv, add_assoc]
  have base (n : t.iwahoriWeyl v₀) : ∀ᶠ N : ℕ in atTop, q (B (n * b ^ N)) ∈ M := by
    obtain ⟨w, a, l, rfl, ha⟩ := hdec n
    filter_upwards [eventually_dominant_shift hd l] with N hN
    have hat : t.IsTranslation ↑(a * b ^ N) (l + N • d) := by
      intro v hv
      change a.val ((b ^ N : t.iwahoriWeyl v₀).val v) = _
      rw [ha _ (hpos _ _ hv), hbN N _ hv, add_assoc, add_comm (N • d)]
    have hm : B w.val * B (a * b ^ N) = B (w.val * (a * b ^ N)) :=
      t.heckeBasis_mul _ _ _ _ _ (hadd w _ _ hat hN)
    rw [mul_assoc, ← hm]
    have he : q (B w.val * B (a * b ^ N)) =
        (AddMonoidAlgebra.single (t.flatHeight e T (l + N • d)) 1 : A) • q (B w.val) :=
      bernstein_mk_mul e T hat hN _
    rw [he]
    exact M.smul_mem _ (Submodule.subset_span (Set.mem_range_self w))
  have shift (m : t.iwahoriWeyl v₀) : ∀ n : t.iwahoriWeyl v₀,
      ∀ᶠ N : ℕ in atTop, q (B m * B (n * b ^ N)) ∈ M := by
    induction m using WellFounded.induction
      (measure (fun m : t.iwahoriWeyl v₀ => t.length c₀ m)).wf with
    | h m ih =>
      intro n
      by_cases hz : t.length c₀ m = 0
      · filter_upwards [base (m * n)] with N hN
        have hm (x : t.iwahoriWeyl v₀) : B m * B x = B (m * x) := by
          apply t.heckeBasis_mul
          rw [← hinv (m * x), mul_inv_rev, hzero _ _ ((hinv m).trans hz),
            hinv, hz, zero_add]
        rw [hm, ← mul_assoc]
        exact hN
      obtain ⟨s, hs, hm⟩ := hdesc m (Nat.pos_of_ne_zero hz)
      have hss : s * s = 1 := Subtype.ext hs.1
      have hr : B (m * s) * B s = B m := by
        rw [show B (m * s) * B s = B (m * s * s) from
          t.heckeBasis_mul _ _ _ _ _ (by rw [mul_assoc, hss, mul_one, hs.2.1, hm]),
          mul_assoc, hss, mul_one]
      have hi := ih (m * s) (show t.length c₀ ↑(m * s) < t.length c₀ m by omega)
      filter_upwards [hi n, hi (s * n)] with N h₁ h₂
      let x := n * b ^ N
      have h₂' : q (B (m * s) * B (s * x)) ∈ M := by
        unfold x
        rw [← mul_assoc s]
        exact h₂
      change q (B m * B x) ∈ M
      rw [← hr, mul_assoc]
      have hstep' := hstep x⁻¹ s hs
      have hs' : s⁻¹ = s := inv_eq_of_mul_eq_one_right hss
      have hrev : x⁻¹ * s = (s * x)⁻¹ := by rw [mul_inv_rev s x, hs']
      rw [hrev, hinv, hinv] at hstep'
      rcases hstep' with he | he
      · rw [show B s * B x = B (s * x) from
          t.heckeBasis_mul _ _ _ _ _ (by rw [hs.2.1, he, add_comm])]
        exact h₂'
      · have he' : B s * B x = algebraMap ℝ A (t.param c₀ s - 1) • B x +
            algebraMap ℝ A (t.param c₀ s) • B (s * x) := heckeBasis_left_descent A s x hs he
        rw [he', mul_add, mul_smul_comm, mul_smul_comm]
        exact M.add_mem (M.smul_mem _ h₁) (M.smul_mem _ h₂')
  have gen (m : t.iwahoriWeyl v₀) : q (B m) ∈ M := by
    obtain ⟨N, hN, hl⟩ := ((shift m 1).and (eventually_dominant_shift hd 0)).exists
    rw [one_mul] at hN
    rw [zero_add] at hl
    let u := t.flatHeight e T (N • d)
    have he : q (B m * B (b ^ N)) = (AddMonoidAlgebra.single u 1 : A) • q (B m) :=
      bernstein_mk_mul e T (hbN N) hl _
    rw [he] at hN
    have hu : IsUnit (AddMonoidAlgebra.single u 1 : A) := by
      refine ⟨⟨AddMonoidAlgebra.single u 1, AddMonoidAlgebra.single (-u) 1, ?_, ?_⟩, rfl⟩
      · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]
        rfl
      · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]
        rfl
    exact (M.smul_mem_iff_of_isUnit hu).mp hN
  have hall : h ∈ Submodule.span A (Set.range B) := by
    rw [t.span_heckeBasis v₀ c₀ A hzero hstep hdesc]
    exact Submodule.mem_top
  change q h ∈ M
  induction hall using Submodule.span_induction with
  | mem _ hx => obtain ⟨m, rfl⟩ := hx; exact gen m
  | zero => exact M.zero_mem
  | add _ _ _ _ hx hy => exact M.add_mem hx hy
  | smul _ _ _ hx => exact M.smul_mem _ hx

end Langlands.Endoscopy.Weighted.Facet.Transport
