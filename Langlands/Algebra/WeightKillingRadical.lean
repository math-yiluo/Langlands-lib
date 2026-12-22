import Langlands.Algebra.ReductiveCenterDerived
import Langlands.Algebra.BoundedNilpotentTriple
import Mathlib.Algebra.DirectSum.LinearMap
import Mathlib.LinearAlgebra.DFinsupp

/-! # The Killing form of a Lie algebra with a weight decomposition

Let `L` be a finite-dimensional Lie algebra over a field `K` with an internal direct sum
decomposition `L = ⊕_a V a` indexed by an additive group, such that `⁅V a, V b⁆ ⊆ V (a + b)`.

* The Killing form pairs `V a` and `V b` trivially unless `a + b = 0`
  (`killingForm_eq_zero_of_add_ne_zero`): the composite `ad x ∘ ad y` shifts the decomposition.
* If `ad h` acts on every `V a` by a scalar `φ a`, then `κ(h, h) = ∑_a φ(a)² dim V a`
  (`killingForm_self_eq_sum`).
* Suppose the nonzero pieces are `V 0` and lines `V a` for `a` in a set `R`, that `V 0` is
  abelian, and that every `V a` with `a ∈ R` pairs nondegenerately with `V (-a)`. Then every
  vector orthogonal to `L` for the Killing form is central (`mem_center_of_killingForm_eq_zero`),
  so the quotient of `L` by its center has nondegenerate Killing form
  (`isKilling_centerQuotient_of_killingForm`).

Over a field of any characteristic, a Lie algebra whose central quotient has nondegenerate
Killing form contains, for every element `e` of its derived ideal with `(ad e)^n = 0` and
`n < char K`, the element `e` in the range of `(ad e)^2` (`mem_range_ad_sq_of_mem_derived`).
-/

noncomputable section

open Function LieAlgebra Module

namespace Langlands.Algebra.WeightKilling

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]

section Weights

variable {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ] {V : Λ → Submodule K L}

/-- The Killing form pairs two pieces of a bracket-additive decomposition trivially unless their
indices add up to zero. -/
theorem killingForm_eq_zero_of_add_ne_zero (hV : DirectSum.IsInternal V)
    (hlie : ∀ {a b : Λ} {x y : L}, x ∈ V a → y ∈ V b → ⁅x, y⁆ ∈ V (a + b))
    {a b : Λ} {x y : L} (hx : x ∈ V a) (hy : y ∈ V b) (hab : a + b ≠ 0) :
    killingForm K L x y = 0 := by
  rw [killingForm_apply_apply]
  refine LinearMap.trace_eq_zero_of_mapsTo_ne hV (fun c => a + (b + c)) (fun c h => hab ?_) ?_
  · rw [← add_assoc] at h
    exact add_eq_right.mp h
  · intro c z hz
    exact hlie hx (hlie hy hz)

omit [AddCommGroup Λ] in
/-- If `ad h` acts on every piece `V a` by the scalar `φ a`, then `κ(h, h)` is the sum of the
`φ(a)² dim V a` over any finite set of indices containing the nonzero pieces. -/
theorem killingForm_self_eq_sum (hV : DirectSum.IsInternal V) {h : L} (φ : Λ → K)
    (hφ : ∀ a, ∀ x ∈ V a, ⁅h, x⁆ = φ a • x) (s : Finset Λ) (hs : ∀ a, V a ≠ ⊥ → a ∈ s) :
    killingForm K L h h = ∑ a ∈ s, φ a ^ 2 * (Module.finrank K (V a) : K) := by
  classical
  have hN : {a | V a ≠ ⊥}.Finite := s.finite_toSet.subset fun a ha => hs a ha
  have hmaps : ∀ a, Set.MapsTo (ad K L h ∘ₗ ad K L h) (V a) (V a) := by
    intro a x hx
    change ⁅h, ⁅h, x⁆⁆ ∈ V a
    rw [hφ a x hx, lie_smul, hφ a x hx]
    exact (V a).smul_mem _ ((V a).smul_mem _ hx)
  rw [killingForm_apply_apply, LinearMap.trace_eq_sum_trace_restrict' hV hN hmaps]
  have hres : ∀ a, (ad K L h ∘ₗ ad K L h).restrict (hmaps a) = (φ a ^ 2) • LinearMap.id := by
    intro a
    ext ⟨x, hx⟩
    change ⁅h, ⁅h, x⁆⁆ = (φ a ^ 2) • x
    rw [hφ a x hx, lie_smul, hφ a x hx, smul_smul, sq]
  simp_rw [hres, map_smul, LinearMap.trace_id, smul_eq_mul]
  apply Finset.sum_subset
  · intro a ha
    exact hs a (by simpa using ha)
  · intro a _ ha
    have : V a = ⊥ := by simpa using ha
    rw [this]
    simp

/-- **Central radical.** Suppose the nonzero pieces of a bracket-additive decomposition are `V 0`,
which is abelian, and lines `V a` for `a ∈ R`, each pairing nondegenerately with `V (-a)` under
the Killing form. Then a vector orthogonal to `L` for the Killing form is central. -/
theorem mem_center_of_killingForm_eq_zero (hV : DirectSum.IsInternal V)
    (hlie : ∀ {a b : Λ} {x y : L}, x ∈ V a → y ∈ V b → ⁅x, y⁆ ∈ V (a + b))
    (R : Set Λ) (hR : ∀ a, V a ≠ ⊥ → a = 0 ∨ a ∈ R)
    (h0 : ∀ x ∈ V 0, ∀ y ∈ V 0, ⁅x, y⁆ = 0)
    (hrank : ∀ a ∈ R, Module.finrank K (V a) = 1)
    (hpair : ∀ a ∈ R, ∃ e ∈ V a, ∃ f ∈ V (-a), killingForm K L e f ≠ 0)
    {x : L} (hx : ∀ y, killingForm K L x y = 0) : x ∈ LieAlgebra.center K L := by
  classical
  -- a vector of a line `V a`, `a ∈ R`, orthogonal to `V (-a)` vanishes
  have hline : ∀ a ∈ R, ∀ z ∈ V a, (∀ f ∈ V (-a), killingForm K L z f = 0) → z = 0 := by
    intro a ha z hz hzf
    obtain ⟨e, he, f, hf, hef⟩ := hpair a ha
    have he0 : (⟨e, he⟩ : V a) ≠ 0 := by
      intro h
      apply hef
      have : e = 0 := congrArg Subtype.val h
      rw [this, map_zero, LinearMap.zero_apply]
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (hrank a ha) he0 ⟨z, hz⟩
    have hcz : c • e = z := congrArg Subtype.val hc
    have h1 := hzf f hf
    rw [← hcz, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [← hcz, (mul_eq_zero.mp h1).resolve_right hef, zero_smul]
  have htop : x ∈ iSup V := by
    rw [hV.submodule_iSup_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hgx⟩ := (Submodule.mem_iSup_iff_exists_finsupp V x).mp htop
  -- the root components of `x` vanish
  have hcomp : ∀ a ∈ R, g a = 0 := by
    intro a ha
    apply hline a ha (g a) (hg a)
    intro f hf
    have hsum : killingForm K L x f = killingForm K L (g a) f := by
      rw [← hgx, Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_single a (fun b _ hb => ?_) (fun ha' => ?_)
      · refine killingForm_eq_zero_of_add_ne_zero hV hlie (hg b) hf ?_
        intro h
        apply hb
        rw [← sub_eq_add_neg] at h
        exact sub_eq_zero.mp h
      · rw [Finsupp.notMem_support_iff.mp ha', map_zero, LinearMap.zero_apply]
    rw [← hsum]
    exact hx f
  -- hence `x` lies in `V 0`
  have hx0 : x ∈ V 0 := by
    rw [← hgx]
    refine Submodule.finsuppSum_mem _ _ _ _ fun a _ => ?_
    by_cases ha0 : a = 0
    · rw [ha0]
      exact ha0 ▸ hg a
    · by_cases hVa : V a = ⊥
      · have : g a = 0 := by simpa [hVa] using hg a
        rw [this]
        exact (V 0).zero_mem
      · rcases hR a hVa with h | h
        · exact absurd h ha0
        · rw [hcomp a h]
          exact (V 0).zero_mem
  -- and `x` commutes with every piece
  have hcomm : ∀ y : L, ⁅x, y⁆ = 0 := by
    intro y
    have hy : y ∈ iSup V := by
      rw [hV.submodule_iSup_eq_top]
      exact Submodule.mem_top
    refine Submodule.iSup_induction V (motive := fun y : L => ⁅x, y⁆ = 0) hy ?_ (lie_zero x) ?_
    · intro a z hz
      by_cases hVa : V a = ⊥
      · have : z = 0 := by simpa [hVa] using hz
        rw [this, lie_zero]
      · rcases hR a hVa with h | h
        · subst h
          exact h0 x hx0 z hz
        · apply hline a h
          · simpa using hlie hx0 hz
          · intro f _
            rw [LieModule.traceForm_apply_lie_apply]
            exact hx _
    · intro y₁ y₂ h₁ h₂
      rw [lie_add, h₁, h₂, add_zero]
  refine (LieModule.mem_maxTrivSubmodule K L L x).mpr fun y => ?_
  rw [← lie_skew, hcomm y, neg_zero]

end Weights

/-- If every vector orthogonal to `L` for the Killing form is central, the quotient of `L` by
its center has nondegenerate Killing form. -/
theorem isKilling_centerQuotient_of_killingForm
    (h : ∀ x : L, (∀ y, killingForm K L x y = 0) → x ∈ LieAlgebra.center K L) :
    LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L) := by
  constructor
  apply le_antisymm _ bot_le
  intro u hu
  obtain ⟨x, rfl⟩ := centerQuotientLieHom_surjective (K := K) (L := L) u
  have hz : x ∈ LieAlgebra.center K L := by
    apply h
    intro y
    rw [LieModule.traceForm_comm, ← killingForm_centerQuotient y x]
    exact (LieIdeal.mem_killingCompl K _ ⊤).mp hu _ (LieSubmodule.mem_top _)
  rw [LieSubmodule.mem_bot]
  exact (centerQuotientLieHom_eq_zero_iff x).mpr hz

omit [FiniteDimensional K L] in
/-- Powers of the adjoint action commute with the projection onto the central quotient. -/
theorem centerQuotientLieHom_ad_pow (e y : L) (n : ℕ) :
    centerQuotientLieHom (K := K) (L := L) ((ad K L e ^ n) y) =
      (ad K _ (centerQuotientLieHom (K := K) (L := L) e) ^ n)
        (centerQuotientLieHom (K := K) (L := L) y) := by
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
    simp only [ad_apply, LieHom.map_lie]

/-- **Range of the square of a nilpotent adjoint map.** If the central quotient of `L` has
nondegenerate Killing form, an element `e` of the derived ideal with `(ad e)^n = 0` for some
`n < char K` lies in the range of `(ad e)^2`. -/
theorem mem_range_ad_sq_of_mem_derived
    [LieAlgebra.IsKilling K (L ⧸ LieAlgebra.center K L)] {e : L}
    (hD : e ∈ LieAlgebra.derivedSeries K L 1) {n : ℕ} (he : ad K L e ^ n = 0)
    (hp : n < ringChar K) : e ∈ LinearMap.range (ad K L e ^ 2) := by
  let π := centerQuotientLieHom (K := K) (L := L)
  have hS : ad K _ (π e) ^ n = 0 := by
    ext u
    obtain ⟨y, rfl⟩ := centerQuotientLieHom_surjective (K := K) (L := L) u
    rw [← centerQuotientLieHom_ad_pow, he, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
  obtain ⟨u, hu⟩ := mem_range_ad_sq_of_pow_eq_zero (π e) hS hp
  obtain ⟨y, rfl⟩ := centerQuotientLieHom_surjective (K := K) (L := L) u
  rw [← centerQuotientLieHom_ad_pow] at hu
  have hZ : e - (ad K L e ^ 2) y ∈ LieAlgebra.center K L := by
    rw [← centerQuotientLieHom_eq_zero_iff, map_sub, hu, sub_self]
  have hDy : (ad K L e ^ 2) y ∈ LieAlgebra.derivedSeries K L 1 := by
    rw [pow_two, Module.End.mul_apply, ad_apply]
    rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top e) (LieSubmodule.mem_top _)
  have hDe : e - (ad K L e ^ 2) y ∈ LieAlgebra.derivedSeries K L 1 := sub_mem hD hDy
  have hdisj := (isCompl_center_derived_of_isKilling_centerQuotient (K := K) (L := L)).disjoint
  have h0 : e - (ad K L e ^ 2) y = 0 :=
    (Submodule.disjoint_def.mp hdisj) _ hZ hDe
  exact ⟨y, (sub_eq_zero.mp h0).symm⟩

end Langlands.Algebra.WeightKilling
