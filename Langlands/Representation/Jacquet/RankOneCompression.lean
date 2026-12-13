import Langlands.BaseChange.DoubleCosetTwistedTrace
import Langlands.BushnellKutzko.TypeJacquetCompression
import Langlands.Representation.Jacquet.IwahoriContractionAdmissibility

/-! # Injective Hecke compression from the two-cell relation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Jacquet

open Langlands.BaseChange

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ G V) (hs : IsSmooth ρ)
  (I : OpenSubgroup G) (hI : IsCompact (I : Set G))

/-- If conjugating `I` by `s⁻¹` lands in the union of `I` and `IsI`, compression by `s` is
injective on the `I`-fixed vectors. -/
theorem compressedAction_injective_of_twoCell (s : G)
    (hcell : ∀ k ∈ I, s⁻¹ * k * s ∈ I ∨
      ∃ a ∈ I, ∃ b ∈ I, s⁻¹ * k * s = a * s * b) :
    Function.Injective (compressedAction ρ hs I hI s) := by
  classical
  let H := conjIntersectionSubgroup I s
  let : Finite (I ⧸ H) := finite_quotient_conjIntersectionSubgroup I hI s
  let : Fintype (I ⧸ H) := Fintype.ofFinite _
  let q₀ : I ⧸ H := QuotientGroup.mk (1 : I)
  let C := compressionMap ρ hs I hI
  refine (injective_iff_map_eq_zero (compressedAction ρ hs I hI s).toAddMonoidHom).mpr
    fun x hx' => ?_
  have hx : C s x.val = 0 := congrArg Subtype.val hx'
  have hq (q : I ⧸ H) : q = q₀ ↔ q.out ∈ H := by
    calc
      q = q₀ ↔ q₀ = (QuotientGroup.mk q.out : I ⧸ H) := by
        rw [QuotientGroup.out_eq', eq_comm]
      _ ↔ q.out ∈ H := by
        change (QuotientGroup.mk (1 : I) : I ⧸ H) = QuotientGroup.mk q.out ↔ _
        rw [QuotientGroup.eq, inv_one, one_mul]
  have hterm (q : I ⧸ H) :
      C s⁻¹ (ρ (((q.out : I) : G) * s) x.val) = if q = q₀ then x.val else 0 := by
    change Compact.averageMap ρ hs I hI (ρ s⁻¹ (ρ (((q.out : I) : G) * s) x.val)) = _
    have he : ρ s⁻¹ (ρ (((q.out : I) : G) * s) x.val) =
        ρ (s⁻¹ * ((q.out : I) : G) * s) x.val := by
      rw [mul_assoc, map_mul ρ s⁻¹ (((q.out : I) : G) * s), Module.End.mul_apply]
    rw [he]
    by_cases h : q = q₀
    · have hfix : ρ (s⁻¹ * ((q.out : I) : G) * s) x.val = x.val :=
        x.property ⟨_, (hq q).mp h⟩
      rw [ite_eq_left h, hfix]
      exact Compact.averageMap_id ρ hs I hI x.val x.property
    · rw [ite_eq_right h]
      obtain hI' | ⟨a, ha, b, hb, he⟩ := hcell (q.out : I) q.out.property
      · exact (h ((hq q).mpr hI')).elim
      · have hbfix : ρ b x.val = x.val := x.property ⟨b, hb⟩
        rw [he, map_mul, Module.End.mul_apply, hbfix, map_mul,
          Module.End.mul_apply, averageMap_apply_of_mem ρ hs I hI ha]
        exact hx
  have hmean := congrArg (C s⁻¹) (averageMap_rho_eq_sum ρ hs I hI s x.property)
  change C s⁻¹ (C s x.val) = _ at hmean
  rw [hx, map_zero, map_smul, map_sum] at hmean
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hmean
  apply Subtype.ext
  exact (smul_eq_zero.mp hmean.symm).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

/-- The two intersections that suffice for multiplicativity of compression by `a` and `s`. -/
abbrev HasCompressionFactorization (I : OpenSubgroup G) (a s : G) : Prop :=
  ∀ k ∈ I, ∃ l r : G, k = l * r ∧ a * l * a⁻¹ ∈ I ∧ s⁻¹ * r * s ∈ I

/-- In a finite-dimensional fixed space, one can propagate injectivity by an involution
using multiplicativity in either direction. -/
theorem compressedAction_injective_of_involutive_generators
    [FiniteDimensional ℂ (fixedVectors ρ I.toSubgroup)] {A : Set G}
    (hsq : ∀ s ∈ A, s * s = 1)
    (hcell : ∀ s ∈ A, ∀ k ∈ I, s⁻¹ * k * s ∈ I ∨
      ∃ a ∈ I, ∃ b ∈ I, s⁻¹ * k * s = a * s * b)
    (hfac : ∀ a ∈ Subgroup.closure A, ∀ s ∈ A,
      HasCompressionFactorization I a s ∨ HasCompressionFactorization I (a * s) s)
    {a : G} (ha : a ∈ Subgroup.closure A) :
    Function.Injective (compressedAction ρ hs I hI a) := by
  let D := compressedAction ρ hs I hI
  have hmul (a s : G) (h : HasCompressionFactorization I a s)
      (x : fixedVectors ρ I.toSubgroup) : D a (D s x) = D (a * s) x :=
    Subtype.ext (compressionMap_mul_of_factor ρ hs I hI a s h x.val x.property)
  have hstep (a : G) (ha : a ∈ Subgroup.closure A) (s : G) (hsA : s ∈ A)
      (haI : Function.Injective (D a)) : Function.Injective (D (a * s)) := by
    have hsI : Function.Injective (D s) :=
      compressedAction_injective_of_twoCell ρ hs I hI s (hcell s hsA)
    rcases hfac a ha s hsA with hf | hf
    · intro x y he
      rw [← hmul a s hf x, ← hmul a s hf y] at he
      exact hsI (haI he)
    · have hback (x : fixedVectors ρ I.toSubgroup) : D (a * s) (D s x) = D a x := by
        rw [hmul (a * s) s hf, mul_assoc, hsq s hsA, mul_one]
      have hsS := LinearMap.surjective_of_injective hsI
      intro x y he
      obtain ⟨x', rfl⟩ := hsS x
      obtain ⟨y', rfl⟩ := hsS y
      rw [hback, hback] at he
      rw [haI he]
  refine Subgroup.closure_induction_right (p := fun g _ => Function.Injective (D g))
    ?_ (fun a ha s hsA => hstep a ha s hsA) ?_ ha
  · change Function.Injective (compressedAction ρ hs I hI 1)
    rw [compressedAction_one]
    exact fun _ _ he => he
  · intro a ha s hsA h
    have he : s⁻¹ = s := by
      calc
        s⁻¹ = s⁻¹ * (s * s) := by rw [hsq s hsA, mul_one]
        _ = s := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    simpa only [he] using hstep a ha s hsA h

/-- For a contracting element of an Iwahori factorization, injective compression implies
injectivity of the quotient map on the fixed vectors. -/
theorem fixedJacquetMap_injective_of_compressedAction {N M Nbar : Subgroup G} {s : G}
    (h : IsIwahoriContraction I N M Nbar s) (hMN : M ≤ Subgroup.normalizer N)
    (hs' : Function.Injective (compressedAction ρ hs I hI s)) :
    Function.Injective (fixedJacquetMap ρ N M hMN I.toSubgroup) := by
  rw [← LinearMap.ker_eq_bot, ← powerKernelSup_eq_ker_of_iwahoriContraction ρ hs hI h hMN]
  have hinj (r : ℕ) : Function.Injective ((compressedAction ρ hs I hI s) ^ r :
      Module.End ℂ (fixedVectors ρ I.toSubgroup)) := by
    induction r with
    | zero => exact fun _ _ he => he
    | succ r ih =>
      rw [pow_succ']
      exact hs'.comp ih
  apply le_antisymm _ bot_le
  exact iSup_le fun r => le_of_eq (LinearMap.ker_eq_bot.mpr (hinj r))

end Langlands.Jacquet
