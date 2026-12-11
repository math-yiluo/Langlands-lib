import Langlands.Representation.Archimedean.LowestKTypeSwap

/-!
# The long intertwiner does not vanish on the lowest `U(n)`-type

Let `d` be characters in the Langlands order (real parts of the exponents non-increasing). For a
permutation `π`, the standard module of `d ∘ π` has a lowest `U(n)`-type vector for the sorting
permutation `π⁻¹ σ₀`. Bubble sort towards the reversed order, by adjacent swaps of positions
`(i, i+1)` with `π i < π (i+1)`, gives an intertwiner from the standard module of `d ∘ π` to that
of `d ∘ rev` that does not vanish on the lowest `U(n)`-type vector: each swap does not vanish on
it (`exists_swap_lowest`), and by multiplicity one (`exists_smul_of_equivariant`) it maps it to a
nonzero multiple of the next lowest `U(n)`-type vector.
-/

noncomputable section

open scoped Manifold ContDiff Matrix Matrix.Norms.Operator TensorProduct

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Archimedean.LowestKType

open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open ComplexPermutation ComplexLowestKType ComplexMinorProduct

variable {n : ℕ}

/-- A lowest `U(n)`-type vector is nonzero. -/
theorem IsLowestVector.ne_zero {ds : List ComplexCharacterData} {σ : Equiv.Perm (Fin n)}
    {c : Fin n → ℕ} {e : ℤ} {f : KF n ds} (hf : IsLowestVector ds σ c e f) : f ≠ 0 := by
  intro h0
  have h := hf (permUnitary σ.symm * revUnitary n)
  rw [h0, ← mul_assoc, permUnitary_mul_symm, one_mul] at h
  exact minorMonomial_revUnitary_ne_zero c e h.symm

/-- **Reachability.** Every lowest `U(n)`-type vector of the standard module of `d ∘ π` is not
killed by some intertwiner to the standard module of `d ∘ π'`. -/
def Reach (d : Fin n → ComplexCharacterData) (σ₀ : Equiv.Perm (Fin n)) (c : Fin n → ℕ)
    (e : ℤ) (π π' : Equiv.Perm (Fin n)) : Prop :=
  ∀ f : KF n (List.ofFn (d ∘ π)), IsLowestVector (List.ofFn (d ∘ π)) (π.symm * σ₀) c e f →
    ∃ T : KF n (List.ofFn (d ∘ π)) →ₗ[ℂ] KF n (List.ofFn (d ∘ π')),
      IsComplexStandardIntertwining n (complexStandardRep n (List.ofFn (d ∘ π')))
        (complexStandardLie n (List.ofFn (d ∘ π'))) (List.ofFn (d ∘ π)) T ∧ T f ≠ 0

variable {d : Fin n → ComplexCharacterData} {σ₀ : Equiv.Perm (Fin n)} {c : Fin n → ℕ} {e : ℤ}

theorem reach_refl (π : Equiv.Perm (Fin n)) : Reach d σ₀ c e π π := fun _ hf =>
  ⟨LinearMap.id, isComplexStandardIntertwining_id n _, hf.ne_zero⟩

theorem weight_perm (hw : ∀ k, (d (σ₀ k)).weight = minorWeight c e k) (π : Equiv.Perm (Fin n))
    (k : Fin n) : ((d ∘ π) ((π.symm * σ₀) k)).weight = minorWeight c e k := by
  simp [Equiv.Perm.mul_apply, hw]

theorem reach_trans (hw : ∀ k, (d (σ₀ k)).weight = minorWeight c e k)
    {π π' π'' : Equiv.Perm (Fin n)} (h₁ : Reach d σ₀ c e π π') (h₂ : Reach d σ₀ c e π' π'') :
    Reach d σ₀ c e π π'' := by
  intro f hf
  obtain ⟨T₁, hT₁, hT₁f⟩ := h₁ f hf
  obtain ⟨f', hf', -⟩ := exists_lowestVector (d ∘ π') (π'.symm * σ₀) c e (weight_perm hw π')
  obtain ⟨α, hα⟩ := exists_smul_of_equivariant (d ∘ π) (d ∘ π') (π.symm * σ₀) (π'.symm * σ₀)
    (fun i => by simp [Equiv.Perm.mul_apply]) c e (weight_perm hw π) f hf f' hf' T₁
    (fun k f => hT₁.map_rep k f)
  obtain ⟨T₂, hT₂, hT₂f'⟩ := h₂ f' hf'
  refine ⟨T₂ ∘ₗ T₁, hT₁.comp T₂ (fun k v => hT₂.map_rep k v)
    (fun X v => hT₂.map_lie (1 ⊗ₜ X) v), ?_⟩
  have hα0 : α ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hα
    exact hT₁f hα
  rw [LinearMap.comp_apply, hα, map_smul]
  exact smul_ne_zero hα0 hT₂f'

/-- One adjacent swap towards the reversed order. -/
theorem reach_swap (hord : ∀ p q : Fin n, p ≤ q → (d q).exponent.re ≤ (d p).exponent.re)
    (hw : ∀ k, (d (σ₀ k)).weight = minorWeight c e k) (π : Equiv.Perm (Fin n)) (i j : Fin n)
    (hj : (j : ℕ) = i + 1) (hlt : π i < π j) :
    Reach d σ₀ c e π (π * Equiv.swap i j) := by
  intro f hf
  have hre : 0 ≤ (((d ∘ π) i).exponent - ((d ∘ π) j).exponent).re := by
    simp only [Function.comp_apply, Complex.sub_re, sub_nonneg]
    exact hord _ _ hlt.le
  exact exists_swap_lowest (d ∘ π) i j hj hre (π.symm * σ₀) c e (weight_perm hw π) f hf

/-- The energy `∑_p p · π(p)` of a permutation. -/
def energy (π : Equiv.Perm (Fin n)) : ℕ := ∑ p : Fin n, (p : ℕ) * (π p : ℕ)

theorem sum_split_two_nat {i j : Fin n} (hij : i ≠ j) (f : Fin n → ℕ) :
    ∑ c, f c = f i + f j + ∑ c ∈ (Finset.univ.erase i).erase j, f c := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i), add_assoc,
    ← Finset.add_sum_erase (Finset.univ.erase i) f
      (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]

theorem energy_mul_swap_lt (π : Equiv.Perm (Fin n)) (i j : Fin n) (hj : (j : ℕ) = i + 1)
    (hlt : π i < π j) : energy (π * Equiv.swap i j) < energy π := by
  have hij : i ≠ j := fun h => by rw [h] at hj; omega
  unfold energy
  rw [sum_split_two_nat hij, sum_split_two_nat hij (fun p => (p : ℕ) * (π p : ℕ))]
  have hrest : ∑ p ∈ (Finset.univ.erase i).erase j, (p : ℕ) * ((π * Equiv.swap i j) p : ℕ) =
      ∑ p ∈ (Finset.univ.erase i).erase j, (p : ℕ) * (π p : ℕ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpj : p ≠ j := (Finset.mem_erase.mp hp).1
    have hpi : p ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hpi hpj]
  rw [hrest, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
    Equiv.swap_apply_right]
  have h1 : (π i : ℕ) < π j := hlt
  have : (i : ℕ) * (π j : ℕ) + (j : ℕ) * (π i : ℕ) < (i : ℕ) * (π i : ℕ) + (j : ℕ) * (π j : ℕ) := by
    rw [hj]; nlinarith
  omega

/-- A permutation without adjacent ascents is the reversal. -/
theorem eq_revPerm_of_no_ascent (π : Equiv.Perm (Fin n))
    (h : ∀ (i j : Fin n), (j : ℕ) = i + 1 → π j < π i) : π = Fin.revPerm := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ m =>
    have hanti : StrictAnti π := by
      rw [Fin.strictAnti_iff_succ_lt]
      intro i
      exact h _ _ (by simp)
    have := Tuple.unique_antitone (f := id) (σ := π) (τ := Fin.revPerm) hanti.antitone
      (fun a b hab => by simpa using Fin.rev_le_rev.mpr hab)
    ext p
    exact congrArg Fin.val (congrFun this p)

/-- **Reaching the reversed order.** -/
theorem reach_revPerm (hord : ∀ p q : Fin n, p ≤ q → (d q).exponent.re ≤ (d p).exponent.re)
    (hw : ∀ k, (d (σ₀ k)).weight = minorWeight c e k) :
    ∀ π : Equiv.Perm (Fin n), Reach d σ₀ c e π Fin.revPerm := by
  intro π
  induction h : energy π using Nat.strong_induction_on generalizing π with
  | _ E ih =>
    by_cases hasc : ∃ i j : Fin n, (j : ℕ) = i + 1 ∧ π i < π j
    · obtain ⟨i, j, hj, hlt⟩ := hasc
      exact reach_trans hw (reach_swap hord hw π i j hj hlt)
        (ih _ (h ▸ energy_mul_swap_lt π i j hj hlt) _ rfl)
    · push Not at hasc
      have hπ : π = Fin.revPerm := eq_revPerm_of_no_ascent π fun i j hj =>
        lt_of_le_of_ne (hasc i j hj) (fun heq => by
          have := π.injective heq
          rw [this] at hj; omega)
      subst hπ
      exact reach_refl _

end Langlands.Archimedean.LowestKType
