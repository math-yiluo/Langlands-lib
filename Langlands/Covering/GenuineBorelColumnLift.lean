import Langlands.Covering.BorelWeylFactorization
import Mathlib.Data.List.OfFn

/-! # The descending column section and compatible upper unitriangular lifts -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open Langlands.GeneralLinear Langlands.Global NumberField

universe u v

variable {r : ℕ} {R : Type u} [CommRing R]

/-- The upper unitriangular matrix with strict upper entries from `X`. -/
def borelMatrixUpperUnipotent (X : Matrix (Fin r) (Fin r) R) : upperUnipotent r R :=
  unitriangularEntryEquiv.symm (fun ij => X ij.val.1 ij.val.2)

/-- The actual matrix corresponding to the block used for the column lift. -/
def borelColumnUpperUnipotent (X : Matrix (Fin r) (Fin r) R) (j : Fin r) : upperUnipotent r R :=
  ⟨blockUnipotent (Nat.add_sub_of_le j.isLt.le) (borelColumnBlock X j),
    blockUnipotent_mem_upperUnipotent _ _⟩

private theorem borelColumnUpperUnipotent_entry (X : Matrix (Fin r) (Fin r) R) (j : Fin r)
    (ij : UpperEntryPair r) :
    unitriangularEntryEquiv (borelColumnUpperUnipotent X j) ij =
      if ij.val.2 = j then X ij.val.1 ij.val.2 else 0 := by
  let h := Nat.add_sub_of_le j.isLt.le
  obtain ⟨a, ha⟩ := (blockCut h).surjective ij.val.1
  obtain ⟨b, hb⟩ := (blockCut h).surjective ij.val.2
  have hlt : blockCut h a < blockCut h b := by rw [ha, hb]; exact ij.property
  change (blockUnipotent h (borelColumnBlock X j)).val ij.val.1 ij.val.2 = _
  rw [← ha, ← hb, blockUnipotent_apply_blockCut]
  rcases a with a | a <;> rcases b with b | b
  · have hbval := blockCut_inl_val h b
    have hbne : blockCut h (Sum.inl b) ≠ j := by
      intro he
      have := congrArg Fin.val he
      rw [hbval] at this
      exact (ne_of_lt b.isLt) this
    have hab : a ≠ b := fun he => hlt.ne (congrArg (fun x => blockCut h (Sum.inl x)) he)
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply_ne hab, ite_eq_right hbne]
  · have ham : Fin.castLE j.isLt.le a = blockCut h (Sum.inl a) :=
      Fin.ext (by simp)
    have hbz : b.val = 0 ↔ blockCut h (Sum.inr b) = j := by
      rw [← Fin.val_inj, blockCut_inr_val]
      omega
    simp only [Matrix.fromBlocks_apply₁₂, borelColumnBlock, Matrix.of_apply, ham, hbz]
    split_ifs with h
    · rw [h]
    · rfl
  · have ha' := blockCut_inr_val h a
    have hb' := blockCut_inl_val h b
    change (blockCut h (Sum.inr a)).val < (blockCut h (Sum.inl b)).val at hlt
    rw [ha', hb'] at hlt
    have := b.isLt
    omega
  · have hbne : blockCut h (Sum.inr b) ≠ j := by
      intro he
      have he' := congrArg Fin.val he
      rw [blockCut_inr_val] at he'
      change (blockCut h (Sum.inr a)).val < (blockCut h (Sum.inr b)).val at hlt
      rw [blockCut_inr_val, blockCut_inr_val] at hlt
      omega
    have hab : a ≠ b := fun he => hlt.ne (congrArg (fun x => blockCut h (Sum.inr x)) he)
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.one_apply_ne hab, ite_eq_right hbne]

private theorem borelColumn_product_entry (X : Matrix (Fin r) (Fin r) R) (L : List (Fin r))
    (hL : L.Pairwise (· > ·)) (ij : UpperEntryPair r) :
    unitriangularEntryEquiv (L.map (borelColumnUpperUnipotent X)).prod ij =
      if ij.val.2 ∈ L then X ij.val.1 ij.val.2 else 0 := by
  induction L generalizing ij with
  | nil => simp [Matrix.one_apply_ne ij.2.ne]
  | cons j L ih =>
    obtain ⟨hj, hL⟩ := List.pairwise_cons.mp hL
    rw [List.map_cons, List.prod_cons, unitriangularEntryEquiv_mul,
      borelColumnUpperUnipotent_entry, ih hL]
    have hs : (∑ k : {k : Fin r // ij.1.1 < k ∧ k < ij.1.2},
        unitriangularEntryEquiv (borelColumnUpperUnipotent X j) ⟨(ij.1.1, k), k.2.1⟩ *
          unitriangularEntryEquiv (L.map (borelColumnUpperUnipotent X)).prod
            ⟨(k, ij.1.2), k.2.2⟩) = 0 := by
      apply Finset.sum_eq_zero
      intro k _
      rw [borelColumnUpperUnipotent_entry, ih hL]
      by_cases hk : k.val = j
      · have hnot : ij.val.2 ∉ L := fun hm => (not_lt_of_gt (hj _ hm)) (hk ▸ k.2.2)
        simp [hnot]
      · simp [hk]
    rw [hs, add_zero]
    simp only [List.mem_cons]
    by_cases hjj : ij.val.2 = j
    · have hnot : j ∉ L := fun hm => lt_irrefl _ (hj _ hm)
      simp [hjj, hnot]
    · simp [hjj]

/-- Decreasing column multiplication recovers the upper unitriangular matrix. -/
theorem borelColumn_product (X : Matrix (Fin r) (Fin r) R) :
    (List.ofFn fun j : Fin r => borelColumnUpperUnipotent X j.rev).prod =
      borelMatrixUpperUnipotent X := by
  let L : List (Fin r) := List.ofFn Fin.rev
  have hL : L.Pairwise (· > ·) := List.pairwise_ofFn.mpr fun _ _ h => Fin.rev_lt_rev.mpr h
  have hmem (j : Fin r) : j ∈ L := List.mem_ofFn.mpr ⟨j.rev, Fin.rev_rev j⟩
  change (List.ofFn (borelColumnUpperUnipotent X ∘ Fin.rev)).prod = _
  rw [← List.map_ofFn]
  apply unitriangularEntryEquiv.injective
  funext ij
  rw [borelColumn_product_entry X L hL, ite_eq_left (hmem _)]
  exact (congrFun ((unitriangularEntryEquiv (r := r) (R := R)).apply_symm_apply
    (fun kl => X kl.val.1 kl.val.2)) ij).symm

section Cover

variable {K : Type u} [Field K] [NumberField K] {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)

/-- A homomorphic lift agreeing with every block lift of `U`. -/
def IsCompatibleBorelLift (l : upperUnipotent r (Adeles K) →* E) : Prop :=
  ∀ {a b : ℕ} (h : a + b = r) (X : AdelicBlockUnipotent K a b),
    l ⟨blockUnipotent h (Multiplicative.toAdd X), blockUnipotent_mem_upperUnipotent h _⟩ = U.lift h X

/-- The canonical splitting is compatible with the block lifts. -/
theorem isCompatibleBorelLift_splitting {n : ℕ} (hn : 0 < n)
    (hcent : p.ker ≤ Subgroup.center E) (hpow : ∀ z ∈ p.ker, z ^ n = 1)
    (hsurj : Function.Surjective p) :
    IsCompatibleBorelLift U (borelUnipotentSplitting hcent hpow hn hsurj).val :=
  fun h X => borelUnipotentSplitting_block hn hcent hpow U hsurj h X

/-- The coordinate column lift is evaluation of any compatible homomorphic lift at the upper
unitriangular matrix with the specified entries. -/
theorem borelUnipotentLift_eq_compatible (l : upperUnipotent r (Adeles K) →* E)
    (hl : IsCompatibleBorelLift U l) (X : Matrix (Fin r) (Fin r) (Adeles K)) :
    borelUnipotentLift U X = l (borelMatrixUpperUnipotent X) := by
  have hcol (j : Fin r) : l (borelColumnUpperUnipotent X j) = borelColumnLift U X j :=
    hl _ (Multiplicative.ofAdd (borelColumnBlock X j))
  rw [← borelColumn_product X, map_list_prod, List.map_ofFn]
  unfold borelUnipotentLift
  exact congrArg List.prod (congrArg List.ofFn (funext fun j => (hcol j.rev).symm))

/-- Left invariance under the block lifts implies left invariance under the full compatible
upper unitriangular lift. -/
theorem invariant_borelLift_of_block (l : upperUnipotent r (Adeles K) →* E)
    (hl : IsCompatibleBorelLift U l) (f : E → ℂ)
    (hf : ∀ {a b : ℕ} (h : a + b = r) (X : AdelicBlockUnipotent K a b) (g : E),
      f (U.lift h X * g) = f g) (x : upperUnipotent r (Adeles K)) (g : E) : f (l x * g) = f g := by
  let X := x.val.val
  have hX : borelMatrixUpperUnipotent X = x := unitriangularEntryEquiv.symm_apply_apply x
  rw [← hX, ← borelUnipotentLift_eq_compatible U l hl, borelUnipotentLift]
  have he (L : List (Fin r)) (z : E) : f ((L.map (borelColumnLift U X)).prod * z) = f z := by
    induction L generalizing z with
    | nil => simp
    | cons j L ih =>
      rw [List.map_cons, List.prod_cons, mul_assoc, borelColumnLift, hf, ih]
  change f ((List.ofFn (borelColumnLift U X ∘ (Fin.rev : Fin r → Fin r))).prod * g) = f g
  rw [← List.map_ofFn]
  exact he _ _

/-- The intertwining integrand is computed in the chosen Weyl minus pattern using the
compatible lift. -/
theorem borelIntertwiningIntegrand_eq_compatible (l : upperUnipotent r (Adeles K) →* E)
    (hl : IsCompatibleBorelLift U l) (w : Equiv.Perm (Fin r)) (f : E → ℂ) (g : E)
    (Y : permutationInversions r w⁻¹ → Adeles K) :
    borelIntertwiningIntegrand U w f g Y = f ((s (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
      l (((unitriangularPatternEquiv (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹)).symm
        (Y ∘ (weylMinusEntryEquiv w⁻¹).symm)).val) * g) := by
  rw [borelIntertwiningIntegrand, borelUnipotentLift_eq_compatible U l hl]
  have hm : borelMatrixUpperUnipotent (weylInversionMatrix w Y) =
      ((unitriangularPatternEquiv (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹)).symm
        (Y ∘ (weylMinusEntryEquiv w⁻¹).symm)).val := by
    apply unitriangularEntryEquiv.injective
    funext ij
    rw [borelMatrixUpperUnipotent, unitriangularEntryEquiv.apply_symm_apply,
      unitriangularPatternEquiv_symm_entry]
    have he : ij.val ∈ permutationInversions r w⁻¹ ↔ weylMinusPattern w⁻¹ ij.val.1 ij.val.2 :=
      mem_permutationInversions_iff r w⁻¹ ij.val
    by_cases h : ij.val ∈ permutationInversions r w⁻¹
    · simp only [weylInversionMatrix, Matrix.of_apply, unitriangularPatternExtension,
        dite_eq_left h, dite_eq_left (he.mp h)]
      rfl
    · simp only [weylInversionMatrix, Matrix.of_apply, unitriangularPatternExtension,
        dite_eq_right h, dite_eq_right (fun h' => h (he.mpr h'))]
  rw [hm]

end Cover

end Langlands.Covering.GenuineAutomorphic
