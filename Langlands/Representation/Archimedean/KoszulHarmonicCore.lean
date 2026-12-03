import Langlands.Representation.Archimedean.FormWeightProjection

/-!
# Values of harmonic forms with coefficients in a regular weight family

Let `f` satisfy `IsRegularWeightFamily f l` on a finite-dimensional complex inner product
space `W`. Let `A ⊆ Fin n` and let `g` be an alternating `W`-valued function of `r` index pairs
supported on `A × Aᶜ`. If `g` satisfies the equations of `IsGLFamily.kostantOp_formOp_eq`,
then every value `g y` lies in `isoSum A f l r`, the sum of the block isotypic subspaces of the
highest weights `l ∘ π` with `∑_{a ∈ A} (ρ^A_a - ρ_{π a}) = r`, where `ρ^A = blockRank A` and
`ρ = blockRank univ` (`IsRegularWeightFamily.mem_isoSum_of_harmonic`). Two such sums for `A`
and its complement `Aᶜ` meet only in `0` unless `r + t = |A| |Aᶜ|`
(`IsRegularWeightFamily.eq_zero_of_mem_isoSum_compl`).

By Kostant's identity the operator `kostantOp A Δ` acts on `g` by the Casimir value
`c = blockValue univ l`, and the weight projections commute with this operator. On a
component of weight `μ` it acts by `blockValue A μ` plus twice the sum of the products of a
lowering and a raising operator of the blocks. When `blockValue A μ = c`, positivity of
`formInner` forces the raising operators to kill the component. The equality case of the
sum-of-squares bound for majorized weights then makes each nonzero value of that component a
block highest weight vector of weight `l ∘ π`. For `blockValue A μ ≠ c`, the component is a
linear combination of lowering operators applied to raised forms. Induction on the weight
depth puts the values of this combination in `isoSum`.
-/

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Archimedean

open Finset Function

/-! ## Alternating forms vanish on repeated arguments -/

section Alt

variable {n r : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem IsAltForm.apply_eq_zero_of_not_injective {g : (Fin r → Fin n × Fin n) → V}
    (hg : IsAltForm g) {y : Fin r → Fin n × Fin n} (hy : ¬ Injective y) : g y = 0 := by
  obtain ⟨m, m', hmm', hne⟩ := Function.not_injective_iff.mp hy
  have hy' : y ∘ Equiv.swap m m' = y := by
    funext k
    simp only [comp_apply, Equiv.swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hmm']
    · rw [h2, hmm']
    · rfl
  have h := hg (Equiv.swap m m') y
  rw [hy', Equiv.Perm.sign_swap hne] at h
  have h' : g y = -g y := by simpa using h
  have h2 : (2 : ℂ) • g y = 0 := by
    rw [two_smul]
    nth_rw 2 [h']
    exact add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left two_ne_zero

end Alt

/-! ## Isotypic sums -/

section IsoSum

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {e : Fin n → Fin n → Module.End ℂ V}

/-- The sum of the block isotypic subspaces `blockIsotypic A e (l ∘ π)` over the permutations `π`
with `∑_{a ∈ A} (ρ^A_a - ρ_{π a}) = r`, where `ρ^A = blockRank A` and `ρ = blockRank univ`. -/
def isoSum (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V) (l : Fin n → ℤ) (r : ℕ) :
    Submodule ℂ V :=
  ⨆ (π : Equiv.Perm (Fin n))
    (_ : ∑ a ∈ A, ((blockRank A a : ℤ) - blockRank univ (π a)) = r),
    blockIsotypic A e (l ∘ π)

theorem mem_isoSum_of_mem_hwSpace {A : Finset (Fin n)} {l : Fin n → ℤ} {r : ℕ}
    (π : Equiv.Perm (Fin n))
    (hπ : ∑ a ∈ A, ((blockRank A a : ℤ) - blockRank univ (π a)) = r) {v : V}
    (hv : v ∈ hwSpace A e (l ∘ π)) : v ∈ isoSum A e l r :=
  Submodule.mem_iSup_of_mem π (Submodule.mem_iSup_of_mem hπ (le_lowerSpan hv))

/-- The isotypic sums are stable under the operators of the blocks. -/
theorem IsGLFamily.apply_mem_isoSum (he : IsGLFamily e) {A : Finset (Fin n)} {l : Fin n → ℤ}
    {r : ℕ} {v : V} (hv : v ∈ isoSum A e l r) {i j : Fin n} (hij : SameBlock A i j) :
    e i j v ∈ isoSum A e l r := by
  have hle : isoSum A e l r ≤ (isoSum A e l r).comap (e i j) := by
    refine iSup₂_le fun π hπ x hx => ?_
    rw [Submodule.mem_comap]
    exact Submodule.mem_iSup_of_mem π (Submodule.mem_iSup_of_mem hπ
      (apply_mem_lowerSpan he (hwSpace_stable _) hx hij))
  exact hle hv

theorem sameBlock_compl (A : Finset (Fin n)) (i j : Fin n) :
    SameBlock Aᶜ i j ↔ SameBlock A i j := by
  simp only [SameBlock, mem_compl, not_iff_not]

theorem lowerIter_compl (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V)
    (U : Submodule ℂ V) (k : ℕ) : lowerIter Aᶜ e U k = lowerIter A e U k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [lowerIter, ih, sameBlock_compl]

/-- The block isotypic subspaces of `A` and of its complement agree. -/
theorem blockIsotypic_compl (A : Finset (Fin n)) (e : Fin n → Fin n → Module.End ℂ V)
    (ν : Fin n → ℤ) : blockIsotypic Aᶜ e ν = blockIsotypic A e ν := by
  simp only [blockIsotypic, lowerSpan, lowerIter_compl, hwSpace, sameBlock_compl]

end IsoSum

/-! ## Sums over forms -/

section FormInner

variable {n r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]

theorem formInner_sum_right {κ : Type*} (s : Finset κ) (g : (Fin r → Fin n × Fin n) → W)
    (h : κ → (Fin r → Fin n × Fin n) → W) :
    formInner g (∑ p ∈ s, h p) = ∑ p ∈ s, formInner g (h p) := by
  simp only [formInner, Finset.sum_apply, inner_sum]
  exact sum_comm

theorem formInner_zero_right (g : (Fin r → Fin n × Fin n) → W) : formInner g 0 = 0 := by
  simp [formInner]

end FormInner

/-! ## Extremal weights -/

section Regular

variable {n r : ℕ} {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [FiniteDimensional ℂ W] {f : Fin n → Fin n → Module.End ℂ W} {l : Fin n → ℤ}

theorem strictAnti_add_blockRank (hl : StrictAnti l) :
    StrictAnti fun i => l i + (blockRank univ i : ℤ) := by
  refine hl.add_antitone fun i j hij => ?_
  have h : (i : ℕ) ≤ j := hij
  show (blockRank univ j : ℤ) ≤ blockRank univ i
  rw [blockRank_univ, blockRank_univ]
  exact Nat.cast_le.mpr (by omega)

/-- **Extremal weights.** Let `g` be an alternating form of weight `μ` supported on the pairs
`(a, b)`, `a ∈ A`, `b ∉ A`, with `blockValue A μ = blockValue univ l`. If `g y ≠ 0`, then
`μ + ⟨y⟩ = l ∘ π` and `ρ^A - ⟨y⟩ = ρ ∘ π` for a permutation `π`. -/
theorem IsRegularWeightFamily.exists_perm_of_apply_ne_zero (hf : IsRegularWeightFamily f l)
    {A : Finset (Fin n)} {μ : Fin n → ℤ} {g : (Fin r → Fin n × Fin n) → W}
    (hg : g ∈ wt (fun i j => formOp f i j) μ) (ha : IsAltForm g) (hs : IsBlockSupported A g)
    (hb : blockValue A μ = blockValue univ l) {y : Fin r → Fin n × Fin n} (hy : g y ≠ 0) :
    ∃ π : Equiv.Perm (Fin n), μ + tupleWeight y = l ∘ π ∧
      (fun i => (blockRank A i : ℤ) - tupleWeight y i) =
        (fun i => (blockRank univ i : ℤ)) ∘ π := by
  have hinj : Injective y := by
    by_contra h
    exact hy (ha.apply_eq_zero_of_not_injective h)
  have hP : ∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A := by
    intro k
    by_contra h
    exact hy (hs y k h)
  have hν := isMajorizedBy_of_mem_wt hf.gl hf.unitary hf.wtDom_eq_top
    (mem_wt_formOp_iff.mp hg y) hy
  have hκ := isMajorizedBy_blockRank_sub_tupleWeight A y hinj hP
  have hmain := sum_sq_le_and_eq_of_isMajorizedBy (strictAnti_add_blockRank hf.strictAnti) hν hκ
  have hsum : ∑ i, μ i = ∑ i, l i := by
    have h1 := hν.2
    simp only [Pi.add_apply, sum_add_distrib, sum_univ_tupleWeight, add_zero] at h1
    exact h1
  have hsq : ∑ i, (μ i + blockRank A i) ^ 2 = ∑ i, (l i + blockRank univ i) ^ 2 := by
    rw [sum_sq_add_blockRank, sum_sq_add_blockRank, hsum]
    unfold blockValue at hb
    rw [hb]
  refine hmain.2 ?_
  calc _ = ∑ i, (μ i + blockRank A i) ^ 2 :=
        sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    _ = _ := hsq

/-- Two nonzero values of a form as in `exists_perm_of_apply_ne_zero` have arguments of the same
weight. -/
theorem IsRegularWeightFamily.tupleWeight_eq_of_apply_ne_zero (hf : IsRegularWeightFamily f l)
    {A : Finset (Fin n)} {μ : Fin n → ℤ} {g : (Fin r → Fin n × Fin n) → W}
    (hg : g ∈ wt (fun i j => formOp f i j) μ) (ha : IsAltForm g) (hs : IsBlockSupported A g)
    (hb : blockValue A μ = blockValue univ l) {y y' : Fin r → Fin n × Fin n} (hy : g y ≠ 0)
    (hy' : g y' ≠ 0) : tupleWeight y = tupleWeight y' := by
  obtain ⟨π, h1, h2⟩ := hf.exists_perm_of_apply_ne_zero hg ha hs hb hy
  obtain ⟨π', h1', h2'⟩ := hf.exists_perm_of_apply_ne_zero hg ha hs hb hy'
  have hinj := (strictAnti_add_blockRank hf.strictAnti).injective
  have hπ : π = π' := by
    refine Equiv.ext fun i => hinj ?_
    have e1 := congrFun h1 i
    have e2 := congrFun h2 i
    have e1' := congrFun h1' i
    have e2' := congrFun h2' i
    simp only [Pi.add_apply, comp_apply] at e1 e2 e1' e2' ⊢
    linarith
  subst hπ
  funext i
  have e1 := congrFun h1 i
  have e1' := congrFun h1' i
  simp only [Pi.add_apply, comp_apply] at e1 e1'
  linarith

/-- **Highest weight forms.** Let `g` be alternating of weight `μ`, supported on `A × Aᶜ`,
with `blockValue A μ = blockValue univ l`. If the raising operators `Δ_{ij}`, `i < j` in
the same block, kill `g`, then every value `g y` belongs to `isoSum A f l r`. Each nonzero
value is a block highest weight vector of a weight `l ∘ π` with
`∑_{a ∈ A} (ρ^A_a - ρ_{π a}) = r`. -/
theorem IsRegularWeightFamily.apply_mem_isoSum_of_raising (hf : IsRegularWeightFamily f l)
    {A : Finset (Fin n)} {μ : Fin n → ℤ} {g : (Fin r → Fin n × Fin n) → W}
    (hg : g ∈ wt (fun i j => formOp f i j) μ) (ha : IsAltForm g) (hs : IsBlockSupported A g)
    (hb : blockValue A μ = blockValue univ l)
    (hr : ∀ i j, SameBlock A i j → i < j → formOp f i j g = 0) (y : Fin r → Fin n × Fin n) :
    g y ∈ isoSum A f l r := by
  by_cases hy : g y = 0
  · rw [hy]
    exact zero_mem _
  obtain ⟨π, h1, h2⟩ := hf.exists_perm_of_apply_ne_zero hg ha hs hb hy
  have hP : ∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A := fun k => by
    by_contra h
    exact hy (hs y k h)
  refine mem_isoSum_of_mem_hwSpace π ?_ ?_
  · have hπ : ∀ a, (blockRank A a : ℤ) - blockRank univ (π a) = tupleWeight y a := fun a => by
      have := congrFun h2 a
      simp only [comp_apply] at this
      linarith
    simp only [hπ]
    exact sum_tupleWeight_of_forall A y hP
  · rw [mem_hwSpace]
    refine ⟨?_, fun i j hij hlt => ?_⟩
    · rw [← h1]
      exact mem_wt_formOp_iff.mp hg y
    · have hne : rootVec i j ≠ 0 := rootVec_ne_zero (ne_of_lt hlt)
      have hz : ∀ m, slotOp i j (fun α => g (update y m α)) (y m) = 0 := by
        intro m
        rw [← slotOp_zero (X := W) i j (y m)]
        refine slotOp_congr (fun h => ?_) (fun h => ?_)
        · show g (update y m ((y m).1, j)) = 0
          by_contra h0
          have he := hf.tupleWeight_eq_of_apply_ne_zero hg ha hs hb h0 hy
          rw [tupleWeight_update, h, ← sub_eq_zero] at he
          apply hne
          rw [← rootVec_sub_rootVec_left (y m).1 i j, ← he]
          abel
        · show g (update y m (i, (y m).2)) = 0
          by_contra h0
          have he := hf.tupleWeight_eq_of_apply_ne_zero hg ha hs hb h0 hy
          rw [tupleWeight_update, h, ← sub_eq_zero] at he
          apply hne
          rw [← rootVec_sub_rootVec_right i j (y m).2, ← he]
          abel
      have h0 := congrFun (hr i j hij hlt) y
      rw [formOp_apply, Pi.zero_apply] at h0
      simpa only [hz, sum_const_zero, add_zero] using h0

/-- **Depth induction.** An alternating form of weight `μ` supported on `A × Aᶜ` on which
`kostantOp A Δ` acts by the Casimir value has all its values in `isoSum A f l r`.
The proof inducts on `N` in the bound for `weightDepth μ`, which decreases under raising
operators. -/
theorem IsRegularWeightFamily.apply_mem_isoSum_of_depth (hf : IsRegularWeightFamily f l)
    (A : Finset (Fin n)) (N : ℕ) :
    ∀ (μ : Fin n → ℤ) (g : (Fin r → Fin n × Fin n) → W),
      weightDepth μ < -(∑ ν ∈ formBox l r, |weightDepth ν|) + N →
      g ∈ wt (fun i j => formOp f i j) μ → IsAltForm g → IsBlockSupported A g →
      kostantOp A (fun i j => formOp f i j) g = (blockValue univ l : ℂ) • g →
      ∀ y, g y ∈ isoSum A f l r := by
  induction N with
  | zero =>
    intro μ g hd hg _ _ _ y
    by_contra hy
    have hy0 : g y ≠ 0 := fun h => hy (h ▸ zero_mem _)
    have hμ := hf.mem_formBox_of_apply_ne_zero hg hy0
    have h1 := single_le_sum (f := fun ν => |weightDepth ν|) (fun ν _ => abs_nonneg _) hμ
    have h2 := neg_abs_le (weightDepth μ)
    simp only [CharP.cast_eq_zero, add_zero] at hd
    linarith
  | succ N ih =>
    intro μ g hd hg ha hs hL y
    have hgl := isGLFamily_formOp (r := r) hf.gl
    have hraise : ∀ i j, SameBlock A i j → i < j → ∀ y, formOp f i j g y ∈ isoSum A f l r := by
      intro i j hij hlt
      refine ih (μ + rootVec i j) (formOp f i j g) ?_ (hgl.apply_mem_wt hg i j) (ha.formOp i j)
        (hs.formOp hij) ?_
      · rw [weightDepth_add, weightDepth_rootVec]
        have : (i : ℕ) < j := hlt
        push_cast at hd ⊢
        omega
      · have hc := congrArg (fun T => T g) (hgl.commute_kostantOp A hij).eq
        simp only [Module.End.mul_apply] at hc
        rw [← hc, hL, map_smul]
    obtain ⟨S, hS⟩ : ∃ S : (Fin r → Fin n × Fin n) → W, S = ∑ i, ∑ j,
        (if SameBlock A i j ∧ i < j then formOp f j i (formOp f i j g) else 0) := ⟨_, rfl⟩
    have hK : (blockValue univ l : ℂ) • g = (blockValue A μ : ℂ) • g + (2 : ℂ) • S := by
      rw [← hL, hS]
      exact hgl.kostantOp_apply_of_mem_wt A hg
    by_cases hbc : blockValue A μ = blockValue univ l
    · -- the highest weight case
      have hS0 : S = 0 := by
        rw [hbc] at hK
        exact (smul_eq_zero.mp (left_eq_add.mp hK)).resolve_left two_ne_zero
      have hinner : ∑ p ∈ univ.filter (fun p : Fin n × Fin n => SameBlock A p.1 p.2 ∧ p.1 < p.2),
          formInner (formOp f p.1 p.2 g) (formOp f p.1 p.2 g) = 0 := by
        rw [sum_filter, Fintype.sum_prod_type]
        have h0 := congrArg (formInner g) hS0
        rw [formInner_zero_right, hS, formInner_sum_right] at h0
        refine Eq.trans (sum_congr rfl fun i _ => ?_) h0
        rw [formInner_sum_right]
        refine sum_congr rfl fun j _ => ?_
        split_ifs
        · exact formInner_formOp hf.unitary j i g (formOp f i j g)
        · exact (formInner_zero_right g).symm
      have hz := eq_zero_of_sum_formInner_self _ _ hinner
      exact hf.apply_mem_isoSum_of_raising hg ha hs hbc
        (fun i j hij hlt => hz (i, j) (mem_filter.mpr ⟨mem_univ _, hij, hlt⟩)) y
    · -- the values of `g` are lowered raised values
      have hSy : ∀ y, S y ∈ isoSum A f l r := by
        intro y
        rw [hS, Finset.sum_apply]
        refine Submodule.sum_mem _ fun i _ => ?_
        rw [Finset.sum_apply]
        refine Submodule.sum_mem _ fun j _ => ?_
        split_ifs with hij
        · rw [formOp_apply]
          exact Submodule.add_mem _ (hf.gl.apply_mem_isoSum (hraise i j hij.1 hij.2 y) hij.1.symm)
            (Submodule.sum_mem _ fun m _ => slotOp_mem _ j i (fun α => hraise i j hij.1 hij.2 _) _)
        · simp
      have hcb : (blockValue univ l : ℂ) - blockValue A μ ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast Ne.symm hbc
      have hg' : g = ((blockValue univ l : ℂ) - blockValue A μ)⁻¹ • (2 : ℂ) • S := by
        rw [← sub_eq_iff_eq_add', ← sub_smul] at hK
        rw [← hK, smul_smul, inv_mul_cancel₀ hcb, one_smul]
      rw [hg', Pi.smul_apply, Pi.smul_apply]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (hSy y))

/-- An alternating form supported on pairs in `A × Aᶜ` on which `kostantOp A Δ` acts by the
Casimir value has all its values in `isoSum A f l r`. -/
theorem IsRegularWeightFamily.apply_mem_isoSum_of_kostantOp (hf : IsRegularWeightFamily f l)
    {A : Finset (Fin n)} {g : (Fin r → Fin n × Fin n) → W} (ha : IsAltForm g)
    (hs : IsBlockSupported A g)
    (hL : kostantOp A (fun i j => formOp f i j) g = (blockValue univ l : ℂ) • g)
    (y : Fin r → Fin n × Fin n) : g y ∈ isoSum A f l r := by
  rw [← hf.sum_formProj g, Finset.sum_apply]
  refine Submodule.sum_mem _ fun μ _ => ?_
  refine hf.apply_mem_isoSum_of_depth A
    ((weightDepth μ + ∑ ν ∈ formBox l r, |weightDepth ν|).toNat + 1) μ (formProj f μ g) ?_
    (formProj_mem_wt μ g) (ha.formProj μ) (hs.formProj μ) ?_ y
  · omega
  · have hc := congrArg (fun T => T g) (hf.gl.commute_formProj_kostantOp hf.unitary μ A).eq
    simp only [Module.End.mul_apply] at hc
    rw [← hc, hL, map_smul]

/-- **Values of harmonic forms.** Let `g` be an alternating form supported on `A × Aᶜ`.
If the Koszul differential on this block (`hd`) and the algebraic contraction with `f_{ba}`
in every slot (`hd'`) vanish, every value of `g` lies in `isoSum A f l r`. -/
theorem IsRegularWeightFamily.mem_isoSum_of_harmonic (hf : IsRegularWeightFamily f l)
    {A : Finset (Fin n)} {g : (Fin r → Fin n × Fin n) → W} (ha : IsAltForm g)
    (hs : IsBlockSupported A g)
    (hd : ∀ a b, a ∈ A → b ∉ A → ∀ y : Fin r → Fin n × Fin n,
      (∀ k, (y k).1 ∈ A ∧ (y k).2 ∉ A) →
        f a b (g y) = ∑ k, f (y k).1 (y k).2 (g (update y k (a, b))))
    (hd' : ∀ (y : Fin r → Fin n × Fin n) (k : Fin r),
      ∑ a, ∑ b, (if a ∈ A ∧ b ∉ A then f b a (g (update y k (a, b))) else 0) = 0)
    (y : Fin r → Fin n × Fin n) : g y ∈ isoSum A f l r :=
  hf.apply_mem_isoSum_of_kostantOp ha hs (hf.gl.kostantOp_formOp_eq A hf.casimir ha hs hd hd') y

omit [FiniteDimensional ℂ W] in
/-- **Degree constraint.** A vector in `isoSum A f l r` and in `isoSum Aᶜ f l t` vanishes unless
`r + t = |A| |Aᶜ|`. -/
theorem IsRegularWeightFamily.eq_zero_of_mem_isoSum_compl (hf : IsRegularWeightFamily f l)
    {A : Finset (Fin n)} {r t : ℕ} (hrt : r + t ≠ #A * #Aᶜ) {x : W}
    (hx : x ∈ isoSum A f l r) (hx' : x ∈ isoSum Aᶜ f l t) : x = 0 := by
  have hortho : isoSum A f l r ⟂ isoSum Aᶜ f l t := by
    unfold isoSum
    refine Submodule.isOrtho_iSup_left.mpr fun π => Submodule.isOrtho_iSup_left.mpr fun hπ => ?_
    refine Submodule.isOrtho_iSup_right.mpr fun π' =>
      Submodule.isOrtho_iSup_right.mpr fun hπ' => ?_
    rw [blockIsotypic_compl]
    refine Submodule.isOrtho_iff_inner_eq.mpr fun u hu v hv =>
      inner_eq_zero_of_mem_blockIsotypic hf.gl hf.unitary ?_ hu hv
    intro heq
    have hππ' : π = π' := Equiv.ext fun i => hf.strictAnti.injective (congrFun heq i)
    subst hππ'
    apply hrt
    have key := sum_blockRank_add_sum_blockRank_compl A
    have hsum : ∑ k, ((blockRank univ (π k) : ℕ) : ℤ) = ∑ k ∈ range n, (k : ℤ) := by
      rw [Equiv.sum_comp π (fun k => ((blockRank univ k : ℕ) : ℤ))]
      exact sum_comp_blockRank univ (fun k => (k : ℤ))
    have hsplit : ∑ a ∈ A, ((blockRank univ (π a) : ℕ) : ℤ) +
        ∑ a ∈ Aᶜ, ((blockRank univ (π a) : ℕ) : ℤ) = ∑ a, ((blockRank univ (π a) : ℕ) : ℤ) :=
      sum_add_sum_compl A _
    rw [sum_sub_distrib] at hπ hπ'
    push_cast at key
    have : ((r + t : ℕ) : ℤ) = ((#A * #Aᶜ : ℕ) : ℤ) := by
      push_cast
      linarith
    exact_mod_cast this
  exact inner_self_eq_zero.mp (hortho.inner_eq hx hx')

end Regular

end Langlands.Archimedean
