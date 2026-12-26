import Langlands.Stabilization.Local.Archimedean.HarishChandraMap
import Langlands.Algebra.UniversalEnvelopingWordSpan
import Langlands.Algebra.NoncommutativePolarization

/-! # A family of maps of Harish-Chandra type and the enveloping filtration

For a subspace `Q` of `𝔤` and a linear map `B : Q → 𝔤`, the operators
`R_y - ad_{B y}` (`y ∈ Q`) on `U(𝔤)` define, as `Γ_σ` does, a map
`Γ_B : Sym(Q) ⊗ Sym(𝔥) → U(𝔤)`. Its value on `y^p ⊗ H` differs from `H y^p` only in lower
degree, and if `Q` and `𝔥` span `𝔤`, the elements `H y^p` fill each step of the filtration of
`U(𝔤)` modulo the previous one. -/

noncomputable section

set_option autoImplicit false

open TensorProduct Langlands.Algebra.UniversalEnveloping

namespace Langlands.Stabilization.Local.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ (L := L)
local notation "UF" => degreeFiltration ℂ L

section Polarization

/-- Polarization in the enveloping algebra: `d! x₁ ⋯ x_d` agrees with the alternating sum of
the `d`-th powers of the partial sums `∑_{i ∈ T} xᵢ` modulo the filtration step `d - 1`. -/
theorem factorial_smul_word_sub_sum_pow_mem (d : ℕ) (x : Fin d → L) :
    (d.factorial : ℂ) • word ℂ L (List.ofFn x) -
        ∑ T : Finset (Fin d), (-1 : ℤ) ^ (d - T.card) • ιU (∑ i ∈ T, x i) ^ d ∈ UF (d - 1) := by
  have hpol := Langlands.Algebra.Polarization.sum_perm_prod_eq d (fun i => ιU (x i))
  simp_rw [← map_sum] at hpol
  rw [← hpol]
  have hfac : (d.factorial : ℂ) • word ℂ L (List.ofFn x) =
      ∑ _π : Equiv.Perm (Fin d), word ℂ L (List.ofFn x) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      Nat.cast_smul_eq_nsmul]
  rw [hfac, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun π _ => ?_
  have hword : (List.ofFn fun k => ιU (x (π k))).prod = word ℂ L (List.ofFn (x ∘ π)) := by
    simp only [word, List.map_ofFn]
    rfl
  rw [hword]
  have hperm : (List.ofFn x).Perm (List.ofFn (x ∘ π)) := (Equiv.Perm.ofFn_comp_perm π x).symm
  simpa only [List.length_ofFn] using word_sub_word_mem_of_perm ℂ L hperm

end Polarization

section Maps

variable (H : LieSubalgebra ℂ L) (Q : Submodule ℂ L)

/-- The map `Tens(Q) ⊗ Sym(𝔥) → U(𝔤)`, `X₁ ⋯ Xₐ ⊗ H ↦ φ(X₁) ⋯ φ(Xₐ) H`, attached to a linear
map `φ` from `Q` to the operators on `U(𝔤)`. For `Q = 𝔮` and `φ(X) = R_{σ X} - L_X` this is
`harishChandraMap`. -/
def hcMapOf (φ : Q →ₗ[ℂ] Module.End ℂ U) :
    TensorAlgebra ℂ Q ⊗[ℂ] SymmetricAlgebra ℂ H →ₗ[ℂ] U :=
  TensorProduct.lift
    ((LinearMap.id.compl₂ (cartanEnveloping H)) ∘ₗ (TensorAlgebra.lift ℂ φ).toLinearMap)

/-- The restriction of `hcMapOf` to the symmetric tensors. -/
def hcSymMapOf (φ : Q →ₗ[ℂ] Module.End ℂ U) :
    symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H →ₗ[ℂ] U :=
  hcMapOf H Q φ ∘ₗ TensorProduct.map (symmetricTensors Q).subtype LinearMap.id

theorem harishChandraMap_eq_hcMapOf (σ : L →ₗ[ℂ] L) :
    harishChandraMap H σ =
      hcMapOf H (rootSubmodule H) (twistedCommutator σ ∘ₗ (rootSubmodule H).subtype) := rfl

theorem symmetricHarishChandraMap_eq_hcSymMapOf (σ : L →ₗ[ℂ] L) :
    symmetricHarishChandraMap H σ =
      hcSymMapOf H (rootSubmodule H) (twistedCommutator σ ∘ₗ (rootSubmodule H).subtype) := rfl

theorem hcMapOf_tmul (φ : Q →ₗ[ℂ] Module.End ℂ U) (t : TensorAlgebra ℂ Q)
    (m : SymmetricAlgebra ℂ H) :
    hcMapOf H Q φ (t ⊗ₜ m) = TensorAlgebra.lift ℂ φ t (cartanEnveloping H m) := rfl

/-- The symmetric tensor `y ⊗ ⋯ ⊗ y` (`p` factors). -/
def symPow (y : Q) (p : ℕ) : symmetricTensors Q :=
  ⟨TensorAlgebra.ι ℂ y ^ p, Submodule.subset_span ⟨(y, p), rfl⟩⟩

@[simp] theorem coe_symPow (y : Q) (p : ℕ) :
    (symPow Q y p : TensorAlgebra ℂ Q) = TensorAlgebra.ι ℂ y ^ p := rfl

theorem hcSymMapOf_symPow_tmul (φ : Q →ₗ[ℂ] Module.End ℂ U) (y : Q) (p : ℕ)
    (m : SymmetricAlgebra ℂ H) :
    hcSymMapOf H Q φ (symPow Q y p ⊗ₜ m) = (φ y ^ p) (cartanEnveloping H m) := by
  simp [hcSymMapOf, hcMapOf_tmul, map_pow, TensorAlgebra.lift_ι_apply]

/-- The operators `R_y - ad_{B y}` on `U(𝔤)`, for `y ∈ Q`. -/
def hcOperator (B : Q →ₗ[ℂ] L) : Q →ₗ[ℂ] Module.End ℂ U :=
  (LinearMap.mul ℂ U).flip ∘ₗ (ιU).toLinearMap ∘ₗ Q.subtype -
    (LinearMap.mul ℂ U - (LinearMap.mul ℂ U).flip) ∘ₗ (ιU).toLinearMap ∘ₗ B

theorem hcOperator_apply (B : Q →ₗ[ℂ] L) (y : Q) (u : U) :
    hcOperator Q B y u = u * ιU (y : L) - (ιU (B y) * u - u * ιU (B y)) := by
  simp [hcOperator]

theorem hcOperator_zero_pow_apply (y : Q) (p : ℕ) (u : U) :
    (hcOperator Q 0 y ^ p) u = u * ιU (y : L) ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, ih, hcOperator_apply]
    simp [pow_succ, mul_assoc]

theorem hcOperator_pow_mem (B : Q →ₗ[ℂ] L) (y : Q) {n : ℕ} {u : U} (hu : u ∈ UF n) (p : ℕ) :
    (hcOperator Q B y ^ p) u ∈ UF (n + p) := by
  induction p with
  | zero => simpa using hu
  | succ p ih =>
    rw [pow_succ', Module.End.mul_apply, hcOperator_apply]
    have h1 : ιU (y : L) ∈ UF 1 := by simpa using generator_mem_degreeOne ℂ L (y : L)
    have h2 : ιU (B y) ∈ UF 1 := by simpa using generator_mem_degreeOne ℂ L (B y)
    have hr : (hcOperator Q B y ^ p) u * ιU (y : L) ∈ UF (n + (p + 1)) := by
      rw [← Nat.add_assoc]; exact mul_mem_degreeFiltration ℂ L ih h1
    refine Submodule.sub_mem _ hr ?_
    have := commutator_mem_degreeFiltration ℂ L h2 ih
    rw [Nat.add_comm 1, Nat.add_sub_cancel] at this
    exact degreeFiltration_mono ℂ L (by omega) this

theorem hcOperator_pow_sub_mem (B : Q →ₗ[ℂ] L) (y : Q) {n : ℕ} {u : U} (hu : u ∈ UF n)
    (k : ℕ) : (hcOperator Q B y ^ (k + 1)) u - (hcOperator Q 0 y ^ (k + 1)) u ∈ UF (n + k) := by
  have h1 : ιU (y : L) ∈ UF 1 := by simpa using generator_mem_degreeOne ℂ L (y : L)
  have h2 : ιU (B y) ∈ UF 1 := by simpa using generator_mem_degreeOne ℂ L (B y)
  induction k with
  | zero =>
    rw [zero_add, pow_one, pow_one, hcOperator_apply, hcOperator_apply]
    simpa using commutator_mem_degreeFiltration ℂ L hu h2
  | succ k ih =>
    rw [pow_succ' (hcOperator Q B y), pow_succ' (hcOperator Q 0 y), Module.End.mul_apply,
      Module.End.mul_apply, hcOperator_apply, hcOperator_apply (B := 0)]
    have hv := hcOperator_pow_mem Q B y hu (k + 1)
    have hc := commutator_mem_degreeFiltration ℂ L h2 hv
    have hr := mul_mem_degreeFiltration ℂ L ih h1
    have key : (hcOperator Q B y ^ (k + 1)) u * ιU (y : L) -
        (ιU (B y) * (hcOperator Q B y ^ (k + 1)) u -
          (hcOperator Q B y ^ (k + 1)) u * ιU (B y)) -
        ((hcOperator Q 0 y ^ (k + 1)) u * ιU (y : L) -
          (ιU ((0 : Q →ₗ[ℂ] L) y) * (hcOperator Q 0 y ^ (k + 1)) u -
            (hcOperator Q 0 y ^ (k + 1)) u * ιU ((0 : Q →ₗ[ℂ] L) y))) =
        ((hcOperator Q B y ^ (k + 1)) u - (hcOperator Q 0 y ^ (k + 1)) u) * ιU (y : L) -
          (ιU (B y) * (hcOperator Q B y ^ (k + 1)) u -
            (hcOperator Q B y ^ (k + 1)) u * ιU (B y)) := by
      simp only [LinearMap.zero_apply, map_zero, zero_mul, mul_zero, sub_zero]
      noncomm_ring
    rw [key]
    refine Submodule.sub_mem _ ?_ ?_
    · simpa [Nat.add_assoc] using hr
    · simpa [Nat.add_comm 1, Nat.add_assoc] using hc

/-- The span of the `y^p ⊗ h₁ ⋯ h_l` with `y ∈ Q`, `hᵢ ∈ 𝔥` and `p + l ≤ N`. -/
def boundedSym (N : ℕ) : Submodule ℂ (symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H) :=
  Submodule.span ℂ {s | ∃ (y : Q) (p : ℕ) (l : List H), p + l.length ≤ N ∧
    s = symPow Q y p ⊗ₜ (l.map (SymmetricAlgebra.ι ℂ H)).prod}

theorem boundedSym_mono {M N : ℕ} (h : M ≤ N) : boundedSym H Q M ≤ boundedSym H Q N := by
  refine Submodule.span_mono ?_
  rintro _ ⟨y, p, l, hl, rfl⟩
  exact ⟨y, p, l, hl.trans h, rfl⟩

theorem cartanEnveloping_listProd (l : List H) :
    cartanEnveloping H (l.map (SymmetricAlgebra.ι ℂ H)).prod =
      symmetricAlgebraSymmetrize ℂ L ((l.map (fun h : H => (h : L))).map
        (SymmetricAlgebra.ι ℂ L)).prod := by
  simp only [cartanEnveloping, LinearMap.coe_comp, Function.comp_apply, AlgHom.toLinearMap_apply,
    map_list_prod, List.map_map]
  congr 2
  exact List.map_congr_left fun h _ => by
    simp only [Function.comp_apply]
    exact SymmetricAlgebra.lift_ι_apply _ h

theorem cartanEnveloping_listProd_mem (l : List H) :
    cartanEnveloping H (l.map (SymmetricAlgebra.ι ℂ H)).prod ∈ UF l.length := by
  rw [cartanEnveloping_listProd]
  simpa using symmetricAlgebraSymmetrize_prod_mem ℂ L (l.map fun h : H => (h : L))

theorem hcSymMapOf_mem (B : Q →ₗ[ℂ] L) {N : ℕ} {s : symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H}
    (hs : s ∈ boundedSym H Q N) : hcSymMapOf H Q (hcOperator Q B) s ∈ UF N := by
  suffices boundedSym H Q N ≤ (UF N).comap (hcSymMapOf H Q (hcOperator Q B)) from this hs
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, p, l, hl, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, hcSymMapOf_symPow_tmul]
  have := hcOperator_pow_mem Q B y (cartanEnveloping_listProd_mem H l) p
  exact degreeFiltration_mono ℂ L (by omega) this

/-- The maps `Γ_B` and `Γ_0` agree on `boundedSym N` modulo the filtration step `N - 1`. -/
theorem hcSymMapOf_sub_mem (B : Q →ₗ[ℂ] L) {N : ℕ}
    {s : symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H} (hs : s ∈ boundedSym H Q N) :
    hcSymMapOf H Q (hcOperator Q B) s - hcSymMapOf H Q (hcOperator Q 0) s ∈ UF (N - 1) := by
  suffices boundedSym H Q N ≤ (UF (N - 1)).comap
      (hcSymMapOf H Q (hcOperator Q B) - hcSymMapOf H Q (hcOperator Q 0)) from this hs
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨y, p, l, hl, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, hcSymMapOf_symPow_tmul]
  cases p with
  | zero => simp
  | succ k =>
    have := hcOperator_pow_sub_mem Q B y (cartanEnveloping_listProd_mem H l) k
    exact degreeFiltration_mono ℂ L (by omega) this

/-- The average `(1/d!) ∑_T (-1)^{d - |T|} (∑_{i ∈ T} xᵢ)^d` of powers in `U(𝔤)`. -/
def polarAvg (d : ℕ) (x : Fin d → Q) : U :=
  ((d.factorial : ℂ)⁻¹) • ∑ T : Finset (Fin d),
    (-1 : ℤ) ^ (d - T.card) • ιU ((∑ i ∈ T, x i : Q) : L) ^ d

theorem polarAvg_zero (x : Fin 0 → Q) : polarAvg Q 0 x = 1 := by
  simp [polarAvg]

theorem word_sub_polarAvg_mem (d : ℕ) (x : Fin d → Q) :
    word ℂ L (List.ofFn fun i => (x i : L)) - polarAvg Q d x ∈ UF (d - 1) := by
  have h := factorial_smul_word_sub_sum_pow_mem d (fun i => (x i : L))
  have hne : (d.factorial : ℂ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
  have := Submodule.smul_mem _ ((d.factorial : ℂ)⁻¹) h
  rw [smul_sub, smul_smul, inv_mul_cancel₀ hne, one_smul] at this
  simpa [polarAvg, Submodule.coe_sum] using this

theorem mul_sub_mul_mem {i j : ℕ} {a a' b b' : U} (ha' : a' ∈ UF i) (hb : b ∈ UF j)
    (haa : a - a' ∈ UF (i - 1)) (hbb : b - b' ∈ UF (j - 1)) (hi : i = 0 → a = a')
    (hj : j = 0 → b = b') : a * b - a' * b' ∈ UF (i + j - 1) := by
  have heq : a * b - a' * b' = (a - a') * b + a' * (b - b') := by noncomm_ring
  rw [heq]
  refine Submodule.add_mem _ ?_ ?_
  · cases i with
    | zero => simp [hi rfl]
    | succ i =>
      have := mul_mem_degreeFiltration ℂ L haa hb
      exact degreeFiltration_mono ℂ L (by omega) this
  · cases j with
    | zero => simp [hj rfl]
    | succ j =>
      have := mul_mem_degreeFiltration ℂ L ha' hbb
      exact degreeFiltration_mono ℂ L (by omega) this

theorem word_mem_map_sup (lh : List H) (lq : List Q) :
    word ℂ L (lh.map (fun h : H => (h : L)) ++ lq.map (fun y : Q => (y : L))) ∈
      (boundedSym H Q (lh.length + lq.length)).map (hcSymMapOf H Q (hcOperator Q 0)) ⊔
        UF (lh.length + lq.length - 1) := by
  set m := (lh.map (SymmetricAlgebra.ι ℂ H)).prod with hm
  set d := lq.length with hd
  let x : Fin d → Q := lq.get
  let s : symmetricTensors Q ⊗[ℂ] SymmetricAlgebra ℂ H :=
    ((d.factorial : ℂ)⁻¹) • ∑ T : Finset (Fin d),
      (-1 : ℤ) ^ (d - T.card) • (symPow Q (∑ i ∈ T, x i) d ⊗ₜ m)
  have hs : s ∈ boundedSym H Q (lh.length + lq.length) := by
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun T _ => ?_)
    refine Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ?_)
    exact ⟨∑ i ∈ T, x i, d, lh, by omega, rfl⟩
  have hΓ : hcSymMapOf H Q (hcOperator Q 0) s = cartanEnveloping H m * polarAvg Q d x := by
    simp only [s, polarAvg, mul_smul_comm, Finset.mul_sum]
    rw [LinearMap.map_smul, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [map_zsmul, hcSymMapOf_symPow_tmul, hcOperator_zero_pow_apply]
  have hword : word ℂ L (lh.map (fun h : H => (h : L)) ++ lq.map (fun y : Q => (y : L))) =
      word ℂ L (lh.map (fun h : H => (h : L))) * word ℂ L (List.ofFn fun i => (x i : L)) := by
    have : (List.ofFn fun i => (x i : L)) = lq.map (fun y : Q => (y : L)) := by
      rw [show (fun i => (x i : L)) = (fun y : Q => (y : L)) ∘ lq.get from rfl,
        ← List.map_ofFn, List.ofFn_get]
    rw [this]
    simp only [word, List.map_append, List.prod_append]
  have hmem := mul_sub_mul_mem (i := lh.length) (j := d)
    (a := word ℂ L (lh.map (fun h : H => (h : L)))) (a' := cartanEnveloping H m)
    (b := word ℂ L (List.ofFn fun i => (x i : L))) (b' := polarAvg Q d x)
    (cartanEnveloping_listProd_mem H lh)
    (by simpa using word_mem_degreeFiltration ℂ L (List.ofFn fun i => (x i : L)))
    (by
      rw [hm, cartanEnveloping_listProd, ← neg_sub]
      refine Submodule.neg_mem _ ?_
      simpa using symmetricAlgebraSymmetrize_prod_sub_word_mem ℂ L
        (lh.map fun h : H => (h : L)))
    (word_sub_polarAvg_mem Q d x)
    (by
      intro h0
      obtain rfl : lh = [] := List.eq_nil_of_length_eq_zero h0
      simp [hm, cartanEnveloping])
    (by
      intro h0
      have hx : ∀ (e : ℕ) (y : Fin e → Q), e = 0 → word ℂ L (List.ofFn fun i => (y i : L)) =
          polarAvg Q e y := by
        intro e y he
        subst he
        simp [polarAvg_zero]
      exact hx d x h0)
  rw [hword]
  refine Submodule.mem_sup.mpr ⟨cartanEnveloping H m * polarAvg Q d x, ?_, _, hmem, by abel⟩
  exact ⟨s, hs, hΓ⟩

/-- If `Q` and `𝔥` span `𝔤`, then each step `U_N` of the filtration of `U(𝔤)` lies in the image
of `boundedSym N` under `Γ_0` plus `U_{N-1}`. -/
theorem degreeFiltration_le_map_sup
    (hspan : Submodule.span ℂ ((Q : Set L) ∪ (H : Set L)) = ⊤) (N : ℕ) :
    UF N ≤ (boundedSym H Q N).map (hcSymMapOf H Q (hcOperator Q 0)) ⊔ UF (N - 1) := by
  classical
  rw [← span_boundedWords_eq_degreeFiltration ℂ L _ hspan N]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, hlen, rfl⟩
  rcases Nat.lt_or_eq_of_le hlen with hlt | heq
  · exact Submodule.mem_sup_right
      (degreeFiltration_mono ℂ L (by omega) (word_mem_degreeFiltration ℂ L l))
  subst heq
  let p : L → Bool := fun x => decide (x ∈ H)
  have hperm : l.Perm (l.filter p ++ l.filter fun x => !p x) :=
    (List.filter_append_perm p l).symm
  have hH : ∀ x ∈ l.filter p, x ∈ H := by
    intro x hx
    simpa [p] using (List.mem_filter.mp hx).2
  have hQ : ∀ x ∈ l.filter (fun x => !p x), x ∈ Q := by
    intro x hx
    obtain ⟨hxl, hxp⟩ := List.mem_filter.mp hx
    have hxH : x ∉ H := by simpa [p] using hxp
    rcases hl x hxl with h | h
    · exact h
    · exact absurd h hxH
  let lh : List H := (l.filter p).pmap (fun x hx => ⟨x, hx⟩) hH
  let lq : List Q := (l.filter fun x => !p x).pmap (fun x hx => ⟨x, hx⟩) hQ
  have hlh : lh.map (fun h : H => (h : L)) = l.filter p := by
    simp [lh, List.map_pmap]
  have hlq : lq.map (fun y : Q => (y : L)) = l.filter fun x => !p x := by
    simp [lq, List.map_pmap]
  have hlen' : lh.length + lq.length = l.length := by
    have h1 : lh.length = (l.filter p).length := by rw [← hlh, List.length_map]
    have h2 : lq.length = (l.filter fun x => !p x).length := by rw [← hlq, List.length_map]
    rw [h1, h2, ← List.length_append]
    exact hperm.length_eq.symm
  have hw := word_mem_map_sup H Q lh lq
  rw [hlen', hlh, hlq] at hw
  have hdiff := word_sub_word_mem_of_perm ℂ L hperm
  have : word ℂ L l = (word ℂ L l - word ℂ L (l.filter p ++ l.filter fun x => !p x)) +
      word ℂ L (l.filter p ++ l.filter fun x => !p x) := by abel
  rw [this]
  exact Submodule.add_mem _ (Submodule.mem_sup_right hdiff) hw

end Maps

end Langlands.Stabilization.Local.Archimedean
