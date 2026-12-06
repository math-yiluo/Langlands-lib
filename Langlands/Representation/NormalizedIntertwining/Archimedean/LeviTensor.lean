import Langlands.Representation.NormalizedIntertwining.Archimedean.Basic

/-!
# Product functions on a block Levi and blockwise operators

For a block shape `B` of `N` and the block Levi `M = GL_{N_1}(F) × ⋯ × GL_{N_r}(F)`, this file
studies the spans of product functions `m ↦ ∏ i, w_i(m_i)` on `M`, the operators that apply a
linear map of functions on `GL_{N_i}(F)` in the `i`-th variable, and their composite
`⊗_i L_i`, which sends `∏ i, w_i(m_i)` to `∏ i, (L_i w_i)(m_i)`. It proves that a function all
of whose partial functions lie in finite-dimensional spaces `A_i` is a sum of products of
elements of the `A_i`, and deduces that the vectors of `π_1 ⊗ ⋯ ⊗ π_r` (the Library's
`leviProduct`) that are finite under `K_M = ∏ i, K_i` are sums of products of `K_i`-finite
vectors. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

namespace LeviTensor

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

/-! ### Product functions and their spans -/

/-- The product function `m ↦ ∏ i, w i (m i)` on the block Levi. -/
def prodFun (w : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F → ℂ) :
    B.Levi F → ℂ :=
  fun m => ∏ i, w i (m i)

/-- The span of the product functions whose `i`-th factor lies in `U i`. -/
def leviSpan (U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)) :
    Submodule ℂ (B.Levi F → ℂ) :=
  Submodule.span ℂ {φ | ∃ v : ∀ i, U i,
    φ = prodFun fun i => (v i : Langlands.GeneralLinear (B.size i) F → ℂ)}

theorem leviProduct_eq_leviSpan (π : Blocks F B) :
    leviProduct π = leviSpan fun i => (π i).space :=
  rfl

theorem prodFun_mem_leviSpan
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {w : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F → ℂ} (hw : ∀ i, w i ∈ U i) :
    prodFun w ∈ leviSpan U :=
  Submodule.subset_span ⟨fun i => ⟨w i, hw i⟩, rfl⟩

theorem leviSpan_mono
    {U U' : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (h : ∀ i, U i ≤ U' i) : leviSpan U ≤ leviSpan U' := by
  refine Submodule.span_mono ?_
  rintro _ ⟨v, rfl⟩
  exact ⟨fun i => ⟨v i, h i (v i).2⟩, rfl⟩

/-- A property of functions on the Levi that holds for the products with factors in `U i` and
is stable under linear combinations holds on `leviSpan U`. -/
theorem leviSpan_induction
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {p : (B.Levi F → ℂ) → Prop}
    (hprod : ∀ w : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F → ℂ,
      (∀ i, w i ∈ U i) → p (prodFun w))
    (hzero : p 0) (hadd : ∀ φ ψ, p φ → p ψ → p (φ + ψ)) (hsmul : ∀ (c : ℂ) φ, p φ → p (c • φ))
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) : p φ := by
  induction hφ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    exact hprod _ fun i => (v i).2
  | zero => exact hzero
  | add x y _ _ hx hy => exact hadd x y hx hy
  | smul c x _ hx => exact hsmul c x hx

/-- The partial function in the `i`-th variable of a product function at `m`. -/
theorem prodFun_update (w : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F → ℂ)
    (m : B.Levi F) (i : Fin B.length) :
    (fun t => prodFun w (Function.update m i t)) =
      (∏ j ∈ Finset.univ.erase i, w j (m j)) • w i := by
  funext t
  simp only [prodFun, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- Right translation of a product function by an element of the Levi. -/
theorem prodFun_translate (w : ∀ i : Fin B.length, Langlands.GeneralLinear (B.size i) F → ℂ)
    (k : B.Levi F) :
    (fun m => prodFun w (m * k)) = prodFun fun i => fun t => w i (t * k i) :=
  rfl

/-- The spans of product functions are stable under right translation by `k` when each `U i`
is stable under right translation by `k i`. -/
theorem translate_mem_leviSpan
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {k : B.Levi F} (hU : ∀ i, ∀ v ∈ U i, (fun t => v (t * k i)) ∈ U i)
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) : (fun m => φ (m * k)) ∈ leviSpan U := by
  refine leviSpan_induction (p := fun φ => (fun m => φ (m * k)) ∈ leviSpan U) (fun w hw => ?_)
    ?_ (fun φ ψ hφ hψ => ?_) (fun c φ hφ => ?_) hφ
  · rw [prodFun_translate]
    exact prodFun_mem_leviSpan fun i => hU i _ (hw i)
  · exact (leviSpan U).zero_mem
  · exact (leviSpan U).add_mem hφ hψ
  · exact (leviSpan U).smul_mem c hφ

/-- The partial functions of an element of `leviSpan U` lie in finite-dimensional subspaces of
the `U i`. -/
theorem exists_partial_finiteDimensional
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    ∃ A : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ),
      (∀ i, A i ≤ U i) ∧ (∀ i, FiniteDimensional ℂ (A i)) ∧
        ∀ (m : B.Levi F) (i : Fin B.length), (fun t => φ (Function.update m i t)) ∈ A i := by
  refine leviSpan_induction (p := fun φ => ∃ A : ∀ i : Fin B.length,
      Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ),
      (∀ i, A i ≤ U i) ∧ (∀ i, FiniteDimensional ℂ (A i)) ∧
        ∀ (m : B.Levi F) (i : Fin B.length), (fun t => φ (Function.update m i t)) ∈ A i)
    (fun w hw => ?_) ?_ (fun φ ψ hφ hψ => ?_) (fun c φ hφ => ?_) hφ
  · refine ⟨fun i => Submodule.span ℂ {w i}, fun i => ?_, fun i => inferInstance,
      fun m i => ?_⟩
    · exact (Submodule.span_le).mpr (Set.singleton_subset_iff.mpr (hw i))
    · rw [prodFun_update]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact ⟨fun _ => ⊥, fun _ => bot_le, fun _ => inferInstance, fun m i => by
      change (0 : Langlands.GeneralLinear (B.size i) F → ℂ) ∈ _
      exact Submodule.zero_mem _⟩
  · obtain ⟨A, hAU, hAf, hA⟩ := hφ
    obtain ⟨A', hAU', hAf', hA'⟩ := hψ
    refine ⟨fun i => A i ⊔ A' i, fun i => sup_le (hAU i) (hAU' i), fun i => ?_, fun m i => ?_⟩
    · have := hAf i
      have := hAf' i
      infer_instance
    · exact Submodule.add_mem_sup (hA m i) (hA' m i)
  · obtain ⟨A, hAU, hAf, hA⟩ := hφ
    exact ⟨A, hAU, hAf, fun m i => Submodule.smul_mem _ c (hA m i)⟩

/-! ### Blockwise operators -/

/-- The operator applying `A` in the `i`-th variable:
`(coordApply i A φ)(m) = A(t ↦ φ(m with m_i replaced by t))(m_i)`. -/
def coordApply (i : Fin B.length)
    (A : (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)) :
    (B.Levi F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) where
  toFun φ m := A (fun t => φ (Function.update m i t)) (m i)
  map_add' φ ψ := by
    funext m
    change A ((fun t => φ (Function.update m i t)) + fun t => ψ (Function.update m i t)) (m i) = _
    rw [map_add]
    rfl
  map_smul' c φ := by
    funext m
    change A (c • fun t => φ (Function.update m i t)) (m i) = _
    rw [map_smul]
    rfl

theorem coordApply_apply (i : Fin B.length)
    (A : (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)) (φ : B.Levi F → ℂ) (m : B.Levi F) :
    coordApply i A φ m = A (fun t => φ (Function.update m i t)) (m i) :=
  rfl

theorem coordApply_prodFun (i : Fin B.length)
    (A : (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ))
    (w : ∀ j : Fin B.length, Langlands.GeneralLinear (B.size j) F → ℂ) :
    coordApply i A (prodFun w) = prodFun (Function.update w i (A (w i))) := by
  funext m
  rw [coordApply_apply, prodFun_update, map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [prodFun]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- `⊗_i L_i`: the composite of the operators applying `L i` in the `i`-th variable. -/
def tensorOp (L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)) :
    (B.Levi F → ℂ) →ₗ[ℂ] (B.Levi F → ℂ) :=
  ((List.finRange B.length).map fun i => coordApply i (L i)).prod

theorem listProd_coordApply_prodFun
    (L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)) :
    ∀ (l : List (Fin B.length)), l.Nodup →
      ∀ w : ∀ j : Fin B.length, Langlands.GeneralLinear (B.size j) F → ℂ,
        (l.map fun i => coordApply i (L i)).prod (prodFun w) =
          prodFun fun j => if j ∈ l then L j (w j) else w j
  | [], _, w => by
    simp only [List.map_nil, List.prod_nil, Module.End.one_apply, List.not_mem_nil,
      ↓reduceIte]
  | a :: l, hl, w => by
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply,
      listProd_coordApply_prodFun L l (List.nodup_cons.mp hl).2 w, coordApply_prodFun]
    congr 1
    funext j
    by_cases hja : j = a
    · subst hja
      simp only [Function.update_self, (List.nodup_cons.mp hl).1, List.mem_cons_self,
        ↓reduceIte]
    · rw [Function.update_of_ne hja]
      simp only [List.mem_cons, hja, false_or]

/-- `⊗_i L_i` sends `∏ i, w_i(m_i)` to `∏ i, (L_i w_i)(m_i)`. -/
theorem tensorOp_prodFun
    (L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ))
    (w : ∀ j : Fin B.length, Langlands.GeneralLinear (B.size j) F → ℂ) :
    tensorOp L (prodFun w) = prodFun fun j => L j (w j) := by
  rw [tensorOp, listProd_coordApply_prodFun L _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, ↓reduceIte]

theorem tensorOp_mem
    {U U' : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (hL : ∀ i, ∀ v ∈ U i, L i v ∈ U' i) {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    tensorOp L φ ∈ leviSpan U' := by
  refine leviSpan_induction (p := fun φ => tensorOp L φ ∈ leviSpan U') (fun w hw => ?_) ?_
    (fun φ ψ hφ hψ => ?_) (fun c φ hφ => ?_) hφ
  · rw [tensorOp_prodFun]
    exact prodFun_mem_leviSpan fun i => hL i _ (hw i)
  · rw [map_zero]
    exact (leviSpan U').zero_mem
  · rw [map_add]
    exact (leviSpan U').add_mem hφ hψ
  · rw [map_smul]
    exact (leviSpan U').smul_mem c hφ

/-- Two families agreeing on the `U i` give the same `⊗_i L_i` on `leviSpan U`. -/
theorem tensorOp_eq_of_eqOn
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {L L' : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (h : ∀ i, ∀ v ∈ U i, L i v = L' i v) {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    tensorOp L φ = tensorOp L' φ := by
  refine leviSpan_induction (p := fun φ => tensorOp L φ = tensorOp L' φ) (fun w hw => ?_) ?_
    (fun φ ψ hφ hψ => ?_) (fun c φ hφ => ?_) hφ
  · rw [tensorOp_prodFun, tensorOp_prodFun]
    congr 1
    funext j
    exact h j _ (hw j)
  · rw [map_zero, map_zero]
  · rw [map_add, map_add, hφ, hψ]
  · rw [map_smul, map_smul, hφ]

/-- If `L' i ∘ L i` is the identity on `U i`, then `⊗ L'` inverts `⊗ L` on `leviSpan U`. -/
theorem tensorOp_tensorOp_of_leftInverse
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {L L' : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (h : ∀ i, ∀ v ∈ U i, L' i (L i v) = v) {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    tensorOp L' (tensorOp L φ) = φ := by
  refine leviSpan_induction (p := fun φ => tensorOp L' (tensorOp L φ) = φ) (fun w hw => ?_) ?_
    (fun φ ψ hφ hψ => ?_) (fun c φ hφ => ?_) hφ
  · rw [tensorOp_prodFun, tensorOp_prodFun]
    congr 1
    funext j
    exact h j _ (hw j)
  · rw [map_zero, map_zero]
  · rw [map_add, map_add, hφ, hψ]
  · rw [map_smul, map_smul, hφ]

/-- `⊗_i L_i` commutes with right translation by `k` on `leviSpan U` when each `L i` commutes
with right translation by `k i` on `U i`. -/
theorem tensorOp_translate
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {L : ∀ i : Fin B.length, (Langlands.GeneralLinear (B.size i) F → ℂ) →ₗ[ℂ]
      (Langlands.GeneralLinear (B.size i) F → ℂ)} (k : B.Levi F)
    (hL : ∀ i, ∀ v ∈ U i, L i (fun t => v (t * k i)) = fun t => L i v (t * k i))
    {φ : B.Levi F → ℂ} (hφ : φ ∈ leviSpan U) :
    tensorOp L (fun m => φ (m * k)) = fun m => tensorOp L φ (m * k) := by
  refine leviSpan_induction
    (p := fun φ => tensorOp L (fun m => φ (m * k)) = fun m => tensorOp L φ (m * k))
    (fun w hw => ?_) ?_ (fun φ ψ hφ hψ => ?_) (fun c φ hφ => ?_) hφ
  · rw [prodFun_translate, tensorOp_prodFun, tensorOp_prodFun, prodFun_translate]
    congr 1
    funext j
    exact hL j _ (hw j)
  · have h0 : (fun m : B.Levi F => (0 : B.Levi F → ℂ) (m * k)) = 0 := rfl
    rw [h0, map_zero]
    rfl
  · have h1 : (fun m : B.Levi F => (φ + ψ) (m * k)) =
        (fun m => φ (m * k)) + fun m => ψ (m * k) := rfl
    rw [h1, map_add, map_add, hφ, hψ]
    rfl
  · have h1 : (fun m : B.Levi F => (c • φ) (m * k)) = c • fun m => φ (m * k) := rfl
    rw [h1, map_smul, map_smul, hφ]
    rfl

/-! ### Interpolation -/

/-- A finite-dimensional space of functions has finitely many points on which evaluation is
injective. -/
theorem exists_finset_eval_injective {X : Type*} (A : Submodule ℂ (X → ℂ))
    [FiniteDimensional ℂ A] :
    ∃ s : Finset X, ∀ f ∈ A, (∀ x ∈ s, f x = 0) → f = 0 := by
  classical
  let Z : Finset X → Submodule ℂ (X → ℂ) := fun s =>
    A ⊓ ⨅ x ∈ s, LinearMap.ker (LinearMap.proj x : (X → ℂ) →ₗ[ℂ] ℂ)
  have hmem : ∀ s f, f ∈ Z s ↔ f ∈ A ∧ ∀ x ∈ s, f x = 0 := by
    intro s f
    simp only [Z, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
  have hfd : ∀ s, FiniteDimensional ℂ (Z s) := fun s =>
    Submodule.finiteDimensional_of_le inf_le_left
  have key : ∀ n : ℕ, ∀ s : Finset X, Module.finrank ℂ (Z s) ≤ n →
      ∃ t : Finset X, ∀ f ∈ A, (∀ x ∈ t, f x = 0) → f = 0 := by
    intro n
    induction n with
    | zero =>
      intro s hs
      refine ⟨s, fun f hf hfs => ?_⟩
      have := hfd s
      have hbot : Z s = ⊥ := Submodule.finrank_eq_zero.mp (Nat.le_zero.mp hs)
      have : f ∈ Z s := (hmem s f).mpr ⟨hf, hfs⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℂ).mp this
    | succ n ih =>
      intro s hs
      by_cases hz : ∀ f ∈ A, (∀ x ∈ s, f x = 0) → f = 0
      · exact ⟨s, hz⟩
      · push Not at hz
        obtain ⟨f, hfA, hfs, hf0⟩ := hz
        obtain ⟨x, hx⟩ := Function.ne_iff.mp hf0
        refine ih (insert x s) ?_
        have := hfd s
        have hlt : Z (insert x s) < Z s := by
          refine lt_of_le_of_ne (fun g hg => ?_) fun h => ?_
          · obtain ⟨hgA, hgs⟩ := (hmem _ g).mp hg
            exact (hmem s g).mpr ⟨hgA, fun y hy => hgs y (Finset.mem_insert_of_mem hy)⟩
          · have hf : f ∈ Z s := (hmem s f).mpr ⟨hfA, hfs⟩
            rw [← h] at hf
            exact hx ((hmem _ f).mp hf |>.2 x (Finset.mem_insert_self x s))
        have := Submodule.finrank_lt_finrank_of_lt hlt
        omega
  exact key _ ∅ le_rfl

/-- Interpolation in a finite-dimensional space of functions: there are finitely many points
`x ∈ s` and functions `e x ∈ A` with `f = ∑_{x ∈ s} f(x) e_x` for every `f ∈ A`. -/
theorem exists_interpolation {X : Type*} (A : Submodule ℂ (X → ℂ)) [FiniteDimensional ℂ A] :
    ∃ (s : Finset X) (e : X → X → ℂ), (∀ x, e x ∈ A) ∧ ∀ f ∈ A, f = ∑ x ∈ s, f x • e x := by
  obtain ⟨s, hs⟩ := exists_finset_eval_injective A
  let ev : A →ₗ[ℂ] (s → ℂ) :=
    { toFun := fun f x => (f : X → ℂ) x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker ev = ⊥ := by
    refine LinearMap.ker_eq_bot'.mpr fun f hf => ?_
    refine Subtype.ext (hs f f.2 fun x hx => ?_)
    exact congrFun hf ⟨x, hx⟩
  obtain ⟨g, hg⟩ := ev.exists_leftInverse_of_injective hker
  classical
  refine ⟨s, fun x => if hx : x ∈ s then (g (Pi.single ⟨x, hx⟩ 1) : X → ℂ) else 0,
    fun x => ?_, fun f hf => ?_⟩
  · by_cases hx : x ∈ s
    · simp only [hx, ↓reduceDIte]
      exact (g _).2
    · simp only [hx, ↓reduceDIte]
      exact A.zero_mem
  · have h1 : (⟨f, hf⟩ : A) = g (ev ⟨f, hf⟩) := (congrFun (congrArg DFunLike.coe hg) _).symm
    have h2 : ev ⟨f, hf⟩ = ∑ y : s, (f y) • Pi.single y (1 : ℂ) := by
      funext y
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ y]
      simp only [Finset.mem_univ, ite_true]
      rfl
    have h3 : f = ∑ y : s, f y • (g (Pi.single y 1) : X → ℂ) := by
      have := congrArg (fun a : A => (a : X → ℂ)) h1
      simp only at this
      rw [h2, map_sum] at this
      simp only [map_smul, Submodule.coe_sum, Submodule.coe_smul] at this
      exact this
    calc f = ∑ y : s, f y • (g (Pi.single y 1) : X → ℂ) := h3
      _ = ∑ x ∈ s, f x •
          (if hx : x ∈ s then (g (Pi.single ⟨x, hx⟩ 1) : X → ℂ) else 0) := by
        rw [← Finset.sum_coe_sort s]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [y.2, ↓reduceDIte]

variable (B) in
/-- The span of the products over the indices in `S` with factors in `A i`. -/
def spanOn (A : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ))
    (S : Finset (Fin B.length)) : Submodule ℂ (B.Levi F → ℂ) :=
  Submodule.span ℂ {φ | ∃ v : ∀ i, A i,
    φ = fun m => ∏ i ∈ S, (v i : Langlands.GeneralLinear (B.size i) F → ℂ) (m i)}

theorem mul_mem_spanOn
    {A : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    {S : Finset (Fin B.length)} {a : Fin B.length} (ha : a ∉ S)
    {e : Langlands.GeneralLinear (B.size a) F → ℂ} (he : e ∈ A a)
    {ψ : B.Levi F → ℂ} (hψ : ψ ∈ spanOn B A S) :
    (fun m => ψ m * e (m a)) ∈ spanOn B A (insert a S) := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, rfl⟩ := hx
    refine Submodule.subset_span ⟨Function.update v a ⟨e, he⟩, funext fun m => ?_⟩
    simp only
    rw [Finset.prod_insert ha, Function.update_self, mul_comm]
    congr 1
    exact Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
  | zero =>
    have h0 : (fun m : B.Levi F => (0 : B.Levi F → ℂ) m * e (m a)) = 0 := by
      funext m
      simp
    rw [h0]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    have h1 : (fun m : B.Levi F => (x + y) m * e (m a)) =
        (fun m => x m * e (m a)) + fun m => y m * e (m a) := by
      funext m
      simp [add_mul]
    rw [h1]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h1 : (fun m : B.Levi F => (c • x) m * e (m a)) = c • fun m => x m * e (m a) := by
      funext m
      simp [mul_assoc]
    rw [h1]
    exact Submodule.smul_mem _ c hx

/-- **Interpolation.** A function on the Levi all of whose partial functions in the `i`-th
variable lie in a finite-dimensional space `A i` is a sum of products of elements of the
`A i`. -/
theorem mem_leviSpan_of_partial
    {A : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    [hA : ∀ i, FiniteDimensional ℂ (A i)] {φ : B.Levi F → ℂ}
    (hφ : ∀ (m : B.Levi F) (i : Fin B.length), (fun t => φ (Function.update m i t)) ∈ A i) :
    φ ∈ leviSpan A := by
  classical
  let freeze : Finset (Fin B.length) → B.Levi F → B.Levi F → B.Levi F :=
    fun S m₀ m i => if i ∈ S then m i else m₀ i
  have key : ∀ (S : Finset (Fin B.length)) (m₀ : B.Levi F),
      (fun m => φ (freeze S m₀ m)) ∈ spanOn B A S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro m₀
      have h : (fun m => φ (freeze ∅ m₀ m)) =
          φ m₀ • fun m => ∏ i ∈ (∅ : Finset (Fin B.length)),
            ((0 : A i) : Langlands.GeneralLinear (B.size i) F → ℂ) (m i) := by
        funext m
        simp [freeze]
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | insert a S ha ih =>
      intro m₀
      obtain ⟨s, e, he, hint⟩ := exists_interpolation (A a)
      have hfun : (fun m => φ (freeze (insert a S) m₀ m)) =
          ∑ x ∈ s, fun m => φ (freeze S (Function.update m₀ a x) m) * e x (m a) := by
        funext m
        have hpart := hint _ (hφ (freeze (insert a S) m₀ m) a)
        have hm : Function.update (freeze (insert a S) m₀ m) a (m a) =
            freeze (insert a S) m₀ m := by
          funext i
          by_cases hi : i = a
          · subst hi
            simp [freeze]
          · rw [Function.update_of_ne hi]
        have := congrFun hpart (m a)
        simp only [hm] at this
        rw [this, Finset.sum_apply, Finset.sum_apply]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        congr 2
        funext i
        by_cases hi : i = a
        · subst hi
          simp [freeze, ha]
        · rw [Function.update_of_ne hi]
          simp only [freeze, Finset.mem_insert, hi, false_or]
          split_ifs <;> simp [Function.update_of_ne hi]
      rw [hfun]
      exact Submodule.sum_mem _ fun x _ => mul_mem_spanOn ha (he x) (ih _)
  have h := key Finset.univ 1
  have hfr : (fun m => φ (freeze Finset.univ 1 m)) = φ := by
    funext m
    congr 1
    funext i
    simp [freeze]
  rw [hfr] at h
  exact h

/-! ### `K_M`-finite vectors of `π_1 ⊗ ⋯ ⊗ π_r` -/

variable (F B) in
/-- The maximal compact subgroup `K_M = ∏ i, K_i` of the block Levi. -/
def leviCompact : Subgroup (B.Levi F) :=
  Subgroup.pi Set.univ fun i => unitaryCompact F (B.size i)

/-- A finite-dimensional subspace of `leviSpan U` has all its partial functions in
finite-dimensional subspaces of the `U i`. -/
theorem exists_partial_finiteDimensional_of_le
    {U : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ)}
    (V : Submodule ℂ (B.Levi F → ℂ)) [FiniteDimensional ℂ V] (hV : V ≤ leviSpan U) :
    ∃ A : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ),
      (∀ i, A i ≤ U i) ∧ (∀ i, FiniteDimensional ℂ (A i)) ∧
        ∀ ψ ∈ V, ∀ (m : B.Levi F) (i : Fin B.length),
          (fun t => ψ (Function.update m i t)) ∈ A i := by
  let b := Module.finBasis ℂ V
  choose A hAU hAf hA using fun j => exists_partial_finiteDimensional (hV (b j).2)
  refine ⟨fun i => ⨆ j, A j i, fun i => iSup_le fun j => hAU j i, fun i => ?_,
    fun ψ hψ m i => ?_⟩
  · have := fun j => hAf j i
    infer_instance
  · have hrepr := b.sum_repr ⟨ψ, hψ⟩
    have hψeq : ψ = ∑ j, (b.repr ⟨ψ, hψ⟩ j) • ((b j : V) : B.Levi F → ℂ) := by
      have := congrArg (fun a : V => (a : B.Levi F → ℂ)) hrepr
      simp only [Submodule.coe_sum, Submodule.coe_smul] at this
      exact this.symm
    have : (fun t => ψ (Function.update m i t)) =
        ∑ j, (b.repr ⟨ψ, hψ⟩ j) • fun t => ((b j : V) : B.Levi F → ℂ) (Function.update m i t) := by
      funext t
      rw [congrFun hψeq (Function.update m i t)]
      simp [Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.mem_iSup_of_mem j (hA j m i))

/-- **`K_M`-finite tensors.** A function in `π_1 ⊗ ⋯ ⊗ π_r` (the Library's `leviProduct`)
whose right translates under `K_M` span a finite-dimensional space is a sum of products of
`K_i`-finite vectors of the `π_i`. -/
theorem mem_leviSpan_kFinite {π : Blocks F B} {φ : B.Levi F → ℂ} (hφ : φ ∈ leviProduct π)
    (hfin : FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : leviCompact F B => fun m => φ (m * (k : B.Levi F))))) :
    φ ∈ leviSpan fun i => (π i).KFinite := by
  classical
  set V := Submodule.span ℂ
    (Set.range fun k : leviCompact F B => fun m => φ (m * (k : B.Levi F))) with hVdef
  have hVle : V ≤ leviProduct π := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact translate_mem_leviSpan (fun i v hv => (π i).translate (k.1 i) v hv) hφ
  have hVstab : ∀ ψ ∈ V, ∀ k ∈ leviCompact F B, (fun m => ψ (m * k)) ∈ V := by
    intro ψ hψ k hk
    induction hψ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k', rfl⟩ := hx
      refine Submodule.subset_span ⟨⟨k * k', mul_mem hk k'.2⟩, ?_⟩
      funext m
      simp only [mul_assoc]
    | zero => exact V.zero_mem
    | add x y _ _ hx hy => exact V.add_mem hx hy
    | smul c x _ hx => exact V.smul_mem c hx
  have hφV : φ ∈ V := by
    refine Submodule.subset_span ⟨1, ?_⟩
    funext m
    simp
  obtain ⟨A, hAU, hAf, hA⟩ := exists_partial_finiteDimensional_of_le V hVle
  let A' : ∀ i : Fin B.length, Submodule ℂ (Langlands.GeneralLinear (B.size i) F → ℂ) :=
    fun i => Submodule.span ℂ
      {f | ∃ ψ ∈ V, ∃ m : B.Levi F, f = fun t => ψ (Function.update m i t)}
  have hA'A : ∀ i, A' i ≤ A i := fun i => by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨ψ, hψ, m, rfl⟩
    exact hA ψ hψ m i
  have hA'f : ∀ i, FiniteDimensional ℂ (A' i) := fun i => by
    have := hAf i
    exact Submodule.finiteDimensional_of_le (hA'A i)
  have hA'stab : ∀ i, ∀ f ∈ A' i, ∀ k ∈ unitaryCompact F (B.size i),
      (fun t => f (t * k)) ∈ A' i := by
    intro i f hf k hk
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ψ, hψ, m, rfl⟩ := hx
      have hk' : (Function.update (1 : B.Levi F) i k) ∈ leviCompact F B := by
        intro j _
        by_cases hj : j = i
        · subst hj
          simpa using hk
        · rw [Function.update_of_ne hj]
          exact (unitaryCompact F (B.size j)).one_mem
      refine Submodule.subset_span ⟨_, hVstab ψ hψ _ hk', m, funext fun t => ?_⟩
      simp only
      congr 1
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Function.update_of_ne hj]
    | zero => exact (A' i).zero_mem
    | add x y _ _ hx hy => exact (A' i).add_mem hx hy
    | smul c x _ hx => exact (A' i).smul_mem c hx
  have hA'K : ∀ i, A' i ≤ (π i).KFinite := by
    intro i f hf
    refine ⟨hAU i (hA'A i hf), ?_⟩
    refine (mem_kFiniteVectors_iff _ _ f).mpr ?_
    refine Submodule.finiteDimensional_of_le (S₂ := A' i) ?_
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    exact hA'stab i f hf k k.2
  have hφpart : ∀ (m : B.Levi F) (i : Fin B.length),
      (fun t => φ (Function.update m i t)) ∈ A' i := fun m i =>
    Submodule.subset_span ⟨φ, hφV, m, rfl⟩
  exact leviSpan_mono hA'K (mem_leviSpan_of_partial hφpart)

end LeviTensor

end Langlands.NormalizedIntertwining.Archimedean
