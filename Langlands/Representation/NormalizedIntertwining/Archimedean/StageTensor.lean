import Langlands.Representation.Archimedean.RealLeviProducts

/-!
# Tensor products of linear maps on spans of product functions

For linear maps `T_j` on functions on sets `α_j`, the map `tensorMap T` on functions on
`∏_j α_j` applies `T_j` in the variable `j`, one variable after the other. On a product
function `κ ↦ ∏_j v_j(κ_j)` it gives `κ ↦ ∏_j (T_j v_j)(κ_j)`, so on the span of product
functions it is the tensor product `⊗_j T_j`. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.StageTensor

open Langlands.Archimedean.RealLeviProducts

variable {c : ℕ} {α : Fin c → Type}

/-- Apply a linear map `T` to a function on `∏_i α_i` in the variable `j`, the other variables
fixed. -/
def partialApply (j : Fin c) (T : (α j → ℂ) →ₗ[ℂ] (α j → ℂ)) :
    ((∀ i, α i) → ℂ) →ₗ[ℂ] ((∀ i, α i) → ℂ) where
  toFun φ κ := T (fun x => φ (Function.update κ j x)) (κ j)
  map_add' φ ψ := by
    funext κ
    change T ((fun x => φ (Function.update κ j x)) + fun x => ψ (Function.update κ j x)) (κ j) = _
    rw [map_add]
    rfl
  map_smul' a φ := by
    funext κ
    change T (a • fun x => φ (Function.update κ j x)) (κ j) = _
    rw [map_smul]
    rfl

theorem prod_update_apply (v : ∀ i, α i → ℂ) (κ : ∀ i, α i) (j : Fin c) (x : α j) :
    ∏ i, v i (Function.update κ j x i) = v j x * ∏ i ∈ Finset.univ.erase j, v i (κ i) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- On a product function, `partialApply j T` replaces the factor `v_j` by `T v_j`. -/
theorem partialApply_prod (j : Fin c) (T : (α j → ℂ) →ₗ[ℂ] (α j → ℂ)) (v : ∀ i, α i → ℂ) :
    partialApply j T (fun κ => ∏ i, v i (κ i)) =
      fun κ => ∏ i, (Function.update v j (T (v j))) i (κ i) := by
  funext κ
  have h : (fun x => ∏ i, v i (Function.update κ j x i)) =
      (∏ i ∈ Finset.univ.erase j, v i (κ i)) • v j := by
    funext x
    rw [Pi.smul_apply, smul_eq_mul, prod_update_apply, mul_comm]
  change T (fun x => ∏ i, v i (Function.update κ j x i)) (κ j) = _
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), Function.update_self, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]

/-- Apply `T_j` in the variable `j` for the variables `j` of a list, the last one first. -/
def listMap (T : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)) (l : List (Fin c)) :
    ((∀ i, α i) → ℂ) →ₗ[ℂ] ((∀ i, α i) → ℂ) :=
  l.foldr (fun j A => partialApply j (T j) ∘ₗ A) LinearMap.id

theorem listMap_prod (T : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)) :
    ∀ (l : List (Fin c)), l.Nodup → ∀ v : ∀ i, α i → ℂ,
      listMap T l (fun κ => ∏ i, v i (κ i)) =
        fun κ => ∏ i, (if i ∈ l then T i (v i) else v i) (κ i)
  | [], _, v => by simp [listMap]
  | j :: l, hl, v => by
    have hj : j ∉ l := (List.nodup_cons.mp hl).1
    change partialApply j (T j) (listMap T l (fun κ => ∏ i, v i (κ i))) = _
    rw [listMap_prod T l (List.nodup_cons.mp hl).2 v, partialApply_prod]
    funext κ
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      simp [hj]
    · rw [Function.update_of_ne hij]
      simp [hij]

/-- The tensor product `⊗_j T_j`: apply `T_j` in every variable `j`. -/
def tensorMap (T : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)) :
    ((∀ i, α i) → ℂ) →ₗ[ℂ] ((∀ i, α i) → ℂ) :=
  listMap T (List.finRange c)

/-- `⊗_j T_j` on a product function. -/
theorem tensorMap_prod (T : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)) (v : ∀ i, α i → ℂ) :
    tensorMap T (fun κ => ∏ i, v i (κ i)) = fun κ => ∏ i, T i (v i) (κ i) := by
  rw [tensorMap, listMap_prod T _ (List.nodup_finRange c)]
  simp

theorem prod_mem_prodSpan {W : ∀ j, Submodule ℂ (α j → ℂ)} {v : ∀ j, α j → ℂ}
    (hv : ∀ j, v j ∈ W j) : (fun κ => ∏ j, v j (κ j)) ∈ prodSpan W :=
  Submodule.subset_span ⟨v, hv, rfl⟩

theorem prodSpan_mono {W W' : ∀ j, Submodule ℂ (α j → ℂ)} (h : ∀ j, W j ≤ W' j) :
    prodSpan W ≤ prodSpan W' := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨v, hv, rfl⟩
  exact prod_mem_prodSpan fun j => h j (hv j)

/-- Induction principle for the span of product functions. -/
theorem prodSpan_induction {W : ∀ j, Submodule ℂ (α j → ℂ)}
    {p : ∀ φ : (∀ j, α j) → ℂ, φ ∈ prodSpan W → Prop}
    (hprod : ∀ (v : ∀ j, α j → ℂ) (hv : ∀ j, v j ∈ W j), p _ (prod_mem_prodSpan hv))
    (hzero : p 0 (prodSpan W).zero_mem)
    (hadd : ∀ φ ψ hφ hψ, p φ hφ → p ψ hψ → p (φ + ψ) ((prodSpan W).add_mem hφ hψ))
    (hsmul : ∀ (a : ℂ) φ hφ, p φ hφ → p (a • φ) ((prodSpan W).smul_mem a hφ))
    {φ : (∀ j, α j) → ℂ} (hφ : φ ∈ prodSpan W) : p φ hφ :=
  Submodule.span_induction (p := p)
    (fun x hx => by
      obtain ⟨v, hv, rfl⟩ := hx
      exact hprod v hv)
    hzero hadd hsmul hφ

/-- On the span of products of elements of the `W_j`, `⊗_j T_j` only depends on the
restrictions of the `T_j` to the `W_j`. -/
theorem tensorMap_congr {W : ∀ j, Submodule ℂ (α j → ℂ)}
    {T T' : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)} (h : ∀ j, ∀ v ∈ W j, T j v = T' j v)
    {φ : (∀ j, α j) → ℂ} (hφ : φ ∈ prodSpan W) : tensorMap T φ = tensorMap T' φ := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    rw [tensorMap_prod, tensorMap_prod]
    funext κ
    exact Finset.prod_congr rfl fun i _ => by rw [h i (v i) (hv i)]
  | hzero => simp
  | hadd φ ψ _ _ h₁ h₂ => rw [map_add, map_add, h₁, h₂]
  | hsmul a φ _ h₁ => rw [map_smul, map_smul, h₁]

/-- `⊗_j T_j` maps the span of products of elements of the `W_j` into the span of products
of elements of the `Z_j` when each `T_j` maps `W_j` into `Z_j`. -/
theorem tensorMap_mem_prodSpan {W Z : ∀ j, Submodule ℂ (α j → ℂ)}
    {T : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)} (h : ∀ j, ∀ v ∈ W j, T j v ∈ Z j)
    {φ : (∀ j, α j) → ℂ} (hφ : φ ∈ prodSpan W) : tensorMap T φ ∈ prodSpan Z := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    rw [tensorMap_prod]
    exact prod_mem_prodSpan fun j => h j (v j) (hv j)
  | hzero => simp
  | hadd φ ψ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | hsmul a φ _ h₁ => rw [map_smul]; exact Submodule.smul_mem _ a h₁

/-- `⊗_j T_j ∘ ⊗_j S_j = ⊗_j (T_j ∘ S_j)` on the span of products of elements of the
`W_j`. -/
theorem tensorMap_comp {W : ∀ j, Submodule ℂ (α j → ℂ)}
    (T S : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)) {φ : (∀ j, α j) → ℂ} (hφ : φ ∈ prodSpan W) :
    tensorMap T (tensorMap S φ) = tensorMap (fun j => T j ∘ₗ S j) φ := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    rw [tensorMap_prod, tensorMap_prod, tensorMap_prod]
    rfl
  | hzero => simp
  | hadd φ ψ _ _ h₁ h₂ => rw [map_add, map_add, map_add, h₁, h₂]
  | hsmul a φ _ h₁ => rw [map_smul, map_smul, map_smul, h₁]

/-- `⊗_j T_j` commutes with precomposition by maps `τ_j` of the factors when every `T_j`
commutes with precomposition by `τ_j` on `W_j`. -/
theorem tensorMap_comp_map {W : ∀ j, Submodule ℂ (α j → ℂ)}
    {T : ∀ j, (α j → ℂ) →ₗ[ℂ] (α j → ℂ)} (τ : ∀ j, α j → α j)
    (hT : ∀ j, ∀ v ∈ W j, T j (v ∘ τ j) = T j v ∘ τ j)
    {φ : (∀ j, α j) → ℂ} (hφ : φ ∈ prodSpan W) :
    tensorMap T (fun κ => φ fun j => τ j (κ j)) = fun κ => tensorMap T φ fun j => τ j (κ j) := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    have e := tensorMap_prod T (fun j => v j ∘ τ j)
    simp only [Function.comp_apply] at e
    rw [e, tensorMap_prod]
    funext κ
    exact Finset.prod_congr rfl fun i _ => congrFun (hT i (v i) (hv i)) (κ i)
  | hzero =>
    simp only [Pi.zero_apply, map_zero]
    exact map_zero (tensorMap T)
  | hadd φ ψ _ _ h₁ h₂ =>
    have e : (fun κ : ∀ j, α j => (φ + ψ) fun j => τ j (κ j)) =
        (fun κ : ∀ j, α j => φ fun j => τ j (κ j)) + fun κ : ∀ j, α j => ψ fun j => τ j (κ j) :=
      rfl
    rw [e, map_add, map_add, h₁, h₂]
    rfl
  | hsmul a φ _ h₁ =>
    have e : (fun κ : ∀ j, α j => (a • φ) fun j => τ j (κ j)) =
        a • fun κ : ∀ j, α j => φ fun j => τ j (κ j) := rfl
    rw [e, map_smul, map_smul, h₁]
    rfl

/-- The span of products of elements of the `W_j` is stable under precomposition by maps
`τ_j` of the factors when every `W_j` is. -/
theorem comp_mem_prodSpan {W : ∀ j, Submodule ℂ (α j → ℂ)} (τ : ∀ j, α j → α j)
    (hW : ∀ j, ∀ v ∈ W j, v ∘ τ j ∈ W j) {φ : (∀ j, α j) → ℂ} (hφ : φ ∈ prodSpan W) :
    (fun κ => φ fun j => τ j (κ j)) ∈ prodSpan W := by
  induction hφ using prodSpan_induction with
  | hprod v hv => exact prod_mem_prodSpan fun j => hW j (v j) (hv j)
  | hzero => exact (prodSpan W).zero_mem
  | hadd φ ψ _ _ h₁ h₂ => exact (prodSpan W).add_mem h₁ h₂
  | hsmul a φ _ h₁ => exact (prodSpan W).smul_mem a h₁

/-- The functions of one variable obtained from `φ` by fixing all variables but `j`. -/
def partialSpan (φ : (∀ i, α i) → ℂ) (j : Fin c) : Submodule ℂ (α j → ℂ) :=
  Submodule.span ℂ (Set.range fun κ : ∀ i, α i => fun x => φ (Function.update κ j x))

theorem partial_mem_partialSpan (φ : (∀ i, α i) → ℂ) (j : Fin c) (κ : ∀ i, α i) :
    (fun x => φ (Function.update κ j x)) ∈ partialSpan φ j :=
  Submodule.subset_span ⟨κ, rfl⟩

/-- For an element of the span of products of elements of the `W_j`, the partial functions
in the variable `j` lie in `W_j` and span a finite-dimensional space. -/
theorem partialSpan_of_mem_prodSpan {W : ∀ j, Submodule ℂ (α j → ℂ)}
    {φ : (∀ i, α i) → ℂ} (hφ : φ ∈ prodSpan W) (j : Fin c) :
    ∃ V : Submodule ℂ (α j → ℂ), FiniteDimensional ℂ V ∧ V ≤ W j ∧ partialSpan φ j ≤ V := by
  induction hφ using prodSpan_induction with
  | hprod v hv =>
    refine ⟨Submodule.span ℂ {v j}, inferInstance,
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (hv j))), ?_⟩
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, rfl⟩
    have e : (fun x => ∏ i, v i (Function.update κ j x i)) =
        (∏ i ∈ Finset.univ.erase j, v i (κ i)) • v j := by
      funext x
      rw [Pi.smul_apply, smul_eq_mul, prod_update_apply, mul_comm]
    change (fun x => ∏ i, v i (Function.update κ j x i)) ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  | hzero =>
    refine ⟨⊥, inferInstance, bot_le, Submodule.span_le.mpr ?_⟩
    rintro _ ⟨κ, rfl⟩
    exact (Submodule.mem_bot ℂ).mpr rfl
  | hadd φ ψ _ _ h₁ h₂ =>
    obtain ⟨V₁, _, hV₁, h₁⟩ := h₁
    obtain ⟨V₂, _, hV₂, h₂⟩ := h₂
    refine ⟨V₁ ⊔ V₂, inferInstance, sup_le hV₁ hV₂, Submodule.span_le.mpr ?_⟩
    rintro _ ⟨κ, rfl⟩
    exact Submodule.add_mem _ (Submodule.mem_sup_left (h₁ (partial_mem_partialSpan φ j κ)))
      (Submodule.mem_sup_right (h₂ (partial_mem_partialSpan ψ j κ)))
  | hsmul a φ _ h₁ =>
    obtain ⟨V₁, _, hV₁, h₁⟩ := h₁
    refine ⟨V₁, inferInstance, hV₁, Submodule.span_le.mpr ?_⟩
    rintro _ ⟨κ, rfl⟩
    exact Submodule.smul_mem _ a (h₁ (partial_mem_partialSpan φ j κ))

/-- **Refining the factors.** If `φ` lies in the span of products of elements of the `W_j`
and all its partial functions in each variable `j` lie in a subspace `Y_j`, then `φ` lies in
the span of products of elements of the `W_j ⊓ Y_j`. -/
theorem mem_prodSpan_inf {W Y : ∀ j, Submodule ℂ (α j → ℂ)}
    {φ : (∀ i, α i) → ℂ} (hφ : φ ∈ prodSpan W)
    (hY : ∀ κ j, (fun x => φ (Function.update κ j x)) ∈ Y j) :
    φ ∈ prodSpan fun j => W j ⊓ Y j := by
  choose V hV hVW hφV using partialSpan_of_mem_prodSpan hφ
  let V' : ∀ j, Submodule ℂ (α j → ℂ) := fun j => partialSpan φ j
  have hV' : ∀ j, FiniteDimensional ℂ (V' j) := fun j =>
    Submodule.finiteDimensional_of_le (hφV j)
  have h := mem_prodSpan V' φ fun κ j => partial_mem_partialSpan φ j κ
  refine prodSpan_mono (fun j => ?_) h
  refine le_inf ((hφV j).trans (hVW j)) (Submodule.span_le.mpr ?_)
  rintro _ ⟨κ, rfl⟩
  exact hY κ j

end Langlands.NormalizedIntertwining.Archimedean.StageTensor
