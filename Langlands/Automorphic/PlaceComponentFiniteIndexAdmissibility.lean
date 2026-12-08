import Langlands.Automorphic.CuspidalArchimedeanPlaceComponent
import Langlands.Representation.Archimedean.SmoothVectors

/-! # Admissibility on an open subgroup of finite index

Let `H` be an open subgroup of a topological group `K` with right coset representatives
`r 0, …, r (m - 1)`. A continuous matrix representation `τ` of `H` induces a continuous matrix
representation `inducedMatrixHom H r τ` of `K` of size `m d`, and every `H`-intertwiner from `τ`
into a `K`-stable subspace gives a `K`-intertwiner from the induced representation
(`inducedIntertwiner`). Hence admissibility for `K` implies admissibility for `H`
(`isAdmissible_comp_subtype`).

The same holds for the admissibility `Langlands.Archimedean.IsAdmissible` of a representation by
bounded operators relative to a subgroup (`Langlands.Archimedean.IsAdmissible.of_finiteIndex`),
which moreover passes to larger subgroups (`Langlands.Archimedean.IsAdmissible.mono`).

See `PlaceComponentFiniteIndexAdmissibility.md`.
-/

noncomputable section

open scoped Matrix Classical

set_option autoImplicit false

namespace Langlands.Automorphic.PlaceComponent

variable {K : Type*} [Group K] (H : Subgroup K) {d : ℕ}

/-- The extension by zero of a matrix-valued function on `H` to `K`. -/
def extendByZero (τ : H →* Matrix (Fin d) (Fin d) ℂ) (k : K) : Matrix (Fin d) (Fin d) ℂ :=
  if h : k ∈ H then τ ⟨k, h⟩ else 0

variable {H}

theorem extendByZero_of_mem (τ : H →* Matrix (Fin d) (Fin d) ℂ) {k : K} (hk : k ∈ H) :
    extendByZero H τ k = τ ⟨k, hk⟩ :=
  dite_eq_left hk

theorem extendByZero_of_not_mem (τ : H →* Matrix (Fin d) (Fin d) ℂ) {k : K} (hk : k ∉ H) :
    extendByZero H τ k = 0 :=
  dite_eq_right hk

theorem extendByZero_mul (τ : H →* Matrix (Fin d) (Fin d) ℂ) {k l : K} (hk : k ∈ H)
    (hl : l ∈ H) : extendByZero H τ k * extendByZero H τ l = extendByZero H τ (k * l) := by
  rw [extendByZero_of_mem τ hk, extendByZero_of_mem τ hl,
    extendByZero_of_mem τ (H.mul_mem hk hl), ← map_mul]
  rfl

theorem continuous_extendByZero [TopologicalSpace K] [IsTopologicalGroup K]
    (hH : IsOpen (H : Set K)) (τ : H →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) :
    Continuous (extendByZero H τ) := by
  have hon : ContinuousOn (extendByZero H τ) (H : Set K) := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact hτ.congr fun x => (extendByZero_of_mem τ x.2).symm
  have hclosed : IsClosed (H : Set K) := H.isClosed_of_isOpen hH
  refine continuous_iff_continuousAt.mpr fun k => ?_
  by_cases hk : k ∈ H
  · exact (hon k hk).continuousAt (hH.mem_nhds hk)
  · have hev : extendByZero H τ =ᶠ[nhds k] fun _ => 0 := by
      filter_upwards [hclosed.isOpen_compl.mem_nhds hk] with x hx
      exact extendByZero_of_not_mem τ hx
    exact continuousAt_const.congr hev.symm

variable {m : ℕ} (r : Fin m → K)

/-- The block matrix of the representation of `K` induced from `τ`, for the right coset
representatives `r`: its `(i, j)` block at `k` is `τ (r i * k * (r j)⁻¹)` when this lies in `H`,
and `0` otherwise. -/
def inducedMatrix (τ : H →* Matrix (Fin d) (Fin d) ℂ) (k : K) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ :=
  fun p q => extendByZero H τ (r p.1 * k * (r q.1)⁻¹) p.2 q.2

variable {r}

/-- If every element lies in exactly one right coset `H (r j)`, the blocks of an induced matrix
multiply as the induced representation. -/
theorem sum_extendByZero_mul (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) (i i' : Fin m) (k l : K) :
    ∑ j : Fin m, extendByZero H τ (r i * k * (r j)⁻¹) * extendByZero H τ (r j * l * (r i')⁻¹) =
      extendByZero H τ (r i * (k * l) * (r i')⁻¹) := by
  obtain ⟨j₀, hj₀, hu⟩ := hr (r i * k)
  rw [Finset.sum_eq_single j₀]
  · by_cases hl : r j₀ * l * (r i')⁻¹ ∈ H
    · rw [extendByZero_mul τ hj₀ hl]
      congr 1
      group
    · rw [extendByZero_of_not_mem τ hl, mul_zero, extendByZero_of_not_mem τ]
      intro hmem
      apply hl
      have : r j₀ * l * (r i')⁻¹ = (r i * k * (r j₀)⁻¹)⁻¹ * (r i * (k * l) * (r i')⁻¹) := by
        group
      rw [this]
      exact H.mul_mem (H.inv_mem hj₀) hmem
  · intro j _ hj
    rw [extendByZero_of_not_mem τ (fun h => hj (hu j h)), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ j₀) h

theorem inducedMatrix_mul (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) (k l : K) :
    inducedMatrix r τ (k * l) = inducedMatrix r τ k * inducedMatrix r τ l := by
  ext p q
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  change extendByZero H τ (r p.1 * (k * l) * (r q.1)⁻¹) p.2 q.2 =
    ∑ j : Fin m, ∑ c : Fin d,
      extendByZero H τ (r p.1 * k * (r j)⁻¹) p.2 c * extendByZero H τ (r j * l * (r q.1)⁻¹) c q.2
  rw [← sum_extendByZero_mul hr τ p.1 q.1 k l, Matrix.sum_apply]
  rfl

theorem inducedMatrix_one (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) : inducedMatrix r τ 1 = 1 := by
  ext p q
  change extendByZero H τ (r p.1 * 1 * (r q.1)⁻¹) p.2 q.2 = (1 : Matrix _ _ ℂ) p q
  rw [mul_one]
  by_cases hpq : p.1 = q.1
  · rw [hpq, mul_inv_cancel, extendByZero_of_mem τ H.one_mem]
    have h1 : τ ⟨1, H.one_mem⟩ = 1 := map_one τ
    rw [h1, Matrix.one_apply, Matrix.one_apply]
    by_cases hab : p.2 = q.2
    · rw [ite_eq_left hab, ite_eq_left (Prod.ext hpq hab)]
    · rw [ite_eq_right hab, ite_eq_right fun h => hab (congrArg Prod.snd h)]
  · have hnot : r p.1 * (r q.1)⁻¹ ∉ H := by
      intro h
      obtain ⟨j, _, hu⟩ := hr (r p.1)
      have h1 := hu q.1 h
      have h2 := hu p.1 (by
        show r p.1 * (r p.1)⁻¹ ∈ H
        rw [mul_inv_cancel]; exact H.one_mem)
      exact hpq (h2.trans h1.symm)
    rw [extendByZero_of_not_mem τ hnot, Matrix.one_apply, ite_eq_right fun h => hpq (congrArg Prod.fst h)]
    rfl

/-- The representation of `K` induced from a matrix representation of `H`, written in block
form. -/
def inducedMatrixBlockHom (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) : K →* Matrix (Fin m × Fin d) (Fin m × Fin d) ℂ where
  toFun := inducedMatrix r τ
  map_one' := inducedMatrix_one hr τ
  map_mul' := inducedMatrix_mul hr τ

/-- The induced matrix representation of `K`, of size `m * d`. -/
def inducedMatrixHom (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) : K →* Matrix (Fin (m * d)) (Fin (m * d)) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ finProdFinEquiv).toAlgHom.toMonoidHom.comp
    (inducedMatrixBlockHom hr τ)

theorem inducedMatrixHom_apply (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) (k : K) :
    inducedMatrixHom hr τ k = Matrix.reindex finProdFinEquiv finProdFinEquiv (inducedMatrix r τ k) :=
  rfl

theorem continuous_inducedMatrixHom [TopologicalSpace K] [IsTopologicalGroup K]
    (hH : IsOpen (H : Set K)) (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) (hτ : Continuous τ) :
    Continuous (inducedMatrixHom hr τ) := by
  have hext := continuous_extendByZero hH τ hτ
  have hblock : Continuous (inducedMatrix r τ) := by
    refine continuous_pi fun p => continuous_pi fun q => ?_
    have h1 : Continuous fun k : K => r p.1 * k * (r q.1)⁻¹ :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact (continuous_apply_apply p.2 q.2).comp (hext.comp h1)
  exact hblock.matrix_reindex _ _

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The intertwiner from the induced representation attached to an intertwiner from `τ`:
`v ↦ ∑ᵢ κ(r i)⁻¹ T(vᵢ)`, where `vᵢ` is the `i`-th block of coordinates of `v`. -/
def inducedIntertwiner (r : Fin m → K) (κ : Representation ℂ K V)
    (T : (Fin d → ℂ) →ₗ[ℂ] V) : (Fin (m * d) → ℂ) →ₗ[ℂ] V :=
  ∑ i : Fin m, κ (r i)⁻¹ ∘ₗ T ∘ₗ
    LinearMap.funLeft ℂ ℂ (fun a : Fin d => finProdFinEquiv (i, a))

theorem inducedIntertwiner_apply (r : Fin m → K) (κ : Representation ℂ K V)
    (T : (Fin d → ℂ) →ₗ[ℂ] V) (v : Fin (m * d) → ℂ) :
    inducedIntertwiner r κ T v = ∑ i : Fin m, κ (r i)⁻¹ (T fun a => v (finProdFinEquiv (i, a))) := by
  simp only [inducedIntertwiner, LinearMap.sum_apply, LinearMap.comp_apply]
  rfl

/-- The `i`-th coordinate block of an induced matrix applied to a vector. -/
theorem inducedMatrixHom_mulVec_block (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) (k : K) (v : Fin (m * d) → ℂ) (i : Fin m) :
    (fun a : Fin d => (inducedMatrixHom hr τ k *ᵥ v) (finProdFinEquiv (i, a))) =
      ∑ j : Fin m, extendByZero H τ (r i * k * (r j)⁻¹) *ᵥ
        fun b : Fin d => v (finProdFinEquiv (j, b)) := by
  funext a
  rw [inducedMatrixHom_apply, Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv,
    Finset.sum_apply]
  simp only [Function.comp_apply, Equiv.symm_symm, Equiv.symm_apply_apply]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  rfl

theorem inducedIntertwiner_mem (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (κ : Representation ℂ K V) {W : Submodule ℂ V} (hW : ∀ (k : K), ∀ x ∈ W, κ k x ∈ W)
    (τ : H →* Matrix (Fin d) (Fin d) ℂ) {T : (Fin d → ℂ) →ₗ[ℂ] V}
    (hT : T ∈ intertwiners (κ.comp H.subtype) W d τ) :
    inducedIntertwiner r κ T ∈ intertwiners κ W (m * d) (inducedMatrixHom hr τ) := by
  obtain ⟨hTW, hTi⟩ := hT
  have hTi' (h : K) (hh : h ∈ H) (x : Fin d → ℂ) :
      T (extendByZero H τ h *ᵥ x) = κ h (T x) := by
    rw [extendByZero_of_mem τ hh]
    exact hTi ⟨h, hh⟩ x
  refine ⟨fun v => ?_, fun k v => ?_⟩
  · rw [inducedIntertwiner_apply]
    exact W.sum_mem fun i _ => hW _ _ (hTW _)
  · rw [inducedIntertwiner_apply, inducedIntertwiner_apply, map_sum]
    simp_rw [inducedMatrixHom_mulVec_block hr τ k v, map_sum]
    -- each term with `r i * k * (r j)⁻¹ ∈ H` contributes `κ k (κ (r j)⁻¹ (T vⱼ))`
    have hterm (i j : Fin m) :
        κ (r i)⁻¹ (T (extendByZero H τ (r i * k * (r j)⁻¹) *ᵥ
            fun b : Fin d => v (finProdFinEquiv (j, b)))) =
          if r i * k * (r j)⁻¹ ∈ H then
            κ k (κ (r j)⁻¹ (T fun b : Fin d => v (finProdFinEquiv (j, b)))) else 0 := by
      split_ifs with hij
      · rw [hTi' _ hij, ← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
        congr 2
        group
      · rw [extendByZero_of_not_mem τ hij, Matrix.zero_mulVec, map_zero, map_zero]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hrj : ∀ j k, ∃! i : Fin m, r i * k * (r j)⁻¹ ∈ H := by
      intro j k
      obtain ⟨i, hi, hu⟩ := hr (r j * k⁻¹)
      refine ⟨i, ?_, fun i' hi' => hu i' ?_⟩
      · show r i * k * (r j)⁻¹ ∈ H
        have : r i * k * (r j)⁻¹ = (r j * k⁻¹ * (r i)⁻¹)⁻¹ := by group
        rw [this]
        exact H.inv_mem hi
      · show r j * k⁻¹ * (r i')⁻¹ ∈ H
        have hi'' : r i' * k * (r j)⁻¹ ∈ H := hi'
        have : r j * k⁻¹ * (r i')⁻¹ = (r i' * k * (r j)⁻¹)⁻¹ := by group
        rw [this]
        exact H.inv_mem hi''
    obtain ⟨i₀, hi₀, hu⟩ := hrj j k
    rw [Finset.sum_eq_single i₀, ite_eq_left hi₀]
    · intro i _ hi
      rw [ite_eq_right fun h => hi (hu i h)]
    · intro h
      exact absurd (Finset.mem_univ i₀) h

theorem inducedIntertwiner_injective (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (κ : Representation ℂ K V) :
    Function.Injective (inducedIntertwiner (d := d) r κ) := by
  obtain ⟨j₀, hj₀, hu⟩ := hr 1
  intro S T hST
  refine LinearMap.ext fun x => ?_
  let v : Fin (m * d) → ℂ := fun p =>
    if (finProdFinEquiv.symm p).1 = j₀ then x (finProdFinEquiv.symm p).2 else 0
  have hv (i : Fin m) : (fun a : Fin d => v (finProdFinEquiv (i, a))) =
      if i = j₀ then x else 0 := by
    funext a
    simp only [v, Equiv.symm_apply_apply]
    split_ifs <;> rfl
  have key (U : (Fin d → ℂ) →ₗ[ℂ] V) : inducedIntertwiner r κ U v = κ (r j₀)⁻¹ (U x) := by
    rw [inducedIntertwiner_apply, Finset.sum_eq_single j₀]
    · rw [hv, ite_eq_left rfl]
    · intro i _ hi
      rw [hv, ite_eq_right hi, map_zero, map_zero]
    · intro h
      exact absurd (Finset.mem_univ j₀) h
  have h := congrArg (fun U => U v) hST
  simp only [key] at h
  have hinj : Function.Injective (κ (r j₀)⁻¹) := by
    intro a b hab
    have := congrArg (κ (r j₀)) hab
    rwa [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, ← Module.End.mul_apply,
      ← map_mul, mul_inv_cancel, map_one] at this
  exact hinj h

/-- **Admissibility passes to an open subgroup of finite index.** If `H` is open in `K`, `r` is a
family of right coset representatives and `W` is a `K`-stable subspace admissible for `K`, then `W`
is admissible for `H`. -/
theorem isAdmissible_comp_subtype [TopologicalSpace K] [IsTopologicalGroup K]
    (hH : IsOpen (H : Set K)) (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H)
    (κ : Representation ℂ K V) {W : Submodule ℂ V} (hW : ∀ (k : K), ∀ x ∈ W, κ k x ∈ W)
    (hadm : IsAdmissible κ W) : IsAdmissible (κ.comp H.subtype) W := by
  intro d τ hτ
  have hfd := hadm (m * d) (inducedMatrixHom hr τ) (continuous_inducedMatrixHom hH hr τ hτ)
  let f : intertwiners (κ.comp H.subtype) W d τ →ₗ[ℂ]
      intertwiners κ W (m * d) (inducedMatrixHom hr τ) :=
    { toFun := fun T => ⟨inducedIntertwiner r κ T.1, inducedIntertwiner_mem hr κ hW τ T.2⟩
      map_add' := fun S T => by
        apply Subtype.ext
        simp only [Submodule.coe_add, inducedIntertwiner, LinearMap.comp_add, LinearMap.add_comp,
          Finset.sum_add_distrib]
      map_smul' := fun c T => by
        apply Subtype.ext
        simp only [SetLike.val_smul, inducedIntertwiner, LinearMap.comp_smul, LinearMap.smul_comp,
          Finset.smul_sum, RingHom.id_apply] }
  have hf : Function.Injective f := fun S T h =>
    Subtype.ext (inducedIntertwiner_injective hr κ (congrArg Subtype.val h))
  exact Module.Finite.of_injective f hf

end Langlands.Automorphic.PlaceComponent

namespace Langlands.Archimedean

variable {G : Type*} [Group G] [TopologicalSpace G] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E]

/-- Admissibility relative to a subgroup passes to every larger subgroup: a `K`-intertwiner from
`τ` is an `H`-intertwiner from the restriction of `τ` to `H`. -/
theorem IsAdmissible.mono {π : G →* (E →L[ℂ] E)} {H K : Subgroup G} (hHK : H ≤ K)
    (hH : IsAdmissible π H) : IsAdmissible π K := by
  intro d τ hτ
  have hinc : Continuous (Subgroup.inclusion hHK) :=
    show Continuous fun x : H => (⟨x.1, hHK x.2⟩ : K) from continuous_subtype_val.subtype_mk _
  have := hH d (τ.comp (Subgroup.inclusion hHK)) (hτ.comp hinc)
  refine Submodule.finiteDimensional_of_le
    (S₂ := intertwiners π H d (τ.comp (Subgroup.inclusion hHK))) ?_
  intro T hT k x
  exact hT ⟨k, hHK k.2⟩ x

/-- `Langlands.Archimedean.IsAdmissible` relative to `K` is the admissibility
`Langlands.Automorphic.PlaceComponent.IsAdmissible` of the whole space for the restriction of the
representation to `K`. -/
theorem isAdmissible_iff_placeComponent {π : G →* (E →L[ℂ] E)} (K : Subgroup G) :
    IsAdmissible π K ↔ Langlands.Automorphic.PlaceComponent.IsAdmissible
      ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π).comp K.subtype) ⊤ := by
  have heq (d : ℕ) (τ : K →* Matrix (Fin d) (Fin d) ℂ) :
      Langlands.Automorphic.PlaceComponent.intertwiners
        ((ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π).comp K.subtype) ⊤ d τ =
        intertwiners π K d τ := by
    ext T
    exact ⟨fun h => h.2, fun h => ⟨fun _ => Submodule.mem_top, h⟩⟩
  constructor
  · intro h d τ hτ
    rw [heq]
    exact h d τ hτ
  · intro h d τ hτ
    rw [← heq]
    exact h d τ hτ

/-- **Admissibility passes to an open subgroup of finite index.** Let `H ≤ K` be subgroups of a
topological group `G` with `H` open in `K`, and let `r` be right coset representatives of `H` in
`K`. A representation admissible relative to `K` is admissible relative to `H`. -/
theorem IsAdmissible.of_finiteIndex [IsTopologicalGroup G] {π : G →* (E →L[ℂ] E)}
    {H K : Subgroup G} (hHK : H ≤ K) (hopen : IsOpen ((H.subgroupOf K : Subgroup K) : Set K))
    {m : ℕ} (r : Fin m → K) (hr : ∀ x : K, ∃! j : Fin m, x * (r j)⁻¹ ∈ H.subgroupOf K)
    (hK : IsAdmissible π K) : IsAdmissible π H := by
  let κ : Representation ℂ K E :=
    (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π).comp K.subtype
  have hH := Langlands.Automorphic.PlaceComponent.isAdmissible_comp_subtype hopen hr κ
    (fun _ _ _ => Submodule.mem_top) ((isAdmissible_iff_placeComponent K).mp hK)
  intro d τ hτ
  let e := Subgroup.subgroupOfEquivOfLe hHK
  have he : Continuous e.toMonoidHom :=
    show Continuous fun x : H.subgroupOf K => (⟨x.1.1, x.2⟩ : H) from
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hfd := hH d (τ.comp e.toMonoidHom) (hτ.comp he)
  have heq : Langlands.Automorphic.PlaceComponent.intertwiners (κ.comp (H.subgroupOf K).subtype)
      ⊤ d (τ.comp e.toMonoidHom) = intertwiners π H d τ := by
    ext T
    constructor
    · rintro ⟨-, h⟩ k x
      exact h (e.symm k) x
    · intro h
      exact ⟨fun _ => Submodule.mem_top, fun k x => h (e k) x⟩
  rw [heq] at hfd
  exact hfd

end Langlands.Archimedean
