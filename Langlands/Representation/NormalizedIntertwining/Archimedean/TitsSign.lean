import Langlands.Representation.NormalizedIntertwining.Archimedean.CentralSign

/-!
# The product of the archimedean Weyl representatives of `σ` and `σ⁻¹`

`t = w_{σ⁻¹} w_σ` is the image in `GL_N(F)` of the element of the block Levi whose block `i` is
`(-1)^{e_i}`, `e_i = ∑_{j : {i, j} inverted by σ} N_j`. On slices with values in the tensor
product of the `K`-finite vectors, left translation by `t` is the scalar
`∏_{(i,j) ∈ inv(σ)} c_i^{N_j} c_j^{N_i}` when `-1` acts on the `K`-finite vectors of `π_i` by `c_i`.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}

private theorem blockPermutation_index_at (σ : Equiv.Perm (Fin B.length))
    (i : Fin B.length) (a : Fin (B.size i)) :
    B.blockPermutation σ⁻¹ (B.index i a) =
      (permutedShape B σ).index (σ i) (Fin.cast (by simp [permutedShape]) a) := by
  obtain ⟨j, rfl⟩ := (σ⁻¹ : Equiv.Perm (Fin B.length)).surjective i
  rw [B.blockPermutation_index]
  apply Fin.ext
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  exact congrArg (fun k : Fin B.length =>
    (∑ x : Fin k.val, (B.permute σ⁻¹).size (Fin.castLE k.isLt.le x)) + a.val)
      (σ.apply_symm_apply j).symm

private theorem inverse_blockPermutation (σ : Equiv.Perm (Fin B.length)) :
    (permutedShape B σ).blockPermutation (σ⁻¹)⁻¹ = (B.blockPermutation σ⁻¹)⁻¹ := by
  apply Equiv.ext
  intro x
  obtain ⟨⟨j, a⟩, rfl⟩ := (permutedShape B σ).indexEquiv.surjective x
  change (permutedShape B σ).blockPermutation (σ⁻¹)⁻¹ ((permutedShape B σ).index j a) =
    (B.blockPermutation σ⁻¹).symm ((B.permute σ⁻¹).index j a)
  rw [B.blockPermutation_symm_index σ⁻¹ j a]
  let τ : Equiv.Perm (Fin (permutedShape B σ).length) :=
    show Equiv.Perm (Fin B.length) from (σ⁻¹)⁻¹
  change (permutedShape B σ).blockPermutation τ ((permutedShape B σ).index j a) = _
  obtain ⟨i, rfl⟩ := τ.surjective j
  refine ((permutedShape B σ).blockPermutation_index τ i a).trans ?_
  apply Fin.ext
  simp only [BlockShape.index, Function.Embedding.coeFn_mk, BlockShape.indexEquiv,
    Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply]
  have hτ (k : Fin B.length) : σ⁻¹ (τ k) = k := by
    change (σ⁻¹ : Equiv.Perm (Fin B.length)) ((σ⁻¹)⁻¹ k) = k
    exact (σ⁻¹ : Equiv.Perm (Fin B.length)).apply_symm_apply k
  change (∑ x : Fin i.val, B.size (σ⁻¹ (τ (Fin.castLE i.isLt.le x)))) + a.val =
    (∑ x : Fin (σ⁻¹ (τ i)).val, B.size (Fin.castLE (σ⁻¹ (τ i)).isLt.le x)) + a.val
  calc
    _ = (∑ x : Fin i.val, B.size (Fin.castLE i.isLt.le x)) + a.val :=
      congrArg (· + a.val) (Finset.sum_congr rfl fun x _ => congrArg B.size (hτ _))
    _ = _ := congrArg (fun k : Fin B.length =>
      (∑ x : Fin k.val, B.size (Fin.castLE k.isLt.le x)) + a.val) (hτ i).symm

private theorem index_lt_index_iff_of_ne {i j : Fin B.length} (hne : i ≠ j)
    (a : Fin (B.size i)) (b : Fin (B.size j)) :
    B.index i a < B.index j b ↔ i < j :=
  ⟨fun h => (lt_or_gt_of_ne hne).resolve_right
      (fun hji => (not_lt_of_gt (B.index_lt_index_of_block_lt hji b a)) h),
    fun hij => B.index_lt_index_of_block_lt hij a b⟩

private theorem coordinate_inversion (σ : Equiv.Perm (Fin B.length))
    (i j : Fin B.length) (a : Fin (B.size i)) (b : Fin (B.size j)) :
    (B.index i a < B.index j b ∧
      B.blockPermutation σ⁻¹ (B.index j b) < B.blockPermutation σ⁻¹ (B.index i a)) ↔
      i < j ∧ σ j < σ i := by
  rw [blockPermutation_index_at, blockPermutation_index_at]
  by_cases hij : i = j
  · subst j
    simp only [(Geometric.index_strictMono B i).lt_iff_lt,
      (Geometric.index_strictMono (permutedShape B σ) (σ i)).lt_iff_lt, Fin.lt_def,
      Fin.val_cast, lt_self_iff_false, false_and]
    exact ⟨fun h => lt_asymm h.1 h.2, False.elim⟩
  · rw [index_lt_index_iff_of_ne hij,
      index_lt_index_iff_of_ne (B := permutedShape B σ) (Ne.symm (σ.injective.ne hij))]

/-- Counting a union of whole blocks in any coordinate numbering. -/
private theorem card_coordinates (τ : Equiv.Perm (Fin N))
    (P : Fin N → Prop) [DecidablePred P] (Q : Fin B.length → Prop) [DecidablePred Q]
    (h : ∀ i a, P (τ (B.index i a)) ↔ Q i) :
    (Finset.univ.filter P).card = ∑ i ∈ Finset.univ.filter Q, B.size i := by
  let e := B.indexEquiv.trans τ
  have he : ((Finset.univ.filter Q).sigma
      (fun i => (Finset.univ : Finset (Fin (B.size i))))).map e.toEmbedding =
      Finset.univ.filter P := by
    ext z
    obtain ⟨⟨j, a⟩, rfl⟩ := e.surjective z
    simp only [Finset.mem_map, Equiv.coe_toEmbedding, e.injective.eq_iff, exists_eq_right,
      Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
    exact (h j a).symm
  rw [← he, Finset.card_map, Finset.card_sigma]
  simp

private def blockSignExponent (σ : Equiv.Perm (Fin B.length)) (i : Fin B.length) : ℕ :=
  (∑ j ∈ Finset.univ.filter (fun j => i < j ∧ σ j < σ i), B.size j) +
    ∑ j ∈ Finset.univ.filter (fun j => j < i ∧ σ i < σ j), B.size j

private theorem titsExponent_pair (σ : Equiv.Perm (Fin B.length))
    (i : Fin B.length) (a : Fin (B.size i)) :
    let τ := B.blockPermutation σ⁻¹
    titsExponent τ (B.index i a) + titsExponent τ⁻¹ (τ (B.index i a)) =
      blockSignExponent (B := B) σ i := by
  dsimp only [titsExponent, blockSignExponent]
  congr 1
  · exact card_coordinates 1 _ _ (coordinate_inversion σ i · a ·)
  · apply card_coordinates (B.blockPermutation σ⁻¹)
    intro j b
    have hinv (x : Fin N) : (B.blockPermutation σ⁻¹)⁻¹ ((B.blockPermutation σ⁻¹) x) = x :=
      (B.blockPermutation σ⁻¹).symm_apply_apply x
    simpa only [hinv, and_comm] using coordinate_inversion σ j i b a

private theorem prod_blockSignExponent (σ : Equiv.Perm (Fin B.length))
    (c : Fin B.length → ℂ) :
    (∏ i, c i ^ blockSignExponent (B := B) σ i) =
      ∏ ij ∈ permutationInversions B.length σ, c ij.1 ^ B.size ij.2 * c ij.2 ^ B.size ij.1 := by
  simp only [blockSignExponent, pow_add, Finset.prod_mul_distrib]
  congr 1
  · simp_rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_filter, ← Fintype.prod_prod_type',
      permutationInversions, Finset.prod_filter]
  · simp_rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_filter, ← Fintype.prod_prod_type_right',
      permutationInversions, Finset.prod_filter]

private theorem titsLift_inv_mul_entry (τ : Equiv.Perm (Fin N)) (x y : Fin N) :
    (titsLift F τ⁻¹ * titsLift F τ) x y =
      if x = y then (-1 : F) ^ (titsExponent τ x + titsExponent τ⁻¹ (τ x)) else 0 := by
  unfold titsLift
  rw [mul_assoc, permutation_mul_entry, inv_inv]
  change (Matrix.diagonal (fun j => (-1 : F) ^ titsExponent τ⁻¹ j) *
    (↑(permutation N F τ * titsSign F τ) : Matrix (Fin N) (Fin N) F)) (τ x) y = _
  rw [Matrix.diagonal_mul]
  change (-1 : F) ^ titsExponent τ⁻¹ (τ x) *
    (permutation N F τ * titsSign F τ) (τ x) y = _
  rw [permutation_mul_entry, show τ⁻¹ (τ x) = x from τ.symm_apply_apply x]
  by_cases h : x = y <;> simp [titsSign, h, pow_add, mul_comm]

/-- The element of the block Levi whose block `i` is `(-1)^{e_i}`. -/
private def weylProductLevi (σ : Equiv.Perm (Fin B.length)) : B.Levi F :=
  fun i => (-1 : Langlands.GeneralLinear (B.size i) F) ^ blockSignExponent (B := B) σ i

private theorem neg_one_pow_entry {n : ℕ} (e : ℕ) (a b : Fin n) :
    (((-1 : Langlands.GeneralLinear n F) ^ e : Langlands.GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) a b = if a = b then (-1 : F) ^ e else 0 := by
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rcases Nat.even_or_odd e with he | he
  · simp [he.neg_one_pow, Matrix.one_apply]
  · simp [he.neg_one_pow, Matrix.one_apply, apply_ite]

private theorem weylProduct_eq_levi (σ : Equiv.Perm (Fin B.length)) :
    weylRepresentative F (permutedShape B σ)
        (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) * weylRepresentative F B σ =
      B.leviEmbedding F (weylProductLevi (F := F) σ) := by
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
  change (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ :
    Langlands.GeneralLinear N F) (B.index i a) (B.index j b) =
    B.leviEmbedding F (weylProductLevi (F := F) σ) (B.index i a) (B.index j b)
  rw [weylRepresentative, weylRepresentative, inverse_blockPermutation, titsLift_inv_mul_entry,
    titsExponent_pair]
  by_cases hij : i = j
  · subst j
    rw [B.leviEmbedding_apply_same]
    simp only [weylProductLevi, neg_one_pow_entry, (B.index i).injective.eq_iff]
  · have hne : B.index i a ≠ B.index j b :=
      fun h => hij (congrArg Sigma.fst (B.indexEquiv.injective h))
    rw [ite_eq_right hne, B.leviEmbedding_apply_ne F _ a b hij]

private theorem toUnits_neg_one {n : ℕ} :
    Unitary.toUnits (-1 : Matrix.unitaryGroup (Fin n) F) =
      (-1 : Langlands.GeneralLinear n F) :=
  Units.ext rfl

private theorem kFinite_mul_neg_one_pow {n : ℕ} (b : Block F n) (c : ℂ)
    (hc : ∀ v, b.gkRep (-1) v = c • v) (v : b.KFinite) (e : ℕ)
    (x : Langlands.GeneralLinear n F) :
    (v : Langlands.GeneralLinear n F → ℂ) (x * (-1) ^ e) =
      c ^ e * (v : Langlands.GeneralLinear n F → ℂ) x := by
  induction e generalizing x with
  | zero => simp
  | succ e ih =>
    have h1 : (v : Langlands.GeneralLinear n F → ℂ) (x * (-1) ^ e * (-1)) =
        c * (v : Langlands.GeneralLinear n F → ℂ) (x * (-1) ^ e) := by
      have := congrArg (fun w : b.KFinite => (w : Langlands.GeneralLinear n F → ℂ)
        (x * (-1) ^ e)) (hc v)
      simpa [Block.gkRep, kFiniteRep_apply_coe, toUnits_neg_one,
        Whittaker.rightTranslation] using this
    rw [pow_succ, ← mul_assoc, h1, ih, pow_succ]
    ring

private theorem normalizedDeterminantAbs_neg_one_pow {n : ℕ} (e : ℕ) :
    normalizedDeterminantAbs F n ((-1 : Langlands.GeneralLinear n F) ^ e) = 1 := by
  have h2 : (normalizedDeterminantAbs F n (-1)) ^ 2 = 1 := by
    rw [← map_pow, neg_one_sq, map_one]
  have h1 : normalizedDeterminantAbs F n (-1) = 1 := by
    apply Units.ext
    have h := congrArg (fun u : NNReal ˣ => (u : NNReal)) h2
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at h
    simpa using (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).mp h
  rw [map_pow, h1, one_pow]

private theorem inducingCharacter_mul_weylProductLevi (σ : Equiv.Perm (Fin B.length))
    (s : Fin B.length → ℂ) (m : B.Levi F) :
    inducingCharacter B s (m * weylProductLevi (F := F) σ) = inducingCharacter B s m := by
  unfold inducingCharacter
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.mul_apply, map_mul, weylProductLevi, normalizedDeterminantAbs_neg_one_pow, mul_one]

private theorem slice_levi_weylProduct (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (f : Langlands.GeneralLinear N F → ℂ) (g : Langlands.GeneralLinear N F) :
    slice B s f (B.leviEmbedding F (weylProductLevi (F := F) σ) * g) =
      fun m => slice B s f g (m * weylProductLevi (F := F) σ) := by
  funext m
  simp only [slice, inducingCharacter_mul_weylProductLevi, map_mul, mul_assoc]

/-- Left translation by `t = w_{σ⁻¹} w_σ` acts on a slice with values in the tensor product of
the `K`-finite vectors by the scalar `∏_{(i,j) ∈ inv(σ)} c_i^{N_j} c_j^{N_i}`, when `-1` acts on
the `K`-finite vectors of `π_i` by `c_i`. -/
theorem slice_weylProduct_mul (π : Blocks F B) (σ : Equiv.Perm (Fin B.length))
    (c : Fin B.length → ℂ) (hc : ∀ i v, (π i).gkRep (-1) v = c i • v)
    (s : Fin B.length → ℂ) (f : Langlands.GeneralLinear N F → ℂ)
    (g : Langlands.GeneralLinear N F) (hg : slice B s f g ∈ kFiniteLeviProduct π) :
    slice B s f (weylRepresentative F (permutedShape B σ)
          (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) *
        weylRepresentative F B σ * g) =
      (∏ ij ∈ permutationInversions B.length σ, c ij.1 ^ B.size ij.2 * c ij.2 ^ B.size ij.1) •
        slice B s f g := by
  rw [weylProduct_eq_levi, slice_levi_weylProduct, ← prod_blockSignExponent]
  set C := ∏ i, c i ^ blockSignExponent (B := B) σ i
  suffices h : ∀ φ ∈ kFiniteLeviProduct π,
      (fun m => φ (m * weylProductLevi (F := F) σ)) = C • φ from h _ hg
  intro φ hφ
  induction hφ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨v, rfl⟩ := hφ
    funext m
    simp only [kFiniteProduct, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, weylProductLevi,
      kFinite_mul_neg_one_pow (π _) (c _) (hc _), C, ← Finset.prod_mul_distrib]
  | zero => funext m; simp
  | add φ ψ _ _ hφ hψ =>
    funext m
    have h1 := congrFun hφ m
    have h2 := congrFun hψ m
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [h1, h2, mul_add]
  | smul a φ _ hφ =>
    funext m
    have h1 := congrFun hφ m
    simp only [Pi.smul_apply, smul_eq_mul] at h1 ⊢
    rw [h1]
    ring

end Langlands.NormalizedIntertwining.Archimedean
