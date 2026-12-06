import Langlands.Representation.NormalizedIntertwining.CompactExtension

/-!
# The product of the Weyl representatives of `σ` and `σ⁻¹`

`t = w_{σ⁻¹} w_σ` is the diagonal matrix with entry `(-1)^{e_i}` on the coordinates of block
`i`, `e_i = ∑_{j : {i, j} inverted by σ} N_j`. On `I(π, s)`, left translation by `t` is the
scalar `∏_{(i,j) ∈ inv(σ)} c_i^{N_j} c_j^{N_i}` when `π_i(-1) = c_i`. See the paired
Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
variable {N : ℕ} {B : BlockShape N}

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
    rfl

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
      if x = y then (-1 : F.Carrier) ^ (titsExponent τ x + titsExponent τ⁻¹ (τ x)) else 0 := by
  unfold titsLift
  rw [mul_assoc, permutation_mul_entry, inv_inv]
  change (Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent τ⁻¹ j) *
    (↑(permutation N F.Carrier τ * titsSign F τ) : Matrix (Fin N) (Fin N) F.Carrier)) (τ x) y = _
  rw [Matrix.diagonal_mul]
  change (-1 : F.Carrier) ^ titsExponent τ⁻¹ (τ x) *
    (permutation N F.Carrier τ * titsSign F τ) (τ x) y = _
  rw [permutation_mul_entry, show τ⁻¹ (τ x) = x from τ.symm_apply_apply x]
  by_cases h : x = y <;> simp [titsSign, h, pow_add, mul_comm]

private def weylProductLevi (σ : Equiv.Perm (Fin B.length)) : B.Levi F.Carrier :=
  fun i => GeneralLinear.scalar ((-1 : F.Carrierˣ) ^ blockSignExponent (B := B) σ i)

private theorem weylProduct_eq_levi (σ : Equiv.Perm (Fin B.length)) :
    weylRepresentative (F := F) (permutedShape B σ) σ⁻¹ * weylRepresentative B σ =
      (B.leviInParabolic F.Carrier (weylProductLevi (F := F) σ) : GeneralLinear N F.Carrier) := by
  apply Units.ext
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := B.indexEquiv.surjective y
  change (weylRepresentative (F := F) (permutedShape B σ) σ⁻¹ *
    weylRepresentative B σ : GeneralLinear N F.Carrier) (B.index i a) (B.index j b) =
    B.leviEmbedding F.Carrier (weylProductLevi (F := F) σ) (B.index i a) (B.index j b)
  rw [weylRepresentative, weylRepresentative, inverse_blockPermutation, titsLift_inv_mul_entry,
    titsExponent_pair]
  by_cases hij : i = j
  · subst j
    rw [B.leviEmbedding_apply_same]
    let e := blockSignExponent (B := B) σ i
    change (if B.index i a = B.index i b then (-1 : F.Carrier) ^ e else 0) =
      Matrix.diagonal (fun _ : Fin (B.size i) => ↑((-1 : F.Carrierˣ) ^ e)) a b
    simp [Matrix.diagonal_apply, (B.index i).injective.eq_iff, Units.val_pow_eq_pow_val]
  · have hne : B.index i a ≠ B.index j b :=
      fun h => hij (congrArg Sigma.fst (B.indexEquiv.injective h))
    rw [ite_eq_right hne, B.leviEmbedding_apply_ne F.Carrier _ a b hij]

private theorem weylProductLevi_power (σ : Equiv.Perm (Fin B.length)) (i : Fin B.length) :
    weylProductLevi (F := F) σ i =
      (-1 : GeneralLinear (B.size i) F.Carrier) ^ blockSignExponent (B := B) σ i := by
  unfold weylProductLevi
  rw [map_pow]
  congr 1
  apply Units.ext
  ext a b
  change Matrix.diagonal (fun _ => ((-1 : F.Carrierˣ) : F.Carrier)) a b = (-1 : Matrix _ _ _) a b
  by_cases h : a = b <;> simp [h]

private theorem blockTensor_weylProductLevi {π : Blocks.{uF, uV} T B}
    (σ : Equiv.Perm (Fin B.length)) (c : Fin B.length → ℂ)
    (hc : ∀ i, ∀ v, letI := T.topology; (π i).representation (-1) v = c i • v) :
    letI := T.topology
    B.blockTensor (fun i => (π i).representation) (weylProductLevi (F := F) σ) =
      (∏ i, c i ^ blockSignExponent (B := B) σ i) • (1 : Module.End ℂ (BlockTensor T B π)) := by
  let := T.topology
  have hact (i : Fin B.length) :
      (π i).representation (weylProductLevi (F := F) σ i) =
        c i ^ blockSignExponent (B := B) σ i • (1 : Module.End ℂ (π i).obj) := by
    have hi : (π i).representation (-1) = c i • (1 : Module.End ℂ (π i).obj) :=
      LinearMap.ext (hc i)
    rw [weylProductLevi_power, map_pow, hi, smul_pow, one_pow]
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro v
  simp only [LinearMap.compMultilinearMap_apply, BlockShape.blockTensor_tprod, hact,
    LinearMap.smul_apply, Module.End.one_apply, MultilinearMap.map_smul_univ]

private theorem determinantNorm_weylProductLevi (σ : Equiv.Perm (Fin B.length))
    (i : Fin B.length) : T.determinantNorm (B.size i) (weylProductLevi (F := F) σ i) = 1 := by
  have hneg : T.normalizedAbsUnits (-1) = 1 := by
    apply Units.ext
    apply NNReal.eq
    simp only [T.normalizedAbsUnits_coe, Units.coe_neg_one, Units.val_one, NNReal.coe_one]
    change RankinSelberg.normalizedAbsoluteValue T (-1) = 1
    simp
  unfold weylProductLevi
  rw [T.determinantNorm_scalar, map_pow, hneg]
  simp only [one_pow]

private theorem inducingAction_weylProductLevi {π : Blocks.{uF, uV} T B} (s : Fin B.length → ℂ)
    (σ : Equiv.Perm (Fin B.length)) (c : Fin B.length → ℂ)
    (hc : ∀ i, ∀ v, letI := T.topology; (π i).representation (-1) v = c i • v)
    (v : BlockTensor T B π) :
    inducingAction π s (B.leviInParabolic F.Carrier (weylProductLevi (F := F) σ)) v =
      (∏ i, c i ^ blockSignExponent (B := B) σ i) • v := by
  let := T.topology
  let m := weylProductLevi (F := F) σ
  let q := B.leviInParabolic F.Carrier m
  have hnorm (i : Fin B.length) : T.determinantNorm (B.size i) (m i) = 1 :=
    determinantNorm_weylProductLevi σ i
  have hmod : T.parabolicHalfModulus B q = 1 := by
    rw [T.parabolicHalfModulus_section B m, T.leviHalfModulus_eq_one B m, T.leviModulus_apply B m]
    simp only [hnorm, one_pow, div_one, Finset.prod_const_one]
  have ht : ∀ i, (T.determinantComplexPower (B.size i) (s i) (m i) : ℂ) = 1 := by
    intro i
    rw [T.determinantComplexPower_apply, hnorm]
    simp
  change ((T.parabolicHalfModulus B q : ℂ) •
    B.blockTensor (fun i => (twistedBlocks T B π s i).representation)
      (B.leviProjection F.Carrier q)) v = _
  rw [hmod, Units.val_one, one_smul, B.leviProjection_section F.Carrier m,
    blockTensor_twistedBlocks (π := π) s m, blockTensor_weylProductLevi σ c hc]
  simp only [ht, Finset.prod_const_one, one_smul]
  rfl

/-- Left translation by `w_{σ⁻¹} w_σ` on `I(π, s)` is the product of the central signs over
the inversions of `σ`. -/
theorem inducedEval_weylProduct_mul {π : Blocks.{uF, uV} T B} {s : Fin B.length → ℂ}
    (σ : Equiv.Perm (Fin B.length)) (c : Fin B.length → ℂ)
    (hc : ∀ i, ∀ v, letI := T.topology; (π i).representation (-1) v = c i • v)
    (f : induced T B π s) (k : GeneralLinear N F.Carrier) :
    inducedEval f (weylRepresentative (F := F) (permutedShape B σ)
        (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) * weylRepresentative B σ * k) =
      (∏ ij ∈ permutationInversions B.length σ, c ij.1 ^ B.size ij.2 * c ij.2 ^ B.size ij.1) •
        inducedEval f k := by
  let q := B.leviInParabolic F.Carrier (weylProductLevi (F := F) σ)
  calc
    _ = inducedEval f ((q : GeneralLinear N F.Carrier) * k) :=
      congrArg (fun w : GeneralLinear N F.Carrier => inducedEval f (w * k))
        (weylProduct_eq_levi (F := F) σ)
    _ = inducingAction π s q (inducedEval f k) := inducedEval_parabolic_mul f q k
    _ = (∏ i, c i ^ blockSignExponent (B := B) σ i) • inducedEval f k :=
      inducingAction_weylProductLevi s σ c hc (inducedEval f k)
    _ = _ := congrArg (fun z : ℂ => z • inducedEval f k) (prod_blockSignExponent σ c)

end Langlands.NormalizedIntertwining
