import Langlands.AllFieldBZ.Representation.Classification.EndpointScalars
import Langlands.AllFieldBZ.Representation.Classification.EndpointLower
import Langlands.Representation.Jacquet.StablePairingProof

/-! # Proper initial block products have norm less than one

The block modulus calculation follows `ProductLeviNecessityTest`. The Jacquet
map and a compact average realize the character as a geometric progression
of matrix coefficients. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint

open Langlands.GeneralLinear

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

open scoped NNReal Topology TensorProduct
open Langlands.LocalFactor.LocalAbelian (uniformizerUnit)
open Langlands.Classification (HasScalarCharacter IsIrreducibleSubrepresentation)
open Langlands.CuspidalSupport.QuasicuspidalEmbedding (nontrivial_of_isIrreducible)
open MeasureTheory

variable {n : ℕ} (B : BlockShape n)

theorem prod_zpow_eq_zpow_sum {ι : Type*} (s : Finset ι) (a : ℝ) (ha : a ≠ 0) (f : ι → ℤ) :
    ∏ i ∈ s, a ^ f i = a ^ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, zpow_add₀ ha]

/-- Block scalars with absolute values `q ^ (-f l)` and `f` antitone are weakly contracting. -/
theorem isWeaklyContracting_of_abs (c : Fin B.length → F.Carrierˣ) (f : Fin B.length → ℤ)
    (hf : ∀ l, T.normalizedAbs (c l : F.Carrier) = (T.residueCardinality : ℝ) ^ (-f l))
    (hanti : ∀ l l', l < l' → f l' ≤ f l) : B.IsWeaklyContracting_allFieldBZ T c := by
  intro l l' hll'
  have hq := residueCardinality_gt_one_real T
  rw [BlockShape.blockScalarRatio_apply_allFieldBZ, map_mul, map_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, NNReal.coe_mul, NNReal.coe_inv, T.normalizedAbsUnits_coe,
    T.normalizedAbsUnits_coe, hf, hf, ← zpow_neg, ← zpow_add₀ (by positivity)]
  apply zpow_le_one_of_nonpos₀ hq.le
  linarith [hanti l l' hll']

/-- The modulus of block scalars with absolute values `q ^ (-f l)`. -/
theorem leviModulus_blockScalarLevi_of_abs (c : Fin B.length → F.Carrierˣ)
    (f : Fin B.length → ℤ)
    (hf : ∀ l, T.normalizedAbs (c l : F.Carrier) = (T.residueCardinality : ℝ) ^ (-f l)) :
    ((T.leviModulus B (B.blockScalarLevi F.Carrier c) : ℝ≥0) : ℝ) =
      (T.residueCardinality : ℝ) ^ (-∑ l, ∑ l' ∈ Finset.univ.filter (fun l' => l < l'),
        (f l - f l') * ((B.size l * B.size l' : ℕ) : ℤ)) := by
  have hq0 : (T.residueCardinality : ℝ) ≠ 0 :=
    (zero_lt_one.trans (residueCardinality_gt_one_real T)).ne'
  rw [T.leviModulus_apply, Units.coe_prod, NNReal.coe_prod, ← Finset.sum_neg_distrib,
    ← prod_zpow_eq_zpow_sum _ _ hq0]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [Units.coe_prod, NNReal.coe_prod, ← Finset.sum_neg_distrib,
    ← prod_zpow_eq_zpow_sum _ _ hq0]
  refine Finset.prod_congr rfl fun l' _ => ?_
  rw [Units.val_div_eq_div_val, NNReal.coe_div, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, NNReal.coe_pow, NNReal.coe_pow, BlockShape.blockScalarLevi_apply,
    BlockShape.blockScalarLevi_apply, T.determinantNorm_scalar, T.determinantNorm_scalar,
    Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, NNReal.coe_pow, NNReal.coe_pow,
    T.normalizedAbsUnits_coe, T.normalizedAbsUnits_coe, hf, hf, ← pow_mul, ← pow_mul,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_sub₀ hq0]
  congr 1
  push_cast
  ring

/-- The number of coordinates whose block satisfies a predicate. -/
theorem card_filter_block (P : Fin B.length → Prop) [DecidablePred P] :
    (Finset.univ.filter fun x : Fin n => P (B.indexEquiv.symm x).1).card =
      ∑ l, if P l then B.size l else 0 := by
  rw [Finset.card_filter, ← B.indexEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

def cut (k : ℕ) : Fin B.length → F.Carrierˣ :=
  fun i => if i.val < k then uniformizerUnit T else 1

def cutSet (k : ℕ) := Finset.univ.filter fun x : Fin n => (B.indexEquiv.symm x).1.val < k

theorem cut_abs (k : ℕ) (l : Fin B.length) :
    T.normalizedAbs (cut T B k l : F.Carrier) =
      (T.residueCardinality : ℝ) ^ (-(if l.val < k then (1 : ℤ) else 0)) := by
  unfold cut
  split_ifs
  · rw [uniformizer_abs, zpow_neg_one]
  · simp [T.normalizedAbs_one]

theorem weak_cut (k : ℕ) : B.IsWeaklyContracting_allFieldBZ T (cut T B k) := by
  refine isWeaklyContracting_of_abs T B _ (fun l => if l.val < k then 1 else 0)
    (cut_abs T B k) fun l l' hll' => ?_
  have : l.val < l'.val := hll'
  split_ifs <;> omega

theorem cut_diagonal (k : ℕ) :
    (B.blockScalar F.Carrier (cut T B k) : Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => if a ∈ cutSet B k then T.uniformizer else 1) := by
  rw [ProductLeviChamber.blockScalar_val]
  congr 1
  funext x
  simp only [cutSet, cut, Finset.mem_filter, Finset.mem_univ, true_and]
  split_ifs <;> rfl

theorem cut_modulus (k : ℕ) :
    ((T.leviModulus B (B.blockScalarLevi F.Carrier (cut T B k)) : ℝ≥0) : ℝ) =
      (T.residueCardinality : ℝ) ^ (-(((cutSet B k).card * (cutSet B k)ᶜ.card : ℕ) : ℤ)) := by
  rw [leviModulus_blockScalarLevi_of_abs T B _ (fun l => if l.val < k then 1 else 0)
    (cut_abs T B k)]
  congr 2
  rw [cutSet, Finset.compl_filter, card_filter_block B (fun l => l.val < k),
    card_filter_block B (fun l => ¬ l.val < k)]
  push_cast
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun l' _ => ?_
  have h : l < l' ↔ l.val < l'.val := Iff.rfl
  by_cases hll' : l < l'
  · have := h.mp hll'
    simp only [hll', ↓reduceIte]
    split_ifs <;> omega
  · have : ¬ l.val < l'.val := fun h' => hll' (h.mpr h')
    simp only [hll', ↓reduceIte]
    split_ifs <;> omega

theorem cut_nonempty (k : ℕ) (hk : 0 < k) (hkl : k < B.length) :
    (cutSet B k).Nonempty ∧ (cutSet B k)ᶜ.Nonempty := by
  let i : Fin B.length := ⟨0, by omega⟩
  let j : Fin B.length := ⟨k, hkl⟩
  refine ⟨⟨B.indexEquiv ⟨i, ⟨0, B.positive i⟩⟩, ?_⟩, ⟨B.indexEquiv ⟨j, ⟨0, B.positive j⟩⟩, ?_⟩⟩
  · simp [cutSet, i, hk]
  · simp [cutSet, j]

variable {V : Type (max uF uV)} [AddCommGroup V] [Module ℂ V]
  {W : Fin B.length → Type (max uF uV)} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
  {σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F.Carrier) (W i)}
  {ω : Fin B.length → F.Carrierˣ →* ℂˣ}
  {ρ : Representation ℂ (GeneralLinear n F.Carrier) V}

/-- Square summability forces the character on an initial set of blocks to contract. -/
theorem strict_cut (hω : ∀ i, HasScalarCharacter (σ i) GeneralLinear.scalar (ω i))
    (q : (T.normalizedJacquet B ρ).IntertwiningMap (B.blockTensor σ))
    (x : V) (hx : q (B.jacquetMk ρ x) ≠ 0) (k : ℕ) (hk : 0 < k) (hkl : k < B.length) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ [MeasurableSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      [BorelSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      (μ : Measure (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)))
      [μ.IsHaarMeasure], IsSquareIntegrableModCenter ρ μ →
      ‖((∏ i, ω i (cut T B k i) : ℂˣ) : ℂ)‖ < 1 := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro _ _ μ _ hsq
  have hs := hsq.1.1
  obtain ⟨L, hL⟩ := hs x
  obtain ⟨K, hK, hKU, hfac⟩ := exists_compactOpenSubgroup_forall_hasBlockIwahoriFactorization T
    (Filter.inter_mem L.mem_nhds_one (integral T n).mem_nhds_one)
  have hxK : x ∈ fixedVectors ρ K.toSubgroup := fun l => hL ⟨_, (hKU l.property).1⟩
  let v : fixedVectors ρ K.toSubgroup := ⟨x, hxK⟩
  let a := cut T B k
  let g := B.blockScalar F.Carrier a
  let z := ∏ i, ω i (a i)
  let d := T.leviHalfModulus B (B.blockScalarLevi F.Carrier a)
  let lam : ℂ := (d : ℂ) * (z : ℂ)
  let Q := q.toLinearMap ∘ₗ B.jacquetMk ρ
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (⨂[ℂ] i, W i), φ (Q x) ≠ 0 := by
    simpa using mt (Module.forall_dual_apply_eq_zero_iff ℂ (Q x)).mp hx
  let avg := Compact.averageMap ρ hs K hK
  let ℓ : Module.Dual ℂ V := φ ∘ₗ Q ∘ₗ avg
  have hℓinv : ∀ l ∈ K, ∀ y, ℓ (ρ l y) = ℓ y := fun l hl y => by
    change φ (Q (avg (ρ l y))) = φ (Q (avg y))
    rw [Langlands.Jacquet.averageMap_apply_of_mem ρ hs K hK hl]
  have hℓsmooth : ℓ ∈ smoothVectors ρ.dual := by
    refine ⟨K, ?_⟩
    intro l
    change ρ.dual l ℓ = ℓ
    ext y
    rw [Representation.dual_apply, Module.Dual.transpose_apply]
    exact hℓinv _ (K.inv_mem l.property) y
  have hℓx : ℓ x = φ (Q x) := by
    change φ (Q (avg x)) = _
    rw [Compact.averageMap_id ρ hs K hK x hxK]
  have hpow : ∀ m : ℕ, Q (ρ (g ^ m) x) = lam ^ m • Q x := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, pow_succ', ← smul_smul, ← ih]
      exact scalar_on_image T B hω q a _
  have hweak : ∀ m : ℕ, B.IsWeaklyContracting_allFieldBZ T (a ^ m) := by
    intro m
    induction m with
    | zero => simpa only [pow_zero] using B.isWeaklyContracting_one_allFieldBZ T
    | succ m ih =>
      rw [pow_succ]
      exact BlockShape.IsWeaklyContracting_allFieldBZ.mul B T ih (weak_cut T B k)
  obtain ⟨hS, hSc⟩ := cut_nonempty B k hk hkl
  refine strict_of_coefficient T _ hS hSc (cut_diagonal T B k) lam z _ (cut_modulus T B k)
    ((norm_mul _ _).trans (congrArg (· * ‖(z : ℂ)‖) (norm_half T B _))) μ ρ hsq K
    (fun l hl => (hKU hl).2) ⟨ℓ, hℓsmooth⟩ x (hℓx ▸ hφ : ℓ x ≠ 0)
    (fun l hl => hxK ⟨l, hl⟩) hℓinv (fun m => ?_)
  have hm := compressed_mk T B ρ hs K hK (hfac B) (a ^ m) (hweak m) v
  rw [map_pow] at hm
  change B.jacquetMk ρ (avg (ρ (g ^ m) x)) = B.jacquetMk ρ (ρ (g ^ m) x) at hm
  have hQ : Q (avg (ρ (g ^ m) x)) = Q (ρ (g ^ m) x) := congrArg q hm
  change φ (Q (avg (ρ (g ^ m) x))) = lam ^ m * ℓ x
  rw [hQ, hpow, map_smul, smul_eq_mul, hℓx]

/-- The first character has norm below one and the last has norm above one. -/
theorem endpoint_order (ω : Fin B.length → F.Carrierˣ →* ℂˣ)
    (ht : ‖((∏ i, ω i (uniformizerUnit T) : ℂˣ) : ℂ)‖ = 1)
    (hcut : ∀ k : ℕ, 0 < k → k < B.length → ‖((∏ i, ω i (cut T B k i) : ℂˣ) : ℂ)‖ < 1)
    (i j : Fin B.length) (hi : i.val = 0) (hj : j.val + 1 = B.length) (hij : i < j) :
    Real.log ‖(ω i (uniformizerUnit T) : ℂ)‖ / B.size i <
      Real.log ‖(ω j (uniformizerUnit T) : ℂ)‖ / B.size j := by
  have hij' : i.val < j.val := hij
  have h1 := hcut 1 (by omega) (by omega)
  have he : ∏ l, ω l (cut T B 1 l) = ω i (uniformizerUnit T) := by
    rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _)]
    · simp [cut, hi]
    · intro l _ hli
      have hl : ¬ l.val < 1 := fun h => hli (Fin.ext (by omega))
      simp [cut, hl]
  rw [he] at h1
  have h2 := hcut j.val (by omega) j.isLt
  have he' : (∏ l, ω l (uniformizerUnit T)) =
      (∏ l, ω l (cut T B j.val l)) * ω j (uniformizerUnit T) := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
      ← Finset.prod_erase_mul _ (fun l => ω l (cut T B j.val l)) (Finset.mem_univ j)]
    simp only [cut, lt_self_iff_false, ↓reduceIte, map_one, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun l hl => ?_
    have hne := (Finset.mem_erase.mp hl).1
    have hl' : l.val < j.val := by
      have : l.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    rw [ite_eq_left hl']
  rw [he', Units.val_mul, norm_mul] at ht
  have h3 : 1 < ‖(ω j (uniformizerUnit T) : ℂ)‖ := by
    by_contra! h
    exact (ne_of_lt ((mul_le_of_le_one_right (norm_nonneg _) h).trans_lt h2)) ht
  exact lt_trans (div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.mpr (Units.ne_zero _)) h1)
    (by exact_mod_cast B.positive i)) (div_pos (Real.log_pos h3) (by exact_mod_cast B.positive j))

/-- Necessity in unitary normalization. -/
theorem condition_of_square :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ [MeasurableSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      [BorelSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      (μ : Measure (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)))
      [μ.IsHaarMeasure], IsSquareIntegrableModCenter ρ μ → Condition T ρ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro _ _ μ _ hsq D σ ω _ hω hsub
  obtain ⟨hi, j, hj⟩ := hsub
  have : Nontrivial V := nontrivial_of_isIrreducible ρ hi
  have hj0 : j ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact hv (hj (by rw [h]; rfl))
  obtain ⟨q, hq⟩ := CuspidalSupport.exists_ne_zero_normalizedJacquet_hom T D
    (σ := D.blockTensor fun i => (σ i).representation) j hj0
  obtain ⟨x, hx⟩ := exists_nonzero_mk T D q hq
  obtain ⟨c, _⟩ := hsq.2
  exact endpoint_order T D ω (norm_total T D hω q x hx c)
    (fun k hk hkl => strict_cut T D hω q x hx k hk hkl μ hsq)

end Langlands.AllFieldBZ.Endpoint
