import Langlands.Group.GL.PrincipalLevelDominance
import Langlands.Representation.Conductor.JacquetScaledLevel
import Langlands.Representation.CuspidalSupport.LeviSplitContraction

/-! # Strict contraction of principal congruence subgroups by block scalars -/

noncomputable section

open Filter Topology

namespace Langlands.GeneralLinear

universe u

section Entries

variable {k : Type u} [Field k] {m : ℕ} (O : Subring k)

/-- All entries of `g - 1` lie in the ideal `I` of the subring `O`. -/
def EntriesIn (I : Ideal O) (g : GeneralLinear m k) : Prop :=
  ∀ i j, ∃ x : O, x ∈ I ∧ (x : k) = g i j - (1 : Matrix (Fin m) (Fin m) k) i j

variable (B : GeneralLinear.BlockShape m)

private theorem entriesIn_diagonal_block {g : GeneralLinear m k} (I : Ideal O)
    (hd : ∀ (i : Fin B.length) (r s : Fin (B.size i)),
      g (B.index i r) (B.index i s) = if r = s then 1 else 0)
    (i : Fin B.length) (r s : Fin (B.size i)) :
    ∃ x : O, x ∈ I ∧ (x : k) = g (B.index i r) (B.index i s) -
      (1 : Matrix (Fin m) (Fin m) k) (B.index i r) (B.index i s) := by
  refine ⟨0, I.zero_mem, ?_⟩
  rw [hd]
  by_cases hrs : r = s
  · subst hrs
    simp
  · have hne : B.index i r ≠ B.index i s := fun he => hrs ((B.index i).injective he)
    simp [hrs, Matrix.one_apply_ne hne]

/-- Conjugation by block scalars whose forward ratios lie in `J` multiplies the entry ideal of an
element of the standard radical by `J`. -/
theorem BlockShape.entriesIn_upper_conj (I J : Ideal O) (a : Fin B.length → kˣ)
    (ha : ∀ i j : Fin B.length, i < j →
      ∃ c : O, c ∈ J ∧ (c : k) = ((a i * (a j)⁻¹ : kˣ) : k))
    {g : GeneralLinear m k} (hg : g ∈ B.unipotentSubgroup k) (hentry : EntriesIn O I g) :
    EntriesIn O (J * I) (B.blockScalar k a * g * (B.blockScalar k a)⁻¹) := by
  intro x y
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective y
  change ∃ v : O, v ∈ J * I ∧ (v : k) =
    (B.blockScalar k a * g * (B.blockScalar k a)⁻¹) (B.index i r) (B.index j s) -
      (1 : Matrix (Fin m) (Fin m) k) (B.index i r) (B.index j s)
  rw [B.blockScalar_conj_apply k a g i j r s]
  rcases lt_trichotomy i j with hij | hij | hij
  · have hne : B.index i r ≠ B.index j s := by
      intro he
      have := congrArg Sigma.fst (B.indexEquiv.injective he)
      exact hij.ne this
    obtain ⟨c, hc, hce⟩ := ha i j hij
    obtain ⟨v, hv, he⟩ := hentry (B.index i r) (B.index j s)
    refine ⟨c * v, Ideal.mul_mem_mul hc hv, ?_⟩
    change (c : k) * (v : k) = _
    rw [hce, he, Matrix.one_apply_ne hne]
    simp
  · subst j
    simpa only [mul_inv_cancel, Units.val_one, one_mul] using
      entriesIn_diagonal_block O B (J * I) ((B.mem_unipotentSubgroup_iff k g).mp hg).2 i r s
  · have hne : B.index i r ≠ B.index j s := by
      intro he
      have := congrArg Sigma.fst (B.indexEquiv.injective he)
      exact hij.ne this.symm
    have hzero := (B.mem_parabolic_iff k g).mp
      ((B.mem_unipotentSubgroup_iff k g).mp hg).1 i j r s hij
    exact ⟨0, (J * I).zero_mem, by simp [hzero, hne]⟩

/-- Inverse conjugation by block scalars whose forward ratios lie in `J` multiplies the entry
ideal of an element of the opposite radical by `J`. -/
theorem BlockShape.entriesIn_lower_inv_conj (I J : Ideal O) (a : Fin B.length → kˣ)
    (ha : ∀ i j : Fin B.length, i < j →
      ∃ c : O, c ∈ J ∧ (c : k) = ((a i * (a j)⁻¹ : kˣ) : k))
    {g : GeneralLinear m k} (hg : g ∈ B.oppositeUnipotentSubgroup k)
    (hentry : EntriesIn O I g) :
    EntriesIn O (J * I) ((B.blockScalar k a)⁻¹ * g * B.blockScalar k a) := by
  intro x y
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective y
  change ∃ v : O, v ∈ J * I ∧ (v : k) =
    ((B.blockScalar k a)⁻¹ * g * B.blockScalar k a) (B.index i r) (B.index j s) -
      (1 : Matrix (Fin m) (Fin m) k) (B.index i r) (B.index j s)
  rw [B.blockScalar_inv_conj_apply k a g i j r s]
  rcases lt_trichotomy i j with hij | hij | hij
  · have hne : B.index i r ≠ B.index j s := by
      intro he
      have := congrArg Sigma.fst (B.indexEquiv.injective he)
      exact hij.ne this
    have hzero := (B.mem_oppositeParabolic_iff k g).mp
      ((B.mem_oppositeUnipotentSubgroup_iff k g).mp hg).1 i j r s hij
    exact ⟨0, (J * I).zero_mem, by simp [hzero, hne]⟩
  · subst j
    simpa only [inv_mul_cancel, Units.val_one, one_mul] using
      entriesIn_diagonal_block O B (J * I)
        ((B.mem_oppositeUnipotentSubgroup_iff k g).mp hg).2 i r s
  · have hne : B.index i r ≠ B.index j s := by
      intro he
      have := congrArg Sigma.fst (B.indexEquiv.injective he)
      exact hij.ne this.symm
    obtain ⟨c, hc, hce⟩ := ha j i hij
    obtain ⟨v, hv, he⟩ := hentry (B.index i r) (B.index j s)
    refine ⟨c * v, Ideal.mul_mem_mul hc hv, ?_⟩
    change (c : k) * (v : k) = _
    rw [hce, he, Matrix.one_apply_ne hne]
    simp [mul_comm]

end Entries

section Principal

variable {F : Type u} [Field F] [ValuativeRel F] {s : ℕ} (B : GeneralLinear.BlockShape (s + 1))

/-- Conjugation by block scalars whose forward ratios lie in the `e`-th power of the maximal ideal
moves an element of the standard radical from principal level `b` to principal level `e + b`. -/
theorem BlockShape.blockScalar_conj_mem_principalLevel (a : Fin B.length → Fˣ) (e b : ℕ)
    (ha : ∀ i j : Fin B.length, i < j → ∃ c : (ValuativeRel.valuation F).integer,
      c ∈ IsLocalRing.maximalIdeal (ValuativeRel.valuation F).integer ^ e ∧
        (c : F) = ((a i * (a j)⁻¹ : Fˣ) : F))
    {g : GeneralLinear (s + 1) F} (hg : g ∈ B.unipotentSubgroup F)
    (hb : g ∈ Conductor.principalLevelSubgroup F s b) :
    B.blockScalar F a * g * (B.blockScalar F a)⁻¹ ∈
      Conductor.principalLevelSubgroup F s (e + b) := by
  obtain ⟨h1, h2⟩ :=
    (Conductor.mem_principalCongruenceSubgroup_iff (ValuativeRel.valuation F).integer s
      (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).integer ^ b) g).mp hb
  apply (Conductor.mem_principalCongruenceSubgroup_iff (ValuativeRel.valuation F).integer s
    (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).integer ^ (e + b)) _).mpr
  rw [pow_add]
  constructor
  · exact B.entriesIn_upper_conj (ValuativeRel.valuation F).integer _ _ a ha hg h1
  · have h := B.entriesIn_upper_conj (ValuativeRel.valuation F).integer _ _ a ha
      ((B.unipotentSubgroup F).inv_mem hg) h2
    simpa only [EntriesIn, _root_.mul_inv_rev, inv_inv, mul_assoc] using h

/-- Inverse conjugation by block scalars whose forward ratios lie in the `e`-th power of the
maximal ideal moves an element of the opposite radical from principal level `b` to principal
level `e + b`. -/
theorem BlockShape.blockScalar_inv_conj_mem_principalLevel (a : Fin B.length → Fˣ) (e b : ℕ)
    (ha : ∀ i j : Fin B.length, i < j → ∃ c : (ValuativeRel.valuation F).integer,
      c ∈ IsLocalRing.maximalIdeal (ValuativeRel.valuation F).integer ^ e ∧
        (c : F) = ((a i * (a j)⁻¹ : Fˣ) : F))
    {g : GeneralLinear (s + 1) F} (hg : g ∈ B.oppositeUnipotentSubgroup F)
    (hb : g ∈ Conductor.principalLevelSubgroup F s b) :
    (B.blockScalar F a)⁻¹ * g * B.blockScalar F a ∈
      Conductor.principalLevelSubgroup F s (e + b) := by
  obtain ⟨h1, h2⟩ :=
    (Conductor.mem_principalCongruenceSubgroup_iff (ValuativeRel.valuation F).integer s
      (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).integer ^ b) g).mp hb
  apply (Conductor.mem_principalCongruenceSubgroup_iff (ValuativeRel.valuation F).integer s
    (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).integer ^ (e + b)) _).mpr
  rw [pow_add]
  constructor
  · exact B.entriesIn_lower_inv_conj (ValuativeRel.valuation F).integer _ _ a ha hg h1
  · have h := B.entriesIn_lower_inv_conj (ValuativeRel.valuation F).integer _ _ a ha
      ((B.oppositeUnipotentSubgroup F).inv_mem hg) h2
    simpa only [EntriesIn, _root_.mul_inv_rev, inv_inv, mul_assoc] using h

/-- Natural powers of a uniformizing element lie in the corresponding powers of the maximal
ideal. -/
theorem exists_uniformizer_pow_mem_maximalIdeal_pow {ϖ : Fˣ}
    (hϖ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ) (e : ℕ) :
    ∃ c : (ValuativeRel.valuation F).integer,
      c ∈ IsLocalRing.maximalIdeal (ValuativeRel.valuation F).integer ^ e ∧
        (c : F) = ((ϖ ^ e : Fˣ) : F) := by
  refine ⟨Conductor.jacquetUniformizerInteger _ ϖ hϖ ^ e, Ideal.pow_mem_pow ?_ e, ?_⟩
  · rw [Conductor.maximalIdeal_eq_span_jacquetUniformizer _ ϖ hϖ]
    exact Ideal.mem_span_singleton_self _
  · simp [Conductor.jacquetUniformizerInteger]

end Principal

section Convergence

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsValuativeTopology F]
  {m : ℕ} (B : GeneralLinear.BlockShape m)

/-- Powers of a block scalar with uniformizer exponents that strictly decrease along the blocks
contract every element of the standard radical to the identity. -/
theorem BlockShape.tendsto_blockScalar_pow_conj {ϖ : Fˣ}
    (hϖ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (k : Fin B.length → ℤ) (hk : ∀ i j : Fin B.length, i < j → k j < k i)
    {g : GeneralLinear m F} (hg : g ∈ B.unipotentSubgroup F) :
    Tendsto (fun t : ℕ => (B.blockScalar F (fun i => ϖ ^ k i)) ^ t * g *
      ((B.blockScalar F (fun i => ϖ ^ k i)) ^ t)⁻¹) atTop (𝓝 1) := by
  have hentries (h : GeneralLinear m F) (hh : h ∈ B.unipotentSubgroup F) :
      Tendsto (fun t : ℕ => (((B.blockScalar F (fun i => ϖ ^ k i)) ^ t * h *
        ((B.blockScalar F (fun i => ϖ ^ k i)) ^ t)⁻¹ : GeneralLinear m F) :
          Matrix (Fin m) (Fin m) F)) atTop (𝓝 1) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
    obtain ⟨⟨j, q⟩, rfl⟩ := B.indexEquiv.surjective y
    change Tendsto (fun t : ℕ => (B.blockScalar F (fun i => ϖ ^ k i) ^ t * h *
      (B.blockScalar F (fun i => ϖ ^ k i) ^ t)⁻¹) (B.index i r) (B.index j q)) atTop
        (𝓝 ((1 : Matrix (Fin m) (Fin m) F) (B.index i r) (B.index j q)))
    have hpow (t : ℕ) : B.blockScalar F (fun i => ϖ ^ k i) ^ t =
        B.blockScalar F (fun i => ϖ ^ (k i * t)) := by
      rw [← map_pow]
      congr 1
      funext l
      simp [zpow_mul]
    simp only [hpow, B.blockScalar_conj_apply]
    rcases lt_trichotomy i j with hij | hij | hij
    · have hne : B.index i r ≠ B.index j q := by
        intro he
        have := congrArg Sigma.fst (B.indexEquiv.injective he)
        exact hij.ne this
      rw [Matrix.one_apply_ne hne]
      have hratio (t : ℕ) : ((ϖ ^ (k i * t) * (ϖ ^ (k j * t))⁻¹ : Fˣ) : F) =
          ((ϖ ^ ((k i - k j) * t) : Fˣ) : F) := by
        rw [← zpow_sub, sub_mul]
      simp only [hratio]
      have hlim : Tendsto (fun t : ℕ => (k i - k j) * (t : ℤ)) atTop atTop := by
        apply tendsto_atTop_mono (fun t => ?_) tendsto_natCast_atTop_atTop
        have h1 : 1 ≤ k i - k j := by have := hk i j hij; omega
        nlinarith [Int.natCast_nonneg t]
      simpa using ((CuspidalSupport.LeviAdmissibility.tendsto_zpow_uniformizer hϖ).comp
        hlim).mul_const (h (B.index i r) (B.index j q))
    · subst j
      simp only [mul_inv_cancel, Units.val_one, one_mul]
      rw [((B.mem_unipotentSubgroup_iff F h).mp hh).2 i r q]
      by_cases hrq : r = q
      · subst hrq
        simp
      · have hne : B.index i r ≠ B.index i q := fun he => hrq ((B.index i).injective he)
        simp only [hrq, ite_false, Matrix.one_apply_ne hne]
        exact tendsto_const_nhds
    · have hne : B.index i r ≠ B.index j q := by
        intro he
        have := congrArg Sigma.fst (B.indexEquiv.injective he)
        exact hij.ne this.symm
      have hzero := (B.mem_parabolic_iff F h).mp
        ((B.mem_unipotentSubgroup_iff F h).mp hh).1 i j r q hij
      simp only [hzero, mul_zero, Matrix.one_apply_ne hne]
      exact tendsto_const_nhds
  apply CuspidalSupport.LeviAdmissibility.tendsto_units_one (hentries g hg)
  refine (hentries g⁻¹ ((B.unipotentSubgroup F).inv_mem hg)).congr fun t => ?_
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]

end Convergence

end Langlands.GeneralLinear
