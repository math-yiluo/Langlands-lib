import Langlands.AllFieldBZ.Representation.Classification.EndpointCartan
import Langlands.AllFieldBZ.Group.GL.BlockIwahoriBasis
import Langlands.AllFieldBZ.Group.GL.BlockModulus
import Langlands.AllFieldBZ.Representation.Jacquet.BlockPowerKernelProof
import Langlands.Representation.Classification.ProductLeviChamberBoundProof
import Langlands.Representation.CuspidalSupport.LeviGapVanishing

/-! # Simultaneous compression and the fundamental coweights of GL

This adapts `UniformBlockIwahoriBasis` and `ProductLeviChamberBoundProof`
to the general local field package and a single general linear group. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint

open Langlands.GeneralLinear

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

open Filter Topology
open scoped NNReal
open Langlands.GeneralLinear.BlockShape
open Langlands.Jacquet (compressedAction compressedAction_one)
open ProductLeviChamber (twoBlock fund fund_antitone degree_fund blockScalar_val blockLabel
  twoBlock_blockLabel normalized_eq_sum_fund antitone_nsmul degree_add degree_nsmul)
open Langlands.GeneralLinear.CartanQuotient (degree Normalized shift)

private def UniformEntryIdeal {k : Type*} [Field k] {n : ℕ}
    (O : Subring k) (I : Ideal O) (g : GeneralLinear n k) : Prop :=
  ∀ i j, ∃ x : O, x ∈ I ∧ (x : k) = g i j - (1 : Matrix (Fin n) (Fin n) k) i j

private theorem uniformEntryIdeal_upper_conj {k : Type*} [Field k] {n : ℕ}
    (B : GeneralLinear.BlockShape n) (O : Subring k) (I : Ideal O)
    (a : Fin B.length → kˣ)
    (ha : ∀ i j : Fin B.length, i < j → ((a i * (a j)⁻¹ : kˣ) : k) ∈ O)
    {g : GeneralLinear n k} (hg : g ∈ B.unipotentSubgroup k)
    (hentry : UniformEntryIdeal O I g) :
    UniformEntryIdeal O I (B.blockScalar k a * g * (B.blockScalar k a)⁻¹) := by
  intro x y
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective y
  change ∃ v : O, v ∈ I ∧ (v : k) =
    (B.blockScalar k a * g * (B.blockScalar k a)⁻¹) (B.index i r) (B.index j s) -
      (1 : Matrix (Fin n) (Fin n) k) (B.index i r) (B.index j s)
  rw [B.blockScalar_conj_apply k a g i j r s]
  rcases lt_trichotomy i j with hij | hij | hij
  · have hne : B.index i r ≠ B.index j s := by
      intro he
      have := congrArg Sigma.fst (B.indexEquiv.injective he)
      exact hij.ne this
    obtain ⟨v, hv, he⟩ := hentry (B.index i r) (B.index j s)
    refine ⟨⟨((a i * (a j)⁻¹ : kˣ) : k), ha i j hij⟩ * v,
      I.mul_mem_left _ hv, ?_⟩
    change (((a i * (a j)⁻¹ : kˣ) : k) * (v : k)) = _
    simpa only [Matrix.one_apply, ite_eq_right hne, sub_zero] using
      congrArg (fun z : k => (((a i * (a j)⁻¹ : kˣ) : k) * z)) he
  · subst j
    simpa only [mul_inv_cancel, Units.val_one, one_mul] using
      hentry (B.index i r) (B.index i s)
  · have hne : B.index i r ≠ B.index j s := by
      intro he
      have := congrArg Sigma.fst (B.indexEquiv.injective he)
      exact hij.ne this.symm
    have hzero := (B.mem_parabolic_iff k g).mp
      ((B.mem_unipotentSubgroup_iff k g).mp hg).1 i j r s hij
    exact ⟨0, I.zero_mem, by simp [hzero, hne]⟩

private theorem uniformEntryIdeal_lower_inv_conj {k : Type*} [Field k] {n : ℕ}
    (B : GeneralLinear.BlockShape n) (O : Subring k) (I : Ideal O)
    (a : Fin B.length → kˣ)
    (ha : ∀ i j : Fin B.length, i < j → ((a i * (a j)⁻¹ : kˣ) : k) ∈ O)
    {g : GeneralLinear n k} (hg : g ∈ B.oppositeUnipotentSubgroup k)
    (hentry : UniformEntryIdeal O I g) :
    UniformEntryIdeal O I ((B.blockScalar k a)⁻¹ * g * B.blockScalar k a) := by
  intro x y
  obtain ⟨⟨i, r⟩, rfl⟩ := B.indexEquiv.surjective x
  obtain ⟨⟨j, s⟩, rfl⟩ := B.indexEquiv.surjective y
  change ∃ v : O, v ∈ I ∧ (v : k) =
    ((B.blockScalar k a)⁻¹ * g * B.blockScalar k a) (B.index i r) (B.index j s) -
      (1 : Matrix (Fin n) (Fin n) k) (B.index i r) (B.index j s)
  rw [B.blockScalar_inv_conj_apply k a g i j r s]
  rcases lt_trichotomy i j with hij | hij | hij
  · have hne : B.index i r ≠ B.index j s := by
      intro he
      have := congrArg Sigma.fst (B.indexEquiv.injective he)
      exact hij.ne this
    have hzero := (B.mem_oppositeParabolic_iff k g).mp
      ((B.mem_oppositeUnipotentSubgroup_iff k g).mp hg).1 i j r s hij
    exact ⟨0, I.zero_mem, by simp [hzero, hne]⟩
  · subst j
    simpa only [inv_mul_cancel, Units.val_one, one_mul] using
      hentry (B.index i r) (B.index i s)
  · have hne : B.index i r ≠ B.index j s := by
      intro he
      have := congrArg Sigma.fst (B.indexEquiv.injective he)
      exact hij.ne this.symm
    have hratio : (((a i)⁻¹ * a j : kˣ) : k) ∈ O := by
      simpa only [mul_comm] using ha j i hij
    obtain ⟨v, hv, he⟩ := hentry (B.index i r) (B.index j s)
    refine ⟨⟨(((a i)⁻¹ * a j : kˣ) : k), hratio⟩ * v,
      I.mul_mem_left _ hv, ?_⟩
    change ((((a i)⁻¹ * a j : kˣ) : k) * (v : k)) = _
    simpa only [Matrix.one_apply, ite_eq_right hne, sub_zero] using
      congrArg (fun z : k => ((((a i)⁻¹ * a j : kˣ) : k) * z)) he

private theorem uniformPrincipal_upper_conj
    {k : Type uF} [Field k] {n : ℕ} (B : GeneralLinear.BlockShape (n + 1))
    (O : Subring k) (I : Ideal O) (a : Fin B.length → kˣ)
    (ha : ∀ i j : Fin B.length, i < j → ((a i * (a j)⁻¹ : kˣ) : k) ∈ O)
    {g : GeneralLinear (n + 1) k} (hg : g ∈ B.unipotentSubgroup k)
    (hK : g ∈ Conductor.principalCongruenceSubgroup O n I) :
    B.blockScalar k a * g * (B.blockScalar k a)⁻¹ ∈
      Conductor.principalCongruenceSubgroup O n I := by
  obtain ⟨hforward, hinverse⟩ :=
    (Conductor.mem_principalCongruenceSubgroup_iff O n I g).mp hK
  apply (Conductor.mem_principalCongruenceSubgroup_iff O n I _).mpr
  constructor
  · exact uniformEntryIdeal_upper_conj B O I a ha hg hforward
  · simpa only [UniformEntryIdeal, mul_inv_rev, inv_inv, mul_assoc] using
      uniformEntryIdeal_upper_conj B O I a ha
        ((B.unipotentSubgroup k).inv_mem hg) hinverse

private theorem uniformPrincipal_lower_inv_conj
    {k : Type uF} [Field k] {n : ℕ} (B : GeneralLinear.BlockShape (n + 1))
    (O : Subring k) (I : Ideal O) (a : Fin B.length → kˣ)
    (ha : ∀ i j : Fin B.length, i < j → ((a i * (a j)⁻¹ : kˣ) : k) ∈ O)
    {g : GeneralLinear (n + 1) k} (hg : g ∈ B.oppositeUnipotentSubgroup k)
    (hK : g ∈ Conductor.principalCongruenceSubgroup O n I) :
    (B.blockScalar k a)⁻¹ * g * B.blockScalar k a ∈
      Conductor.principalCongruenceSubgroup O n I := by
  obtain ⟨hforward, hinverse⟩ :=
    (Conductor.mem_principalCongruenceSubgroup_iff O n I g).mp hK
  apply (Conductor.mem_principalCongruenceSubgroup_iff O n I _).mpr
  constructor
  · exact uniformEntryIdeal_lower_inv_conj B O I a ha hg hforward
  · simpa only [UniformEntryIdeal, mul_inv_rev, inv_inv, mul_assoc] using
      uniformEntryIdeal_lower_inv_conj B O I a ha
        ((B.oppositeUnipotentSubgroup k).inv_mem hg) hinverse

private theorem uniformWeak_ratio_mem_integers {n : ℕ} (B : GeneralLinear.BlockShape n)
    (T : F.TopologicalData) {a : Fin B.length → F.Carrierˣ}
    (ha : B.IsWeaklyContracting_allFieldBZ T a) (i j : Fin B.length) (hij : i < j) :
    ((a i * (a j)⁻¹ : F.Carrierˣ) : F.Carrier) ∈ T.Integers :=
  (T.normalizedAbs_le_one_iff_mem_integers _).mp (ha i j hij)

/-- Every identity neighbourhood contains one compact open subgroup with the
block Iwahori factorization for every block shape simultaneously. -/
theorem exists_compactOpenSubgroup_forall_hasBlockIwahoriFactorization
    {n : ℕ} (T : F.TopologicalData) :
    letI := T.topology
    ∀ {U : Set (GeneralLinear n F.Carrier)},
      U ∈ 𝓝 (1 : GeneralLinear n F.Carrier) →
      ∃ K : OpenSubgroup (GeneralLinear n F.Carrier),
        IsCompact (K : Set (GeneralLinear n F.Carrier)) ∧
        (K : Set (GeneralLinear n F.Carrier)) ⊆ U ∧
        ∀ B : GeneralLinear.BlockShape n, B.HasBlockIwahoriFactorization_allFieldBZ T K := by
  cases n with
  | zero =>
    let := T.topology
    intro U hU
    let K : OpenSubgroup (GeneralLinear 0 F.Carrier) := ⊤
    have hone (g : GeneralLinear 0 F.Carrier) : g = 1 := by
      apply Units.ext
      ext i
      exact Fin.elim0 i
    refine ⟨K, ?_, ?_, fun B => ?_⟩
    · have he : (K : Set (GeneralLinear 0 F.Carrier)) = {1} := by
        ext g
        simp [hone g, K]
      rw [he]
      exact isCompact_singleton
    · intro g _
      rw [hone g]
      exact mem_of_mem_nhds hU
    · constructor
      · constructor
        · intro x y _
          exact Subsingleton.elim _ _
        · intro g
          refine ⟨(1, 1, 1), ?_⟩
          apply Subtype.ext
          simp [hone g.val]
      · intro a _
        constructor
        · intro g _
          rw [hone g, hone (B.blockScalar F.Carrier a)]
          simp
        · intro g _
          rw [hone g, hone (B.blockScalar F.Carrier a)]
          simp
  | succ n =>
    let := T.topology
    let := T.valuativeRel
    let := T.localField
    intro U hU
    obtain ⟨a, ha, hKU⟩ :=
      Conductor.exists_pos_principalLevelOpenSubgroup_subset F.Carrier n hU
    refine ⟨Conductor.principalLevelOpenSubgroup F.Carrier n a,
      Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n a, hKU, fun B => ?_⟩
    constructor
    · exact principalLevelSubgroup_iwahoriProduct_bijective F.Carrier n B a ha
    · intro s hs
      have hratio := uniformWeak_ratio_mem_integers B T hs
      constructor
      · intro g hg
        constructor
        · exact uniformPrincipal_upper_conj B T.Integers
            (IsLocalRing.maximalIdeal T.Integers ^ a) s hratio hg.2 hg.1
        · exact B.blockScalar_conj_mem_unipotentSubgroup F.Carrier s hg.2
      · intro g hg
        constructor
        · exact uniformPrincipal_lower_inv_conj B T.Integers
            (IsLocalRing.maximalIdeal T.Integers ^ a) s hratio hg.2 hg.1
        · exact B.blockScalar_inv_conj_mem_oppositeUnipotentSubgroup F.Carrier s hg.2

theorem discreteValuation_integer : T.discreteValuation.integer = T.Integers := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  ext x
  rw [Valuation.mem_integer_iff]
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F.Carrier
  change e (ValuativeRel.valuation F.Carrier x) ≤ 1 ↔ ValuativeRel.valuation F.Carrier x ≤ 1
  rw [← map_one e]
  exact e.strictMono.le_iff_le

theorem maximalCompact_eq (N : ℕ) :
    letI := T.valuativeRel
    maximalCompact T N =
      Iwasawa.integralRange (ValuativeRel.valuation F.Carrier) N := by
  let := T.valuativeRel
  unfold maximalCompact Iwasawa.integralRange
  rw [discreteValuation_integer]


def integral (n : ℕ) : letI := T.topology; OpenSubgroup (GeneralLinear n F.Carrier) := by
  letI := T.topology
  letI := T.valuativeRel
  letI := T.localField
  refine ⟨maximalCompact T n, ?_⟩
  rw [maximalCompact_eq]
  exact Langlands.CuspidalSupport.LeviAdmissibility.isOpen_integralRange n

theorem isCompact_integral (n : ℕ) :
    letI := T.topology
    IsCompact (integral T n : Set (GeneralLinear n F.Carrier)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  change IsCompact (maximalCompact T n : Set (GeneralLinear n F.Carrier))
  rw [maximalCompact_eq]
  exact Langlands.CuspidalSupport.LeviAdmissibility.isCompact_integralRange n

theorem delta_fund (N k : ℕ) (hkN : k ≤ N) :
    delta T (fund N k) =
      (T.residueCardinality : ℝ) ^ (-((k * (N - k) : ℕ) : ℤ)) := by
  rw [delta, degree_fund N k hkN]

/-- The uniformizer and one, in the two blocks. -/
def twoScalars {L : ℕ} : Fin L → F.Carrierˣ :=
  fun l => if l.val = 0 then LocalFactor.LocalAbelian.uniformizerUnit T else 1

theorem twoBlock_blockScalar (N k : ℕ) (hk : 0 < k) (hkN : k < N) (B : BlockShape N)
    (hB : B = twoBlock N k hk hkN) :
    B.blockScalar F.Carrier (twoScalars T) = representative T (fund N k) := by
  subst hB
  apply Units.ext
  rw [blockScalar_val, representative, Iwasawa.torus_val]
  congr 1
  funext x
  have hl := twoBlock_blockLabel N k hk hkN x
  unfold blockLabel at hl
  unfold twoScalars fund
  rw [hl]
  split_ifs <;> simp_all

theorem uniformizer_abs :
    T.normalizedAbs ((LocalFactor.LocalAbelian.uniformizerUnit T : F.Carrierˣ) : F.Carrier) =
      (T.residueCardinality : ℝ)⁻¹ := by
  have h := LocalFactor.LocalAbelian.uniformizerUnit_zpow_abs T 1
  rw [zpow_one, zpow_neg_one] at h
  exact h

theorem residueCardinality_gt_one_real : (1 : ℝ) < T.residueCardinality := by
  exact_mod_cast T.residueCardinality_gt_one

theorem twoBlock_isStrictlyContracting (N k : ℕ) (hk : 0 < k) (hkN : k < N) (B : BlockShape N)
    (hB : B = twoBlock N k hk hkN) : B.IsStrictlyContracting_allFieldBZ T (twoScalars T) := by
  subst hB
  intro i j hij
  have hi : i.val < 2 := i.isLt
  have hj : j.val < 2 := j.isLt
  have hij' : i.val < j.val := hij
  have hi0 : i.val = 0 := by omega
  have hj1 : j.val = 1 := by omega
  rw [BlockShape.blockScalarRatio_apply_allFieldBZ, T.normalizedAbsUnits_coe]
  simp only [twoScalars, hi0, hj1, ↓reduceIte, one_ne_zero, inv_one, mul_one]
  rw [uniformizer_abs]
  exact inv_lt_one_of_one_lt₀ (residueCardinality_gt_one_real T)

theorem twoBlock_leviModulus (N k : ℕ) (hk : 0 < k) (hkN : k < N) (B : BlockShape N)
    (hB : B = twoBlock N k hk hkN) :
    ((T.leviModulus B (B.blockScalarLevi F.Carrier (twoScalars T)) : ℝ≥0) : ℝ) =
      (T.residueCardinality : ℝ) ^ (-((k * (N - k) : ℕ) : ℤ)) := by
  subst hB
  rw [T.leviModulus_apply]
  let i0 : Fin (twoBlock N k hk hkN).length := ⟨0, show 0 < 2 by omega⟩
  let i1 : Fin (twoBlock N k hk hkN).length := ⟨1, show 1 < 2 by omega⟩
  have hlen : ∀ i : Fin (twoBlock N k hk hkN).length, i.val < 2 := fun i => i.isLt
  rw [Finset.prod_eq_single i0]
  · rw [Finset.prod_eq_single_of_mem i1]
    · simp only [BlockShape.blockScalarLevi_apply, T.determinantNorm_scalar]
      have hs0 : (twoBlock N k hk hkN).size i0 = k := rfl
      have hs1 : (twoBlock N k hk hkN).size i1 = N - k := rfl
      have hc0 : twoScalars T i0 = LocalFactor.LocalAbelian.uniformizerUnit T := by
        simp [twoScalars, i0]
      have hc1 : twoScalars T i1 = 1 := by
        simp [twoScalars, i1]
      rw [hs0, hs1, hc0, hc1, map_one, one_pow, one_pow, div_one, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, NNReal.coe_pow, NNReal.coe_pow, T.normalizedAbsUnits_coe,
        uniformizer_abs, ← pow_mul, inv_pow, zpow_neg, zpow_natCast]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      show (0 : ℕ) < 1
      omega
    · intro j hj hj1
      have hij : i0 < j := (Finset.mem_filter.mp hj).2
      have hij' : 0 < j.val := hij
      exact absurd (Fin.ext (by have := hlen j; change j.val = 1; omega)) hj1
  · intro i _ hi0
    apply Finset.prod_eq_one
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    have hij' : i.val < j.val := hij
    have hi : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
    have := hlen i
    have := hlen j
    omega
  · intro h
    exact absurd (Finset.mem_univ i0) h

theorem representative_zero (N : ℕ) : representative T (0 : Fin N → ℤ) = 1 := by
  apply Units.ext
  rw [representative, Iwasawa.torus_val]
  simp

theorem delta_zero (N : ℕ) : delta T (0 : Fin N → ℤ) = 1 := by
  simp [delta, degree]

theorem delta_add {N : ℕ} (μ ν : Fin N → ℤ) :
    delta T (μ + ν) = delta T μ * delta T ν := by
  have hq : (T.residueCardinality : ℝ) ≠ 0 := (zero_lt_one.trans (residueCardinality_gt_one_real T)).ne'
  unfold delta
  rw [degree_add, neg_add, zpow_add₀ hq]

theorem delta_nsmul {N : ℕ} (μ : Fin N → ℤ) (m : ℕ) :
    delta T (m • μ) = delta T μ ^ m := by
  unfold delta
  rw [degree_nsmul, ← zpow_natCast, ← zpow_mul]
  congr 1
  ring

theorem delta_sum {N : ℕ} {ι : Type*} (S : Finset ι) (g : ι → Fin N → ℤ) :
    delta T (∑ s ∈ S, g s) = ∏ s ∈ S, delta T (g s) := by
  classical
  induction S using Finset.induction with
  | empty => simpa using delta_zero T N
  | @insert s S hs ih => rw [Finset.sum_insert hs, Finset.prod_insert hs, delta_add, ih]


variable {n : ℕ}

def step (s : Fin (n - 1)) := fund n (s.val + 1)

def weight (s : Fin (n - 1)) := delta T (step (n := n) s)

theorem weight_pos (s : Fin (n - 1)) : 0 < weight T (n := n) s := delta_pos T _

theorem weight_lt_one (s : Fin (n - 1)) : weight T (n := n) s < 1 := by
  unfold weight step
  rw [delta_fund T _ _ (by omega)]
  apply zpow_lt_one_of_neg₀ (residueCardinality_gt_one_real T)
  have : 0 < (s.val + 1) * (n - (s.val + 1)) := Nat.mul_pos (by omega) (by omega)
  omega

def lattice (m : Fin (n - 1) → ℕ) : Fin n → ℤ := ∑ s, m s • step (n := n) s

theorem lattice_surj (lam : Fin n → ℤ) (hlam : Normalized lam) :
    ∃ m, lattice (n := n) m = lam := by
  refine ⟨fun s => (lam ⟨s.val, by omega⟩ - lam ⟨s.val+1, by omega⟩).toNat, ?_⟩
  funext x
  simp only [lattice, Finset.sum_apply, nsmul_eq_mul, step]
  exact (normalized_eq_sum_fund lam hlam x).symm

theorem antitone_sum_step (m : Fin (n - 1) → ℕ) (S : Finset (Fin (n - 1))) :
    Antitone (∑ s ∈ S, m s • step (n := n) s) := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact antitone_const
  | @insert s S hs ih =>
    rw [Finset.sum_insert hs]
    exact (antitone_nsmul (fund_antitone _ _) (m s)).add ih

theorem delta_lattice (m : Fin (n - 1) → ℕ) :
    delta T (lattice (n := n) m) = ∏ s, weight T (n := n) s ^ m s := by
  simp only [lattice, delta_sum, delta_nsmul, weight]

/-- Uniformizer powers as singleton-block scalars. -/
def borelScalars (lam : Fin n → ℤ) :
    Fin (BlockShape.singletons n).length → F.Carrierˣ :=
  fun i => LocalFactor.LocalAbelian.uniformizerUnit T ^ lam i

theorem borelScalars_blockScalar (lam : Fin n → ℤ) :
    (BlockShape.singletons n).blockScalar F.Carrier (borelScalars T lam) = representative T lam := by
  apply Units.ext
  rw [blockScalar_val, representative, Iwasawa.torus_val]
  congr 1
  funext x
  have hx : (BlockShape.singletons n).indexEquiv.symm x = ⟨x, 0⟩ :=
    (Equiv.symm_apply_eq _).mpr (BlockShape.singletons_indexEquiv_apply x 0).symm
  change ((LocalFactor.LocalAbelian.uniformizerUnit T ^
      lam ((BlockShape.singletons n).indexEquiv.symm x).1 : F.Carrierˣ) : F.Carrier) = _
  rw [hx]

theorem borelScalars_isWeaklyContracting (lam : Fin n → ℤ)
    (hlam : Antitone lam) :
    (BlockShape.singletons n).IsWeaklyContracting_allFieldBZ T (borelScalars T lam) := by
  intro i i' hii'
  rw [BlockShape.blockScalarRatio_apply_allFieldBZ, T.normalizedAbsUnits_coe]
  simp only [borelScalars]
  rw [← zpow_neg, ← zpow_add, LocalFactor.LocalAbelian.uniformizerUnit_zpow_abs]
  have h := hlam hii'.le
  apply zpow_le_one_of_nonpos₀ (residueCardinality_gt_one_real T).le
  change lam i' ≤ lam i at h
  omega

theorem borelScalars_add (lam lam' : Fin n → ℤ) :
    borelScalars T (lam + lam') = borelScalars T lam * borelScalars T lam' := by
  funext i
  change LocalFactor.LocalAbelian.uniformizerUnit T ^ (lam i + lam' i) =
    LocalFactor.LocalAbelian.uniformizerUnit T ^ lam i *
      LocalFactor.LocalAbelian.uniformizerUnit T ^ lam' i
  rw [zpow_add]


variable {V : Type uV} [AddCommGroup V] [Module ℂ V]

section Actions


/-- Compression is multiplicative along antitone exponent tuples. -/
theorem compressedAction_rep_add :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (hρ : IsSmooth ρ)
      (K : OpenSubgroup (GeneralLinear n F.Carrier))
      (hK : IsCompact (K : Set (GeneralLinear n F.Carrier))),
      (∀ B : BlockShape n, B.HasBlockIwahoriFactorization_allFieldBZ T K) →
      ∀ lam lam' : Fin n → ℤ, (Antitone lam) → (Antitone lam') →
        compressedAction ρ hρ K
            hK (representative T (lam + lam')) =
          compressedAction ρ hρ K
              hK (representative T lam) *
            compressedAction ρ hρ K
              hK (representative T lam') := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hρ K hK hfac lam lam' hlam hlam'
  have h := (Jacquet.blockCompression F T n (BlockShape.singletons n) V ρ hρ K hK (hfac _)).1 (borelScalars T lam) (borelScalars T lam')
    (borelScalars_isWeaklyContracting T lam hlam)
    (borelScalars_isWeaklyContracting T lam' hlam')
  rw [← borelScalars_add, borelScalars_blockScalar, borelScalars_blockScalar,
    borelScalars_blockScalar] at h
  exact h

/-- Compression by a multiple of an antitone tuple is the power of its compression. -/
theorem compressedAction_rep_nsmul :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (ρ : Representation ℂ (GeneralLinear n F.Carrier) V) (hρ : IsSmooth ρ)
      (K : OpenSubgroup (GeneralLinear n F.Carrier))
      (hK : IsCompact (K : Set (GeneralLinear n F.Carrier))),
      (∀ B : BlockShape n, B.HasBlockIwahoriFactorization_allFieldBZ T K) →
      ∀ f : Fin n → ℤ, (Antitone f) → ∀ m : ℕ,
        compressedAction ρ hρ K
            hK (representative T (m • f)) =
          compressedAction ρ hρ K
              hK (representative T f) ^ m := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro ρ hρ K hK hfac f hf m
  induction m with
  | zero =>
    rw [zero_nsmul, representative_zero, compressedAction_one, pow_zero]
    rfl
  | succ m ih =>
    rw [succ_nsmul, compressedAction_rep_add T ρ hρ K hK hfac (m • f) f
      (antitone_nsmul hf m) hf, ih, pow_succ]

end Actions

end Langlands.AllFieldBZ.Endpoint
