import Langlands.AllFieldBZ.Representation.Classification.WeakBlockSpectrum
import Langlands.AllFieldBZ.Group.GL.UnramifiedCharacter
import Langlands.Group.GL.PrincipalLevelDominance
import Langlands.Representation.Exponents.CompressedLatticeCoefficientBoundProof

/-! # The dominant lattice modulo the center -/
noncomputable section
namespace Langlands.AllFieldBZ.WeakBlock
open Langlands.GeneralLinear Langlands.ProductLeviChamber Langlands.StrictCartanBound
open MeasureTheory Topology Langlands.Jacquet
open scoped NNReal ENNReal
variable {F : LocalFieldPackage.{0}} (T : F.TopologicalData) {n : ℕ}

def integral (n : ℕ) : Subgroup (GeneralLinear (n+1) F.Carrier) :=
  letI := T.valuativeRel
  Iwasawa.integralRange (ValuativeRel.valuation F.Carrier) (n+1)

theorem basis :
    letI := T.topology
    ∀ U ∈ 𝓝 (1 : GeneralLinear (n+1) F.Carrier),
      ∃ K : OpenSubgroup (GeneralLinear (n+1) F.Carrier),
        IsCompact (K : Set (GeneralLinear (n+1) F.Carrier)) ∧
        (K : Set (GeneralLinear (n+1) F.Carrier)) ⊆ U ∧
        (∀ γ ∈ integral T n, ∀ k ∈ K, γ * k * γ⁻¹ ∈ K) ∧
        ∀ B : BlockShape (n+1), B.HasBlockIwahoriFactorization_allFieldBZ T K := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro U hU
  obtain ⟨a, ha, hKU⟩ :=
    Conductor.exists_pos_principalLevelOpenSubgroup_subset F.Carrier n hU
  refine ⟨Conductor.principalLevelOpenSubgroup F.Carrier n a,
    Conductor.isCompact_principalLevelOpenSubgroup F.Carrier n a, hKU, ?_, ?_⟩
  · intro γ hγ k hk
    exact conj_mem_rankPrincipalLevel (a := a) hγ hk
  intro B
  constructor
  · exact BlockShape.principalLevelSubgroup_iwahoriProduct_bijective F.Carrier n B a ha
  · intro s hs
    have hratio (i j : Fin B.length) (hij : i < j) :
        ((s i * (s j)⁻¹ : F.Carrierˣ) : F.Carrier) ∈ T.Integers :=
      (T.normalizedAbs_le_one_iff_mem_integers _).mp (hs i j hij)
    constructor
    · intro g hg
      constructor
      · exact principal_upper_conj B T.Integers
          (IsLocalRing.maximalIdeal T.Integers ^ a) s hratio hg.2 hg.1
      · exact B.blockScalar_conj_mem_unipotentSubgroup F.Carrier s hg.2
    · intro g hg
      constructor
      · exact principal_lower_inv_conj B T.Integers
          (IsLocalRing.maximalIdeal T.Integers ^ a) s hratio hg.2 hg.1
      · exact B.blockScalar_inv_conj_mem_oppositeUnipotentSubgroup F.Carrier s hg.2

def pair {L : ℕ} : Fin L → F.Carrierˣ :=
  fun l => if l.val = 0 then T.uniformizerUnit else 1

theorem abs_pi : T.normalizedAbs (T.uniformizerUnit : F.Carrier) =
    (T.residueCardinality : ℝ)⁻¹ := by
  rw [T.uniformizerUnit_val, T.normalizedAbs_uniformizer, zpow_neg_one]


theorem pair_blockScalar (N k : ℕ) (hk : 0 < k) (hkN : k < N) (B : BlockShape N)
    (hB : B = twoBlock N k hk hkN) :
    B.blockScalar F.Carrier (pair T) = Iwasawa.torus T.uniformizerUnit (fund N k) := by
  subst hB
  apply Units.ext
  rw [blockScalar_val, Iwasawa.torus_val]
  congr 1
  funext x
  have hl := twoBlock_blockLabel N k hk hkN x
  unfold blockLabel at hl
  unfold pair fund
  rw [hl]
  split_ifs <;> simp_all

theorem pair_isStrictlyContracting (N k : ℕ) (hk : 0 < k) (hkN : k < N) (B : BlockShape N)
    (hB : B = twoBlock N k hk hkN) : B.IsStrictlyContracting_allFieldBZ T (pair T) := by
  subst hB
  intro i j hij
  have hi : i.val < 2 := i.isLt
  have hj : j.val < 2 := j.isLt
  have hij' : i.val < j.val := hij
  have hi0 : i.val = 0 := by omega
  have hj1 : j.val = 1 := by omega
  rw [BlockShape.blockScalarRatio_apply_allFieldBZ, T.normalizedAbsUnits_coe]
  simp only [pair, hi0, hj1, ↓reduceIte, one_ne_zero, inv_one, mul_one]
  rw [abs_pi]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast T.residueCardinality_gt_one)

theorem pair_leviModulus (N k : ℕ) (hk : 0 < k) (hkN : k < N) (B : BlockShape N)
    (hB : B = twoBlock N k hk hkN) :
    ((T.leviModulus B (B.blockScalarLevi F.Carrier (pair T)) : ℝ≥0) : ℝ) =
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
      have hc0 : pair T i0 = T.uniformizerUnit := by
        simp [pair, i0]
      have hc1 : pair T i1 = 1 := by
        simp [pair, i1]
      rw [hs0, hs1, hc0, hc1, map_one, one_pow, one_pow, div_one, Units.val_pow_eq_pow_val,
        Units.val_pow_eq_pow_val, NNReal.coe_pow, NNReal.coe_pow, T.normalizedAbsUnits_coe,
        abs_pi, ← pow_mul, inv_pow, zpow_neg, zpow_natCast]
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

def exponent (m : Fin n → ℕ) : Fin (n+1) → ℤ :=
  ∑ t : Fin n, m t • fund (n+1) (t.val+1)

def coords (n : ℕ) : Multiplicative (Fin n → ℕ) →* (Fin (n+1) → F.Carrierˣ) where
  toFun m i := T.uniformizerUnit ^ exponent m.toAdd i
  map_one' := by ext i; simp [exponent]
  map_mul' x y := by
    funext i
    simp only [show (x * y).toAdd = x.toAdd + y.toAdd from rfl, exponent, Pi.add_apply, add_smul, Finset.sum_add_distrib,
      zpow_add, Pi.mul_apply]

abbrev chamber (n : ℕ) := BlockShape.singletons (n+1)

def radial (n : ℕ) : Multiplicative (Fin n → ℕ) →* GeneralLinear (n+1) F.Carrier :=
  ((chamber n).blockScalar F.Carrier).comp (coords T n)

theorem radial_eq (m : Fin n → ℕ) : radial T n (.ofAdd m) =
    Iwasawa.torus T.uniformizerUnit (exponent m) := (torus_eq_blockScalar _ _).symm

theorem coords_weak (m : Fin n → ℕ) : (chamber n).IsWeaklyContracting_allFieldBZ T
    (coords T n (.ofAdd m)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have h : T.uniformizerUnit.val ∈ T.Integers := by
    rw [← T.normalizedAbs_le_one_iff_mem_integers, abs_pi]
    exact (inv_lt_one_of_one_lt₀ (by exact_mod_cast T.residueCardinality_gt_one)).le
  intro i j hij
  rw [BlockShape.blockScalarRatio_apply_allFieldBZ, T.normalizedAbsUnits_coe]
  apply (T.normalizedAbs_le_one_iff_mem_integers _).mpr
  exact ratio_mem_integer (ϖ := T.uniformizerUnit) h (antitone_sum_fund (n := n+1) m Finset.univ) i j hij

theorem radial_single (i : Fin n) : radial T n (.ofAdd (Pi.single i 1)) =
    (twoBlock (n+1) (i.val+1) (by omega) (by omega)).blockScalar F.Carrier (pair T) := by
  rw [radial_eq, pair_blockScalar _ _ _ _ _ _ rfl]
  have he : exponent (Pi.single i 1) = fund (n+1) (i.val+1) := by
    unfold exponent
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  rw [he]

def delta (n : ℕ) : Multiplicative (Fin n → ℕ) →* ℝ≥0ˣ :=
  (T.leviModulus (chamber n)).comp (((chamber n).blockScalarLevi F.Carrier).comp (coords T n))

def weight (i : Fin n) : ℝ := ((delta T n (.ofAdd (Pi.single i 1)) : ℝ≥0) : ℝ)

theorem weight_pos (i : Fin n) : 0 < weight T i :=
  NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))

theorem delta_prod (m : Fin n → ℕ) : ((delta T n (.ofAdd m) : ℝ≥0) : ℝ) =
    ∏ i, weight T i ^ m i := by
  have hm : m = ∑ i, m i • (Pi.single i 1 : Fin n → ℕ) := by
    conv => lhs; rw [← Finset.univ_sum_single m]
    refine Finset.sum_congr rfl fun i _ => ?_
    ext j
    by_cases h : j = i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]
  conv => lhs; rw [hm, ofAdd_sum, map_prod]
  simp only [ofAdd_nsmul, map_pow, Units.coe_prod, NNReal.coe_prod, Units.val_pow_eq_pow_val,
    NNReal.coe_pow, weight]

theorem radial_volume (m : Fin n → ℕ) :
    letI := T.topology
    let G := GeneralLinear (n+1) F.Carrier
    ∀ {K : OpenSubgroup G}, IsCompact (K : Set G) →
      (∀ B : BlockShape (n+1), B.HasBlockIwahoriFactorization_allFieldBZ T K) →
      ∀ [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
      (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
      μ (centralCell K (radial T n (.ofAdd m))) =
        ENNReal.ofReal ((∏ i, weight T i ^ m i)⁻¹) * μ (QuotientGroup.mk '' (K : Set G)) := by
  let := T.topology
  intro G K hK hf _ _ μ _
  rw [← delta_prod]
  exact volume T _ _ (coords_weak T m) hK (hf _) μ

abbrev cut (i : Fin n) := twoBlock (n+1) (i.val+1) (by omega) (by omega)

theorem weight_eq (i : Fin n) : weight T i =
    ((T.leviModulus (cut i) ((cut i).blockScalarLevi F.Carrier (pair T)) : ℝ≥0) : ℝ) := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (n+1)
  let G := GeneralLinear (n+1) F.Carrier
  let : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
  let : BorelSpace (G ⧸ Subgroup.center G) := ⟨rfl⟩
  obtain ⟨μ,hμ⟩ := (glBlockCentralQuotientTopology F T (n+1)).1.2.2.2.2.1
  obtain ⟨K,hK,_,_,hf⟩ := basis T (n := n) Set.univ Filter.univ_mem
  have h₁ := volume T _ _ (coords_weak T (Pi.single i 1)) hK (hf _) μ
  change μ (centralCell K (radial T n (.ofAdd (Pi.single i 1)))) =
    ENNReal.ofReal ((weight T i)⁻¹) * μ (QuotientGroup.mk '' (K : Set G)) at h₁
  have hc := pair_isStrictlyContracting T _ _ _ _ (cut i) rfl
  rw [radial_single, volume T _ _ hc.weak hK (hf _) μ] at h₁
  let s := μ (QuotientGroup.mk '' (K : Set G))
  have hs0 : 0 < s := (QuotientGroup.isOpenMap_coe _ K.isOpen).measure_pos μ
    ⟨_, Set.mem_image_of_mem _ K.one_mem⟩
  have hs : s < ⊤ := (hK.image QuotientGroup.continuous_mk).measure_lt_top
  have hd : 0 < ((T.leviModulus (cut i) ((cut i).blockScalarLevi F.Carrier (pair T)) : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
  have h := congrArg ENNReal.toReal h₁
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hd.le),
    ENNReal.toReal_ofReal (inv_nonneg.mpr (weight_pos T i).le)] at h
  exact inv_injective (mul_right_cancel₀ (ENNReal.toReal_pos hs0.ne' hs.ne).ne' h.symm)

theorem weight_lt_one (i : Fin n) : weight T i < 1 := by
  rw [weight_eq, pair_leviModulus _ _ _ _ _ _ rfl, zpow_neg, zpow_natCast]
  exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast T.residueCardinality_gt_one)
    (by have := i.isLt; exact mul_ne_zero (by omega) (by omega)))


theorem bound {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear (n+1) F.Carrier) V) :
    letI := T.topology
    IsAdmissible ρ → Classification.WeakJacquetBounds T ρ →
    ∀ {K : OpenSubgroup (GeneralLinear (n+1) F.Carrier)},
      IsCompact (K : Set (GeneralLinear (n+1) F.Carrier)) →
      (∀ B : BlockShape (n+1), B.HasBlockIwahoriFactorization_allFieldBZ T K) →
    ∀ s : Fin n → ℝ, (∀ i, Real.sqrt (weight T i) < s i) →
    ∀ (v : fixedVectors ρ K.toSubgroup) (φ : Module.Dual ℂ V),
      φ ∈ fixedVectors ρ.dual K.toSubgroup →
      ∃ C : ℝ, 0 < C ∧ ∀ m : Fin n → ℕ,
        ‖φ (ρ (radial T n (.ofAdd m)) (v : V))‖ ≤ C * ∏ i, s i ^ m i := by
  let := T.topology
  let := T.generalLinearTopologicalGroup (n+1)
  intro hadm hexp K hK hf s hs v φ hφ
  have hw (m : Fin n → ℕ) := weak T _ _ (coords_weak T m) (hf _)
  have he (i : Fin n) (μ : ℂ) (x : fixedVectors ρ K.toSubgroup) (hx : x ≠ 0)
      (hμ : compressedAction ρ hadm.1 K hK (radial T n (.ofAdd (Pi.single i 1))) x = μ • x) :
      ‖μ‖ < s i := by
    apply lt_of_le_of_lt _ (hs i)
    rw [weight_eq]
    rw [radial_single] at hμ
    exact norm_eigenvalue_le_sqrt_leviModulus T ρ hadm hexp K hK (cut i) (hf _) _
      (pair_isStrictlyContracting T _ _ _ _ _ rfl) μ x hx hμ
  obtain ⟨a,ha,C,hC,hb⟩ := compressedLatticeCoefficientBound _ V (Fin n) ρ hadm K hK _ _ _
    (factor T (chamber n) (hf _)) (radial T n) (fun m u hu => ((hw m).upper u hu).1)
    (fun m l hl => ((hw m).lower l hl).1) (fun m l hl => ((hw m).levi l hl).1)
    s (fun i => (Real.sqrt_nonneg _).trans_lt (hs i)) he v φ hφ
  refine ⟨C,hC,fun m => (hb m).trans (mul_le_mul_of_nonneg_left ?_ hC.le)⟩
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (ha i).1.le _)
    (fun i _ => pow_le_pow_left₀ (ha i).1.le (ha i).2.le _)

end Langlands.AllFieldBZ.WeakBlock
