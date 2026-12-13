import Langlands.AllFieldBZ.Group.GL.Padic
import Langlands.AllFieldBZ.Representation.Classification.EndpointCartan
import Langlands.Representation.Classification.ProductLeviSquareIntegrableExponent

/-! # Lower bounds along the powers of a fundamental coweight

The digit argument and the separation of translates in the central quotient
specialize `ProductLeviNecessityCells` and `ProductLeviSquareIntegrableExponent`
to a single general linear group, with no restriction on characteristic. -/

noncomputable section

namespace Langlands.AllFieldBZ.Endpoint

open GeneralLinear

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

open MeasureTheory
open ProductLeviNecessity (Pairs unip offMatrix unip_neg unip_val offMatrix_apply_self
  offMatrix_apply_pairs unip_zero inv_mul_unip_mul unip_inv_mul card_pairs)
open ProductLeviSquareIntegrable (diagonal_unip_diagonal_apply_self
  val_inv_of_val_eq_diagonal sum_mul_le_lintegral)
open scoped BigOperators ENNReal Topology

section Integral

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable {N : ℕ} (S : Finset (Fin N))

/-- A unipotent element in the integral subgroup times the centre has integral
entries. -/
theorem le_one_of_unip_eq {Y : Pairs S → F.Carrier} {k s : GeneralLinear N F.Carrier}
    (hk : k ∈ maximalCompact T N)
    (hs : s ∈ Subgroup.center (GeneralLinear N F.Carrier))
    (h : unip S Y = k * s) (x : Pairs S) : T.discreteValuation (Y x) ≤ 1 := by
  obtain ⟨c, hc⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hs
  have hk' := (CellCount.mem_maximalCompact_iff k).mp hk
  have hkinv : k⁻¹ = s * unip S (-Y) := by
    rw [unip_neg, h, mul_inv_rev, mul_inv_cancel_left]
  have hc1 : T.discreteValuation c ≤ 1 := by
    have h1 := hk'.2 x.1.1 x.1.1
    rwa [hkinv, Units.val_mul, ← hc, unip_val, Matrix.scalar_apply, Matrix.diagonal_mul,
      Matrix.add_apply, Matrix.one_apply_eq, offMatrix_apply_self, add_zero, mul_one] at h1
  have hab : x.1.1 ≠ x.1.2 := fun e => x.2.2 (e ▸ x.2.1)
  have hY : Y x = (k : Matrix (Fin N) (Fin N) F.Carrier) x.1.1 x.1.2 * c := by
    have h2 := congrArg
      (fun g : GeneralLinear N F.Carrier => (g : Matrix (Fin N) (Fin N) F.Carrier) x.1.1 x.1.2) h
    simp only [unip_val, Units.val_mul, ← hc, Matrix.scalar_apply, Matrix.mul_diagonal,
      Matrix.add_apply, Matrix.one_apply_ne hab, zero_add, offMatrix_apply_pairs] at h2
    exact h2
  rw [hY, map_mul]
  exact mul_le_one' (hk'.1 _ _) hc1

end Integral

/-! ### Uniformizer digits -/

section Digits

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

open CellCount

/-- An integral lift of a residue class. -/
def residueLift (r : T.ResidueField) : F.Carrier :=
  ((IsLocalRing.residue_surjective r).choose : F.Carrier)

theorem residueLift_le_one (r : T.ResidueField) :
    T.discreteValuation (residueLift T r) ≤ 1 :=
  (T.mem_integers_iff_discreteValuation_le_one _).mp
    (IsLocalRing.residue_surjective r).choose.2

theorem res_residueLift (r : T.ResidueField) : res T (residueLift T r) = r := by
  rw [residueLift, res_of_mem (IsLocalRing.residue_surjective r).choose.2]
  exact (IsLocalRing.residue_surjective r).choose_spec

/-- The element `∑ s, ϖ ^ s · lift (δ s)` with residue digits `δ`. -/
def digitVal {m : ℕ} (δ : Fin m → T.ResidueField) : F.Carrier :=
  ∑ s : Fin m, T.uniformizer ^ (s : ℕ) * residueLift T (δ s)

theorem uniformizer_pow_le_one (t : ℕ) : T.discreteValuation (T.uniformizer ^ t) ≤ 1 := by
  rw [map_pow, T.discreteValuation_uniformizer]
  exact pow_le_one' (WithZero.exp_le_one_iff.mpr (by norm_num)) _

theorem digitVal_le_one {m : ℕ} (δ : Fin m → T.ResidueField) :
    T.discreteValuation (digitVal T δ) ≤ 1 := by
  refine T.discreteValuation.map_sum_le fun s _ => ?_
  rw [map_mul]
  exact mul_le_one' (uniformizer_pow_le_one T _) (residueLift_le_one T _)

theorem digitVal_succ {m : ℕ} (δ : Fin (m + 1) → T.ResidueField) :
    digitVal T δ = residueLift T (δ 0) + T.uniformizer * digitVal T (fun s => δ s.succ) := by
  rw [digitVal, Fin.sum_univ_succ, digitVal, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
  congr 1
  exact Finset.sum_congr rfl fun s _ => by ring

variable {T}

theorem level_of_uniformizer_pow_mul {e : ℤ} {x : F.Carrier} (t : ℕ)
    (h : Level T e (T.uniformizer ^ t * x)) : Level T (e - t) x := by
  have h' := (level_uniformizer_mul_iff (T := T) e (-(t : ℤ)) x).mp (by simpa using h)
  rwa [← sub_eq_add_neg] at h'

theorem level_one_uniformizer_mul {x : F.Carrier} (hx : T.discreteValuation x ≤ 1) :
    Level T 1 (T.uniformizer * x) := by
  rw [Level, map_mul, T.discreteValuation_uniformizer]
  exact mul_le_of_le_one_right' hx

variable (T)

/-- Digit expansions of length `m` that agree to level `m` are equal. -/
theorem eq_of_level_digitVal_sub : ∀ {m : ℕ} (δ δ' : Fin m → T.ResidueField),
    Level T m (digitVal T δ' - digitVal T δ) → δ = δ'
  | 0, δ, δ', _ => Subsingleton.elim _ _
  | m + 1, δ, δ', h => by
    rw [digitVal_succ, digitVal_succ] at h
    set A := residueLift T (δ' 0) - residueLift T (δ 0)
    set W := digitVal T (fun s => δ' s.succ) - digitVal T (fun s => δ s.succ)
    have hsplit : residueLift T (δ' 0) + T.uniformizer * digitVal T (fun s => δ' s.succ) -
        (residueLift T (δ 0) + T.uniformizer * digitVal T (fun s => δ s.succ)) =
          A + T.uniformizer * W := by
      simp only [A, W]
      ring
    rw [hsplit] at h
    have hW1 : T.discreteValuation W ≤ 1 :=
      (T.discreteValuation.map_sub _ _).trans (max_le (digitVal_le_one T _) (digitVal_le_one T _))
    have hA : Level T 1 A := by
      have h1 : Level T 1 (A + T.uniformizer * W) := h.mono (by push_cast; omega)
      simpa using h1.sub (level_one_uniformizer_mul hW1)
    have h0 : δ 0 = δ' 0 := by
      rw [← res_residueLift T (δ 0), ← res_residueLift T (δ' 0)]
      have hA1 : T.discreteValuation A ≤ 1 := hA.le_one zero_le_one
      have hres := (res_eq_zero_iff hA1).mpr hA
      have hsum : res T (residueLift T (δ' 0)) = res T A + res T (residueLift T (δ 0)) := by
        rw [← res_add hA1 (residueLift_le_one T _)]
        simp only [A, sub_add_cancel]
      rw [hsum, hres, zero_add]
    have hA0 : A = 0 := by simp only [A, h0, sub_self]
    rw [hA0, zero_add] at h
    have hW : Level T m W := by
      have h1 := level_of_uniformizer_pow_mul 1 (by simpa using h)
      rwa [Nat.cast_one, add_sub_cancel_right] at h1
    have htail := eq_of_level_digitVal_sub (fun s => δ s.succ) (fun s => δ' s.succ) hW
    funext s
    refine Fin.cases h0 (fun s => congrFun htail s) s

end Digits

/-! ### Small unipotent elements -/

section Small

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable {n : ℕ}

open CellCount

theorem level_uniformizer_pow_mul (t : ℕ) {x : F.Carrier} (hx : T.discreteValuation x ≤ 1) :
    Level T t (T.uniformizer ^ t * x) := by
  have h := (level_uniformizer_mul_iff (T := T) (t : ℤ) (-(t : ℤ)) x).mpr
    (by simpa [Level] using hx)
  simpa using h

theorem continuous_unip {N : ℕ} (S : Finset (Fin N)) :
    letI := T.topology
    Continuous (unip S : (Pairs S → F.Carrier) → GeneralLinear N F.Carrier) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have hoff : Continuous
      (offMatrix S : (Pairs S → F.Carrier) → Matrix (Fin N) (Fin N) F.Carrier) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    simp only [offMatrix]
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  exact Units.continuous_iff.mpr ⟨continuous_const.add hoff, continuous_const.sub hoff⟩

/-- Unipotent elements with entries in a small enough lattice lie in a given open
subgroup of the general linear group. -/
theorem exists_unip_mem (S : Finset (Fin n)) :
    letI := T.topology
    ∀ K : OpenSubgroup (GeneralLinear n F.Carrier), ∃ t : ℕ, ∀ X : Pairs S → F.Carrier,
      (∀ x, T.discreteValuation (X x) ≤ 1) →
        ((unip S (fun x => T.uniformizer ^ t * X x)) : GeneralLinear n F.Carrier) ∈ K := by
  let := T.topology
  intro K
  have hcont : Continuous fun X : Pairs S → F.Carrier =>
      ((unip S X) : GeneralLinear n F.Carrier) :=
    (continuous_unip T S)
  have hmem : (fun X : Pairs S → F.Carrier => ((unip S X) : GeneralLinear n F.Carrier)) ⁻¹'
      (K : Set (GeneralLinear n F.Carrier)) ∈ 𝓝 (0 : Pairs S → F.Carrier) := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    rw [unip_zero]
    exact K.isOpen.mem_nhds K.one_mem
  rw [nhds_pi, Filter.mem_pi'] at hmem
  obtain ⟨I, u, hu, hsub⟩ := hmem
  choose e he using fun x => T.exists_additiveLattice_subset (hu x)
  refine ⟨∑ x, (e x).natAbs, fun X hX => hsub fun x _ => he x ?_⟩
  have hle : -(((∑ x, (e x).natAbs : ℕ)) : ℤ) ≤ e x := by
    have h1 : (e x).natAbs ≤ ∑ x, (e x).natAbs :=
      Finset.single_le_sum (f := fun x => (e x).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ x)
    have h2 := neg_abs_le (e x)
    rw [← Int.natCast_natAbs] at h2
    have h3 : ((e x).natAbs : ℤ) ≤ ((∑ x, (e x).natAbs : ℕ) : ℤ) := by exact_mod_cast h1
    omega
  rw [SetLike.mem_coe, LocalFieldPackage.TopologicalData.mem_additiveLattice]
  exact (level_uniformizer_pow_mul T _ (hX x)).trans (WithZero.exp_le_exp.mpr hle)

end Small

section Disjoint

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable {n : ℕ}

open CellCount

theorem pow_apply_val_eq_diagonal (S : Finset (Fin n))
    {g : GeneralLinear n F.Carrier}
    (hg : (g : Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => if a ∈ S then T.uniformizer else 1)) (M : ℕ) :
    ((g ^ M : GeneralLinear n F.Carrier) : Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => if a ∈ S then
        ((LocalFactor.LocalAbelian.uniformizerUnit T ^ M : F.Carrierˣ) : F.Carrier) else 1) := by
  rw [Units.val_pow_eq_pow_val, hg, Matrix.diagonal_pow]
  congr 1
  funext a
  simp only [Pi.pow_apply]
  split_ifs <;> simp

/-- Two translated cells with the same image modulo the centre have unipotent
coordinates agreeing to level `M`. -/
theorem level_of_mk_eq (S : Finset (Fin n)) {g : GeneralLinear n F.Carrier}
    (hg : (g : Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => if a ∈ S then T.uniformizer else 1)) (M : ℕ)
    {Y Y' : Pairs S → F.Carrier} {k k' : GeneralLinear n F.Carrier}
    (hk : k ∈ maximalCompact T n)
    (hk' : k' ∈ maximalCompact T n)
    (h : (QuotientGroup.mk ((unip S Y) * g ^ M * k) :
        GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) =
      QuotientGroup.mk ((unip S Y') * g ^ M * k')) (x : Pairs S) :
    Level T M (Y' x - Y x) := by
  have hj := QuotientGroup.eq.mp h
  have hd := pow_apply_val_eq_diagonal T S hg M
  set d := (g ^ M)
  set s := (unip S Y * d * k)⁻¹ * (unip S Y' * d * k') with hs_def
  have hconj := inv_mul_unip_mul S (LocalFactor.LocalAbelian.uniformizerUnit T ^ M) hd (Y' - Y)
  have hU : unip S (fun x => (((LocalFactor.LocalAbelian.uniformizerUnit T ^ M)⁻¹ :
      F.Carrierˣ) : F.Carrier) * (Y' - Y) x) = (k * (k')⁻¹) * s := by
    rw [← hconj, ← unip_inv_mul, mul_assoc (k), Subgroup.mem_center_iff.mp hj ((k')⁻¹),
      hs_def]
    group
  have hint := le_one_of_unip_eq T S (mul_mem hk (inv_mem hk')) hj hU x
  have h0 : Level T 0 (((LocalFactor.LocalAbelian.uniformizerUnit T ^ (-(M : ℤ)) :
      F.Carrierˣ) : F.Carrier) * (Y' x - Y x)) := by
    rw [level_zero_iff, zpow_neg, zpow_natCast]
    simpa using hint
  simpa using (level_uniformizer_mul_iff 0 (M : ℤ) _).mp h0

end Disjoint

/-! ### Cells of different powers are disjoint -/

section Disjoint

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable {n : ℕ}

/-- The diagonal units of the `M`-th power of the diagonal element with the
uniformizer on `S`. -/
def powUnits {N : ℕ} (S : Finset (Fin N)) (M : ℕ) (a : Fin N) : F.Carrierˣ :=
  if a ∈ S then LocalFactor.LocalAbelian.uniformizerUnit T ^ M else 1

theorem powUnits_val {N : ℕ} (S : Finset (Fin N)) (M : ℕ) :
    (fun a => ((powUnits T S M a : F.Carrierˣ) : F.Carrier)) =
      fun a => if a ∈ S then
        ((LocalFactor.LocalAbelian.uniformizerUnit T ^ M : F.Carrierˣ) : F.Carrier) else 1 := by
  funext a
  unfold powUnits
  split_ifs <;> simp

theorem valuation_uniformizerUnit_inv_pow_mul_pow (M M' : ℕ) :
    T.discreteValuation
        ((((LocalFactor.LocalAbelian.uniformizerUnit T ^ M)⁻¹ : F.Carrierˣ) : F.Carrier) *
          ((LocalFactor.LocalAbelian.uniformizerUnit T ^ M' : F.Carrierˣ) : F.Carrier)) =
      WithZero.exp (-(-(M : ℤ) + M')) := by
  rw [← Units.val_mul, ← zpow_natCast, ← zpow_natCast, ← zpow_neg, ← zpow_add,
    LocalFactor.LocalAbelian.uniformizerUnit_zpow_value]

/-- Two translated cells of powers `g ^ M` and `g ^ M'` with the same image
modulo the centre have the same exponent, when `S` and its complement are
nonempty. -/
theorem pow_eq_of_mk_eq (S : Finset (Fin n))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {g : GeneralLinear n F.Carrier}
    (hg : (g : Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => if a ∈ S then T.uniformizer else 1)) (M M' : ℕ)
    {Y Y' : Pairs S → F.Carrier} {k k' : GeneralLinear n F.Carrier}
    (hk : k ∈ maximalCompact T n)
    (hk' : k' ∈ maximalCompact T n)
    (h : (QuotientGroup.mk ((unip S Y) * g ^ M * k) :
        GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) =
      QuotientGroup.mk ((unip S Y') * g ^ M' * k')) : M = M' := by
  have hj := QuotientGroup.eq.mp h
  have hdv : (((g ^ M) : GeneralLinear n F.Carrier) :
      Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => ((powUnits T S M a : F.Carrierˣ) : F.Carrier)) := by
    rw [pow_apply_val_eq_diagonal T S hg M, powUnits_val]
  have hd'v : (((g ^ M') : GeneralLinear n F.Carrier) :
      Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => ((powUnits T S M' a : F.Carrierˣ) : F.Carrier)) := by
    rw [pow_apply_val_eq_diagonal T S hg M', powUnits_val]
  have hdinv := val_inv_of_val_eq_diagonal hdv
  have hd'inv := val_inv_of_val_eq_diagonal hd'v
  set d := (g ^ M) with hd_def
  set d' := (g ^ M') with hd'_def
  set s := (unip S Y * d * k)⁻¹ * (unip S Y' * d' * k') with hs_def
  obtain ⟨c, hcs⟩ := Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mp hj
  set κ := k * (k')⁻¹ with hκ
  have hκK : κ ∈ maximalCompact T n := mul_mem hk (inv_mem hk')
  have hκ' := (CellCount.mem_maximalCompact_iff κ).mp hκK
  have hL : d⁻¹ * unip S (Y' - Y) * d' = κ * s := by
    rw [← unip_inv_mul, hκ, mul_assoc (k), Subgroup.mem_center_iff.mp hj ((k')⁻¹), hs_def]
    group
  have hLinv : κ⁻¹ = s * (d'⁻¹ * unip S (Y - Y') * d) := by
    have e1 : (d⁻¹ * unip S (Y' - Y) * d')⁻¹ = d'⁻¹ * unip S (Y - Y') * d := by
      rw [mul_inv_rev, mul_inv_rev, inv_inv, ← unip_neg, neg_sub, mul_assoc]
    rw [← e1, hL, mul_inv_rev κ s, mul_inv_cancel_left]
  -- Diagonal entries of the two relations.
  have E1 : ∀ a, ((((powUnits T S M a)⁻¹ : F.Carrierˣ) : F.Carrier)) *
      ((powUnits T S M' a : F.Carrierˣ) : F.Carrier) =
        (κ : Matrix (Fin n) (Fin n) F.Carrier) a a * c := by
    intro a
    have h1 := congrArg
      (fun x : GeneralLinear n F.Carrier =>
        (x : Matrix (Fin n) (Fin n) F.Carrier) a a) hL
    simp only [Units.val_mul, hdinv, hd'v, diagonal_unip_diagonal_apply_self] at h1
    rw [h1, ← hcs, Matrix.scalar_apply, Matrix.mul_diagonal]
  have E2 : ∀ a, ((κ⁻¹ : GeneralLinear n F.Carrier) :
      Matrix (Fin n) (Fin n) F.Carrier) a a =
        c * ((((powUnits T S M' a)⁻¹ : F.Carrierˣ) : F.Carrier) *
          ((powUnits T S M a : F.Carrierˣ) : F.Carrier)) := by
    intro a
    rw [hLinv, Units.val_mul, ← hcs, Matrix.scalar_apply, Matrix.diagonal_mul, Units.val_mul,
      Units.val_mul, hd'inv, hdv, diagonal_unip_diagonal_apply_self]
  obtain ⟨a, ha⟩ := hS
  obtain ⟨b, hb⟩ := hSc
  have hb' : b ∉ S := Finset.mem_compl.mp hb
  have hPa : ∀ L : ℕ, powUnits T S L a = LocalFactor.LocalAbelian.uniformizerUnit T ^ L :=
    fun L => ite_eq_left ha
  have hPb : ∀ L : ℕ, powUnits T S L b = 1 := fun L => ite_eq_right hb'
  -- The scalar has valuation one.
  have hc1 : T.discreteValuation c ≤ 1 := by
    have h2 := hκ'.2 b b
    rw [E2 b, hPb, hPb, inv_one, Units.val_one, mul_one, mul_one] at h2
    exact h2
  have hc2 : 1 ≤ T.discreteValuation c := by
    have h1 := E1 b
    rw [hPb, hPb, inv_one, Units.val_one, mul_one] at h1
    have h2 := congrArg T.discreteValuation h1
    rw [map_one, map_mul] at h2
    rw [h2]
    exact mul_le_of_le_one_left' (hκ'.1 b b)
  have hcv : T.discreteValuation c = 1 := le_antisymm hc1 hc2
  -- The exponents agree.
  have hle1 : WithZero.exp (-(-(M : ℤ) + M')) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← valuation_uniformizerUnit_inv_pow_mul_pow T M M', ← hPa M, ← hPa M', E1 a, map_mul,
      hcv, mul_one]
    exact hκ'.1 a a
  have hle2 : WithZero.exp (-(-(M' : ℤ) + M)) ≤ (1 : WithZero (Multiplicative ℤ)) := by
    rw [← valuation_uniformizerUnit_inv_pow_mul_pow T M' M, ← hPa M, ← hPa M']
    have h2 := hκ'.2 a a
    rw [E2 a, map_mul, hcv, one_mul] at h2
    exact h2
  rw [WithZero.exp_le_one_iff] at hle1 hle2
  omega

end Disjoint

/-! ### The summed cell lower bound -/

section Lower

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)
variable {n : ℕ}

/-- A function on the central quotient bounded below by `F0 M` on the images of
`u * g ^ M * k` with `u, k` in an open subgroup `KP` of the integral group has integral at least `∑_{m < L} q ^ (m |S| |Sᶜ|) F0 (m + t) μ(KP)` for a
fixed `t` and every `L`, when `g` is diagonal with the
uniformizer on a nonempty proper subset `S` and `1` elsewhere. -/
theorem cells_sum_lower_bound (S : Finset (Fin n))
    (hS : S.Nonempty) (hSc : Sᶜ.Nonempty) {g : GeneralLinear n F.Carrier}
    (hg : (g : Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => if a ∈ S then T.uniformizer else 1)) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (KP : OpenSubgroup (GeneralLinear n F.Carrier)),
      (KP : Set (GeneralLinear n F.Carrier)) ⊆ maximalCompact T n →
      ∀ [MeasurableSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
        [BorelSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
        (μ : Measure (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)))
        [μ.IsMulLeftInvariant]
        (f : GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier) → ℝ≥0∞) (F0 : ℕ → ℝ≥0∞),
        (∀ M : ℕ, ∀ u ∈ KP, ∀ k ∈ KP, F0 M ≤ f (QuotientGroup.mk (u * g ^ M * k))) →
        ∃ t : ℕ, ∀ L : ℕ,
          ∑ m ∈ Finset.range L, (T.residueCardinality : ℝ≥0∞) ^ (m * (S.card * Sᶜ.card)) *
              (F0 (m + t) * μ (QuotientGroup.mk '' (KP : Set (GeneralLinear n F.Carrier)))) ≤
            ∫⁻ q, f q ∂μ := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro KP hKP _ _ μ _ f F0 hf
  obtain ⟨t, ht⟩ := exists_unip_mem T S KP
  refine ⟨t, fun L => ?_⟩
  classical
  have := T.finite_residueField
  let := Fintype.ofFinite T.ResidueField
  let h : (Σ m : Fin L, (Pairs S → Fin m.val → T.ResidueField)) → GeneralLinear n F.Carrier := fun i =>
    (unip S (fun x => T.uniformizer ^ t * digitVal T (i.2 x))) * g ^ (i.1.val + t)
  have hcard : ∀ m : ℕ, (Fintype.card (Pairs S → Fin m → T.ResidueField) : ℝ≥0∞) =
      (T.residueCardinality : ℝ≥0∞) ^ (m * (S.card * Sᶜ.card)) := by
    intro m
    rw [Fintype.card_fun, Fintype.card_fun, card_pairs,
      LocalFieldData.residueCardinality, Nat.card_eq_fintype_card, ← pow_mul,
      Fintype.card_fin]
    push_cast
    rfl
  have hsum : ∑ m ∈ Finset.range L, (T.residueCardinality : ℝ≥0∞) ^ (m * (S.card * Sᶜ.card)) *
      (F0 (m + t) * μ (QuotientGroup.mk '' (KP : Set (GeneralLinear n F.Carrier)))) =
      ∑ i : (Σ m : Fin L, (Pairs S → Fin m.val → T.ResidueField)),
        F0 (i.1.val + t) * μ (QuotientGroup.mk '' (KP : Set (GeneralLinear n F.Carrier))) := by
    rw [Finset.sum_range, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  rw [hsum]
  refine sum_mul_le_lintegral (Subgroup.center (GeneralLinear n F.Carrier)) μ h KP.isOpen ?_ f
    (fun i => F0 (i.1.val + t)) ?_
  · rintro ⟨m, δ⟩ ⟨m', δ'⟩ hne
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩ ⟨_, ⟨k', hk', rfl⟩, he⟩
    apply hne
    have hkj := hKP hk
    have hk'j := hKP hk'
    have heq : (QuotientGroup.mk (h ⟨m, δ⟩ * k) :
        GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)) =
          QuotientGroup.mk (h ⟨m', δ'⟩ * k') := by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_mul]
      exact he.symm
    have hmm := pow_eq_of_mk_eq T S hS hSc hg (m.val + t) (m'.val + t) hkj hk'j heq
    obtain rfl : m = m' := Fin.ext (by omega)
    refine congrArg (Sigma.mk m) (funext fun x => ?_)
    have hl := level_of_mk_eq T S hg (m.val + t) hkj hk'j heq x
    rw [← mul_sub] at hl
    have hl' := level_of_uniformizer_pow_mul t hl
    have hm : ((m.val + t : ℕ) : ℤ) - (t : ℤ) = (m.val : ℤ) := by push_cast; ring
    rw [hm] at hl'
    exact eq_of_level_digitVal_sub T _ _ hl'
  · intro i k hk
    exact hf (i.1.val + t) _ (ht _ fun x => digitVal_le_one T _) k hk

end Lower


variable {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]

/-- A geometric coefficient along a proper diagonal cut of a square-integrable
representation must have normalized ratio of norm strictly less than one. -/
theorem strict_of_coefficient (S : Finset (Fin n)) (hS : S.Nonempty) (hSc : Sᶜ.Nonempty)
    {g : GeneralLinear n F.Carrier}
    (hg : (g : Matrix (Fin n) (Fin n) F.Carrier) =
      Matrix.diagonal (fun a => if a ∈ S then T.uniformizer else 1))
    (lam : ℂ) (z : ℂˣ) (δ : ℝ)
    (hδ : δ = (T.residueCardinality : ℝ) ^ (-((S.card * Sᶜ.card : ℕ) : ℤ)))
    (hlamnorm : ‖lam‖ = Real.sqrt δ * ‖(z : ℂ)‖) :
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ [MeasurableSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      [BorelSpace (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier))]
      (μ : Measure (GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier)))
      [μ.IsHaarMeasure] (σ : Representation ℂ (GeneralLinear n F.Carrier) V),
      IsSquareIntegrableModCenter σ μ →
      ∀ K : OpenSubgroup (GeneralLinear n F.Carrier),
      (K : Set (GeneralLinear n F.Carrier)) ⊆ maximalCompact T n →
      ∀ (ℓ : SmoothDual σ) (x : V), (ℓ : Module.Dual ℂ V) x ≠ 0 →
      (∀ k ∈ K, σ k x = x) →
      (∀ k ∈ K, ∀ y, (ℓ : Module.Dual ℂ V) (σ k y) = (ℓ : Module.Dual ℂ V) y) →
      (∀ m : ℕ, (ℓ : Module.Dual ℂ V) (σ (g ^ m) x) = lam ^ m * (ℓ : Module.Dual ℂ V) x) →
      ‖(z : ℂ)‖ < 1 := by
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro _ _ μ _ σ hsq K hKU ℓ x hℓx hxK hℓK hcoef
  obtain ⟨_, χ, hL2⟩ := hsq
  set P : ℕ := S.card * Sᶜ.card with hP
  set q : ℝ := (T.residueCardinality : ℝ) with hq
  have hq1 : 1 < q := by unfold q; exact_mod_cast T.residueCardinality_gt_one
  have hq0 : 0 < q := by linarith
  have hcell : ∀ M : ℕ, ∀ u ∈ K, ∀ k ∈ K,
      matrixCoefficient σ (ℓ : Module.Dual ℂ V) x (u * g ^ M * k) =
        lam ^ M * (ℓ : Module.Dual ℂ V) x := by
    intro M u hu k hk
    change (ℓ : Module.Dual ℂ V) (σ (u * g ^ M * k) x) = _
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, hxK k hk, hℓK u hu]
    exact hcoef M
  have hδpos : 0 < δ := by
    rw [hδ]
    exact zpow_pos hq0 _
  have hψpos : 0 < ‖(z : ℂ)‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hlampos : 0 < ‖lam‖ := by
    rw [hlamnorm]
    exact mul_pos (Real.sqrt_pos.mpr hδpos) hψpos
  have hℓpos : 0 < ‖(ℓ : Module.Dual ℂ V) x‖ := norm_pos_iff.mpr hℓx
  set s := μ (QuotientGroup.mk '' (K : Set (GeneralLinear n F.Carrier))) with hs
  have hs0 : 0 < s :=
    (QuotientGroup.isOpenMap_coe _ K.isOpen).measure_pos μ
      ⟨_, Set.mem_image_of_mem _ K.one_mem⟩
  let f : GeneralLinear n F.Carrier ⧸ Subgroup.center (GeneralLinear n F.Carrier) → ℝ≥0∞ :=
    fun z => ‖χ.coefficientNorm (ℓ : Module.Dual ℂ V) x z‖ₑ ^ (2 : ℝ)
  have hI : ∫⁻ z, f z ∂μ < ⊤ := by
    have h := lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top
      (p := 2) (by norm_num) (by norm_num) (hL2 ℓ x).eLpNorm_lt_top
    simpa only [ENNReal.toReal_ofNat] using h
  obtain ⟨t, ht⟩ := cells_sum_lower_bound T S hS hSc hg K hKU μ f
      (fun M => ‖lam ^ M * (ℓ : Module.Dual ℂ V) x‖ₑ ^ (2 : ℝ)) (by
        intro M u hu k hk
        refine le_of_eq ?_
        show _ = ‖χ.coefficientNorm (ℓ : Module.Dual ℂ V) x
          (QuotientGroup.mk (u * g ^ M * k))‖ₑ ^ (2 : ℝ)
        rw [UnitaryCentralCharacter.coefficientNorm_mk, hcell M u hu k hk, enorm_norm])
  by_contra hge
  push Not at hge
  -- The ratio of consecutive cell contributions is `‖ψ(c)‖ ^ 2 ≥ 1`.
  have hkey : (1 : ℝ≥0∞) ≤ (T.residueCardinality : ℝ≥0∞) ^ P * ‖lam‖ₑ ^ 2 := by
    have hreal : q ^ P * ‖lam‖ ^ 2 = ‖(z : ℂ)‖ ^ 2 := by
      rw [hlamnorm, mul_pow, Real.sq_sqrt hδpos.le, hδ, zpow_neg, zpow_natCast, ← mul_assoc,
        mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), one_mul]
    have hconv : (T.residueCardinality : ℝ≥0∞) ^ P * ‖lam‖ₑ ^ 2 =
        ENNReal.ofReal (q ^ P * ‖lam‖ ^ 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hq0.le,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hq, ENNReal.ofReal_natCast]
    rw [hconv, hreal]
    exact ENNReal.one_le_ofReal.mpr (one_le_pow₀ hge)
  set C0 : ℝ≥0∞ := ‖lam‖ₑ ^ (2 * t) * ‖(ℓ : Module.Dual ℂ V) x‖ₑ ^ 2 * s with hC0
  have hC0ne : C0 ≠ 0 := by
    have h1 : ‖lam‖ₑ ≠ 0 := enorm_ne_zero.mpr (norm_pos_iff.mp hlampos)
    have h2 : ‖(ℓ : Module.Dual ℂ V) x‖ₑ ≠ 0 := enorm_ne_zero.mpr hℓx
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)) hs0.ne'
  have hterm : ∀ m : ℕ, C0 ≤ (T.residueCardinality : ℝ≥0∞) ^ (m * (S.card * Sᶜ.card)) *
      (‖lam ^ (m + t) * (ℓ : Module.Dual ℂ V) x‖ₑ ^ (2 : ℝ) * s) := by
    intro m
    have e : (T.residueCardinality : ℝ≥0∞) ^ (m * (S.card * Sᶜ.card)) *
        (‖lam ^ (m + t) * (ℓ : Module.Dual ℂ V) x‖ₑ ^ (2 : ℝ) * s) =
        ((T.residueCardinality : ℝ≥0∞) ^ P * ‖lam‖ₑ ^ 2) ^ m * C0 := by
      rw [ENNReal.rpow_two, enorm_mul, enorm_pow, hC0, ← hP]
      ring
    rw [e]
    exact le_mul_of_one_le_left' (one_le_pow₀ hkey)
  have hsumL : ∀ L : ℕ, (L : ℝ≥0∞) * C0 ≤ ∫⁻ z, f z ∂μ := by
    intro L
    calc (L : ℝ≥0∞) * C0 = ∑ m ∈ Finset.range L, C0 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ m ∈ Finset.range L, (T.residueCardinality : ℝ≥0∞) ^ (m * (S.card * Sᶜ.card)) *
            (‖lam ^ (m + t) * (ℓ : Module.Dual ℂ V) x‖ₑ ^ (2 : ℝ) * s) :=
          Finset.sum_le_sum fun m _ => hterm m
      _ ≤ ∫⁻ z, f z ∂μ := ht L
  obtain ⟨L, hL⟩ := ENNReal.exists_nat_gt (ENNReal.div_lt_top hI.ne hC0ne).ne
  rw [ENNReal.div_lt_iff (Or.inl hC0ne) (Or.inr hI.ne)] at hL
  exact absurd ((hsumL L).trans_lt hL) (lt_irrefl _)


end Langlands.AllFieldBZ.Endpoint
