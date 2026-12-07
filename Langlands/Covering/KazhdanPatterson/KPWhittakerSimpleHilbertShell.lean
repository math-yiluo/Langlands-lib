import Langlands.Covering.KazhdanPatterson.KPWhittakerSimpleTameShell
import Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTame
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.Representation.Plancherel.LocalFieldUnits

/-! # The nonpositive shells of a simple intertwiner for the Hilbert symbol -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Geometric Induction Jacquet.Localization MeasureTheory MeasureTheory.Measure
open HarmonicAnalysis (UnitaryAdditiveCharacter)
open Langlands.ClassFieldTheory.Local (localUniformizer normalizedUnitOrder_eq_zero_iff)
open Langlands.Covering.BrylinskiDeligne.LocalTorusCover
  (orderHom mem_ker_orderHom orderHom_localUniformizer hilbertPairing_unit_iff)
open scoped NNReal ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

section Units

open ValuativeRel in
/-- The integral units are the kernel of the normalized order `orderHom F`. -/
theorem unitGroup_eq_ker_orderHom_of_localField : FML.unitGroup F = (orderHom F).ker := by
  ext a
  change a ∈ (valuation F).valuationSubring.unitGroup ↔ a ∈ (orderHom F).ker
  rw [Valuation.mem_unitGroup_iff, mem_ker_orderHom, normalizedUnitOrder_eq_zero_iff]

/-- If `|n| = 1`, then `n` is nonzero in the residue field. -/
theorem natCast_residue_ne_zero_of_abs_eq_one {n : ℕ} (hn : (n : F) ≠ 0)
    (h : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) : (n : 𝓀[F]) ≠ 0 := by
  let a := Units.mk0 (n : F) hn
  have ha : Langlands.Plancherel.fieldNormUnits F a = 1 := by
    apply Units.ext
    apply NNReal.eq
    exact (Langlands.Plancherel.fieldNormUnits_val F a).trans h
  have hU : a ∈ FML.unitGroup F := by
    rw [← Langlands.Plancherel.fieldNormUnits_ker F, MonoidHom.mem_ker]
    exact ha
  have hv : ValuativeRel.valuation F ((n : 𝒪[F]) : F) = 1 :=
    (Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) a).mp hU
  have hu : IsUnit (n : 𝒪[F]) :=
    (Valuation.integer.integers (ValuativeRel.valuation F)).isUnit_of_one' hv
  have hr := hu.map (IsLocalRing.residue 𝒪[F])
  rw [map_natCast] at hr
  exact hr.ne_zero

/-- The lift `residueLiftUnit c` of a nonzero residue is an integral unit. -/
theorem residueLiftUnit_mem_unitGroup (c : 𝓀[F]ˣ) : residueLiftUnit c ∈ FML.unitGroup F := by
  rw [FML.mem_unitGroup_iff_ord_eq_zero, residueLiftUnit_val]
  exact ord_residueLift_of_ne_zero c.ne_zero

/-- Every unit `u` of the valuation ring is the lift of its residue up to a principal unit:
`ord (u c̃⁻¹ - 1) ≥ 1` for some `c ∈ 𝓀ˣ`. -/
theorem exists_le_ord_mul_residueLiftUnit_inv_sub_one {u : Fˣ} (hu : FML.ord F (u : F) = 0) :
    ∃ c : 𝓀[F]ˣ,
      ((1 : ℤ) : WithTop ℤ) ≤ FML.ord F (((u * (residueLiftUnit c)⁻¹ : Fˣ) : F) - 1) := by
  have hmem : (u : F) ∈ 𝒪[F] := (FML.ord_nonneg_iff_mem_integer F _).mp (by rw [hu])
  let x : 𝒪[F] := ⟨u, hmem⟩
  have hx0 : IsLocalRing.residue 𝒪[F] x ≠ 0 := by
    intro h0
    rw [IsLocalRing.residue_eq_zero_iff, FML.mem_maximalIdeal_iff_ord_pos] at h0
    change 0 < FML.ord F (u : F) at h0
    rw [hu] at h0
    exact lt_irrefl _ h0
  refine ⟨Units.mk0 _ hx0, ?_⟩
  have h := le_ord_mul_inv_sub_one_of_residue_eq (x := x)
    (y := ⟨residueLift (IsLocalRing.residue 𝒪[F] x), residueLift_mem _⟩)
    (residue_residueLift _).symm (ord_residueLift_of_ne_zero hx0)
  rw [Units.val_mul, Units.val_inv_eq_inv_val, residueLiftUnit_val, Units.val_mk0]
  exact h

end Units

section Hilbert

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
/-- The Hilbert symbol and its inverse are skew: `H(b, a) = H(a, b)⁻¹`. -/
theorem hilbert_swap (a b : Fˣ) : H b a = (H a b)⁻¹ := by
  have h : KTheory.hilbertNormResiduePairing hζ b a =
      (KTheory.hilbertNormResiduePairing hζ a b)⁻¹ := by
    rw [KTheory.hilbertNormResiduePairing_apply, KTheory.hilbertNormResiduePairing_apply]
    exact eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  rcases hH with rfl | rfl
  · exact h
  · rw [MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, h]

include hH in
/-- **The units detect the order modulo `n`** (tame case), for the Hilbert symbol and its
inverse: for `a` of order `e`, `H(a, u) = 1` for every integral unit `u` exactly when `n ∣ e`. -/
theorem hilbert_forall_unitGroup_eq_one_iff (hres : (n : 𝓀[F]) ≠ 0) (a : Fˣ) {e : ℤ}
    (ha : FML.ord F (a : F) = e) :
    (∀ u ∈ FML.unitGroup F, H a u = 1) ↔ (n : ℤ) ∣ e := by
  have hiff : (∀ u ∈ FML.unitGroup F, H a u = 1) ↔
      ∀ u ∈ (orderHom F).ker, KTheory.hilbertNormResiduePairing hζ a u = 1 := by
    rw [← unitGroup_eq_ker_orderHom_of_localField]
    rcases hH with rfl | rfl
    · exact Iff.rfl
    · simp only [MonoidHom.inv_apply, inv_eq_one]
  have he := hilbertPairing_unit_iff hζ hres a
  change (∀ u ∈ (orderHom F).ker, KTheory.hilbertNormResiduePairing hζ a u = 1) ↔ _ at he
  rw [hiff]
  constructor
  · intro hs
    obtain ⟨k, hk⟩ := he.mp hs
    let b : Fˣ := localUniformizer F ^ k
    have hw : a * (b ^ n)⁻¹ ∈ FML.unitGroup F := by
      rw [unitGroup_eq_ker_orderHom_of_localField, MonoidHom.mem_ker, map_mul, map_inv, map_pow,
        map_zpow, orderHom_localUniformizer]
      apply Multiplicative.toAdd.injective
      rw [toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_ofAdd, hk, toAdd_one, smul_eq_mul,
        mul_one, nsmul_eq_mul, add_neg_cancel]
    have hb0 : (b : F) ≠ 0 := b.ne_zero
    obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hb0)
    have haF : (a : F) = ((a * (b ^ n)⁻¹ : Fˣ) : F) * (b : F) ^ n := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        inv_mul_cancel_right₀ (pow_ne_zero _ hb0)]
    have hord : FML.ord F (a : F) = ((n * j : ℤ) : WithTop ℤ) := by
      rw [haF, FML.ord_mul, FML.ord_unitGroup F _ hw, zero_add, (FML.ord F).map_pow, ← hj,
        ← WithTop.coe_nsmul, nsmul_eq_mul]
    rw [ha, WithTop.coe_inj] at hord
    exact ⟨j, hord⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨x, hx0, hx⟩ := FML.ord_surjective_nonzero F m
    let b : Fˣ := Units.mk0 x hx0
    let w : Fˣ := a * (b ^ n)⁻¹
    have hb : FML.ord F ((b ^ n : Fˣ) : F) = ((n * m : ℤ) : WithTop ℤ) := by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, (FML.ord F).map_pow, hx, ← WithTop.coe_nsmul,
        nsmul_eq_mul]
    have hw : w ∈ (orderHom F).ker := by
      rw [← unitGroup_eq_ker_orderHom_of_localField, FML.mem_unitGroup_iff_ord_eq_zero]
      change FML.ord F ((a * (b ^ n)⁻¹ : Fˣ) : F) = 0
      rw [Units.val_mul, Units.val_inv_eq_inv_val, FML.ord_mul, ord_inv_of_eq hb, ha,
        ← WithTop.coe_add, add_neg_cancel]
      rfl
    have hw1 := (hilbertPairing_unit_iff hζ hres w).mpr (by
      rw [MonoidHom.mem_ker.mp hw, toAdd_one]
      exact dvd_zero _)
    change ∀ u ∈ (orderHom F).ker, KTheory.hilbertNormResiduePairing hζ w u = 1 at hw1
    intro u hu
    have haw : a = w * b ^ n := by
      simp only [w, inv_mul_cancel_right]
    have hpow : ∀ z : rootsOfUnity n F, z ^ n = 1 := fun z =>
      Subtype.ext ((mem_rootsOfUnity n (z : Fˣ)).mp z.property)
    change (KTheory.hilbertNormResiduePairing hζ).flip u a = 1
    rw [haw, map_mul, map_pow, MonoidHom.flip_apply, MonoidHom.flip_apply, hw1 u hu, one_mul,
      hpow]

end Hilbert

section ResidueCharacter

variable {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH in
/-- **Triviality of the residual Hilbert character** (tame case): for `a` of order `e`, the
character `hilbertResidueMulChar` of `ā ↦ ε(H(a, ã))` is trivial exactly when `n ∣ e`. -/
theorem hilbertResidueMulChar_eq_one_iff (hn : (n : F) ≠ 0)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (a : Fˣ) {e : ℤ} (ha : FML.ord F (a : F) = e) :
    hilbertResidueMulChar ε hn hn1 H hA a = 1 ↔ (n : ℤ) ∣ e := by
  have hres := natCast_residue_ne_zero_of_abs_eq_one hn hn1
  rw [← hilbert_forall_unitGroup_eq_one_iff hζ hH hres a ha]
  constructor
  · intro hχ u hu
    obtain ⟨c, hc⟩ := exists_le_ord_mul_residueLiftUnit_inv_sub_one (FML.ord_unitGroup F u hu)
    have h1 : H a (u * (residueLiftUnit c)⁻¹) = 1 := eq_one_of_le_ord_sub_one hn hn1 hA (H a) hc
    have h2 : ((ε.val (H a (residueLiftUnit c)) : ℂˣ) : ℂ) = 1 := by
      rw [← hilbertResidueMulChar_apply ε hn hn1 H hA a c, hχ, MulChar.one_apply_coe]
    have h3 : H a (residueLiftUnit c) = 1 :=
      ε.property ((Units.ext h2).trans (map_one ε.val).symm)
    calc H a u = H a (u * (residueLiftUnit c)⁻¹) * H a (residueLiftUnit c) := by
          rw [← map_mul, inv_mul_cancel_right]
      _ = 1 := by rw [h1, h3, one_mul]
  · intro h
    refine MulChar.ext fun c => ?_
    rw [hilbertResidueMulChar_apply, MulChar.one_apply_coe, h _ (residueLiftUnit_mem_unitGroup c),
      map_one, Units.val_one]

end ResidueCharacter

section SurvivingShell

/-- The residue `j₀ ∈ {0, …, n - 1}` of `-e` modulo `n`: the unique `j` in this range with
`n ∣ e + j` (`dvd_add_iff_eq_kpSurvivingShellIndex`). -/
def kpSurvivingShellIndex (n : ℕ) [NeZero n] (e : ℤ) : Fin n :=
  ⟨((-e) % (n : ℤ)).toNat, by
    have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
    have h1 := Int.emod_nonneg (-e) hn.ne'
    have h2 := Int.emod_lt_of_pos (-e) hn
    generalize (-e) % (n : ℤ) = z at h1 h2
    omega⟩

theorem dvd_add_iff_eq_kpSurvivingShellIndex {n : ℕ} [NeZero n] (e : ℤ) (j : Fin n) :
    (n : ℤ) ∣ e + ((j : ℕ) : ℤ) ↔ j = kpSurvivingShellIndex n e := by
  have hn : (0 : ℤ) < n := by exact_mod_cast NeZero.pos n
  have h1 := Int.emod_nonneg (-e) hn.ne'
  have hj := j.isLt
  constructor
  · intro h
    have hm : ((j : ℕ) : ℤ) ≡ -e [ZMOD n] := by
      apply Int.modEq_iff_dvd.mpr
      have h' := dvd_neg.mpr h
      rwa [neg_add, ← sub_eq_add_neg] at h'
    have hjj : ((j : ℕ) : ℤ) % n = (j : ℕ) :=
      Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hj)
    have heq : ((j : ℕ) : ℤ) = (-e) % n := hjj.symm.trans hm
    apply Fin.ext
    change (j : ℕ) = ((-e) % (n : ℤ)).toNat
    rw [← heq, Int.toNat_natCast]
  · intro h
    have hz : ((j : ℕ) : ℤ) = (-e) % n := by
      rw [h]
      exact Int.toNat_of_nonneg h1
    rw [hz, Int.emod_def]
    exact ⟨-((-e) / n), by ring⟩

end SurvivingShell

variable {r n : ℕ} [NeZero n]
  {σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

local notation "T̃" => leviPreimage (BlockShape.singletons (r + 1)) σ

variable (P : KPPrincipalSeriesCharacter σ D ε) (i : Fin r) {g : σ.Extension}
  (hg : projection σ g = permutation (r + 1) F (simpleSwap i))
  (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

section Shells

include hH in
/-- The residual character of the shell function at `ϖ^k` is trivial exactly when
`n ∣ e - k`, where `e = ord (b'_i b'_{i+1}⁻¹)` and `b' = g⁻¹ b g`. -/
theorem kpSimpleResidueCharacter_zpow_eq_one_iff
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (b : T̃) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) (k : ℤ) :
    kpSimpleResidueCharacter ε hn i hg hn1 H hA b
        (Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F) ^ k) = 1 ↔
      (n : ℤ) ∣ e - k := by
  refine hilbertResidueMulChar_eq_one_iff hζ hH ε hn hn1 hA _ ?_
  rw [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_mk0,
    FML.ord_mul, he, ord_inv_of_eq (ord_uniformizer_zpow k), ← WithTop.coe_add, sub_eq_add_neg]

variable (ψ : UnitaryAdditiveCharacter F)

set_option maxHeartbeats 1000000 in
include hH in
/-- **The nonpositive shells** (Hilbert symbol, tame case). With `e = ord (b'_i b'_{i+1}⁻¹)`,
`j₀ = kpSurvivingShellIndex n e` is the unique index in `0 ≤ j < n` whose residual character is
trivial; every other shell integral of order `-j` vanishes, and the sum of the shell integrals of
orders `-j`, `0 ≤ j < n`, is the integral at `j₀`, namely `vol(𝔭^{1-j₀}) (q - 1) Φ(ϖ^{-j₀})`. -/
theorem sum_kpSimpleShellIntegral_eq_of_hilbert [Fintype 𝓀[F]] (μF : @Measure F (borel F))
    (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) (b : T̃) (v : P.torusRepresentation.obj.obj)
    {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) :
    letI : MeasurableSpace F := borel F
    ∑ j : Fin n, kpSimpleShellIntegral hn P ψ i hg μF b v (-((j : ℕ) : ℤ)) =
      μF.real (FML.lattice F (-((kpSurvivingShellIndex n e : ℕ) : ℤ) + 1) : Set F) •
        (((Fintype.card 𝓀[F] - 1 : ℕ) : ℂ) * kpSimpleShellFunction hn P i hg b v
          (LocalField.uniformizer F ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ)))) := by
  classical
  have hskew : ∀ a b, H b a = (H a b)⁻¹ := hilbert_swap hζ hH
  have hk : ∀ j : Fin n, -((j : ℕ) : ℤ) ≤ 0 := fun j => by
    have := Int.natCast_nonneg (j : ℕ)
    omega
  rw [Finset.sum_eq_single (kpSurvivingShellIndex n e)]
  · have h1 := (kpSimpleResidueCharacter_zpow_eq_one_iff (ε := ε) hn i hg hζ hH hn1 hA b he
      (-((kpSurvivingShellIndex n e : ℕ) : ℤ))).mpr (by
        rw [sub_neg_eq_add, dvd_add_iff_eq_kpSurvivingShellIndex])
    rw [kpSimpleShellIntegral_of_nonpos_of_unitsCompatible hn P i hg ψ μF hμF H c hA hσ hskew hn1
      hχ1 hJ hψ0 b v (hk _), h1, MulChar.sum_one_eq_card_units, Fintype.card_units]
  · intro j _ hj
    refine kpSimpleShellIntegral_of_nonpos_eq_zero_of_unitsCompatible hn P i hg ψ μF hμF H c hA hσ
      hskew hn1 hχ1 hJ hψ0 b v (hk j) ?_
    rw [Ne, kpSimpleResidueCharacter_zpow_eq_one_iff hn i hg hζ hH hn1 hA b he, sub_neg_eq_add,
      dvd_add_iff_eq_kpSurvivingShellIndex]
    exact hj
  · intro h
    exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 1000000 in
include hH in
/-- **The transpose of a convergent simple intertwiner on a torus evaluation** (Hilbert symbol,
tame case). Under the hypotheses of `kpWhittakerTranspose_simple_torusEvaluation_eq_shellSum`
and `KPSimpleUnitsCompatible`, with `e = ord (b'_i b'_{i+1}⁻¹)` and
`j₀ = kpSurvivingShellIndex n e`,
`I♯(ev_b)(v) = vol(𝔭²) g(χ_ϖ⁻¹, ψ_𝓀) Φ(ϖ) + (1 - χ(π⁻¹))⁻¹ vol(𝔭^{1-j₀}) (q - 1) Φ(ϖ^{-j₀})`. -/
theorem kpWhittakerTranspose_simple_torusEvaluation_eq_of_hilbert [Fintype 𝓀[F]]
    (μF : @Measure F (borel F)) (hμF : letI : MeasurableSpace F := borel F; μF.IsAddHaarMeasure)
    (hnull : μF {0} = 0)
    (I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg))
    (hI : HasKPIntertwiningIntegral hn P hg (kpInversionMeasure D hn hg μF) I) (b : T̃)
    [FiniteDimensional ℂ P.torusRepresentation.obj.obj]
    (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
    (hχ1 : ∀ y : Fˣ, LocalField.residueNormalizedAbsoluteValue F (y : F) = 1 →
      (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc y : ℂ) = 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hχπ : ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc π⁻¹ : ℂ)‖ < 1)
    (hJ : KPSimpleUnitsCompatible P i hg)
    (hψ0 : ∀ z ∈ FML.lattice F 0, ψ.complex z = 1) {y : F}
    (hy : ((-1 : ℤ) : WithTop ℤ) ≤ FML.ord F y) (hψy : ψ.complex y ≠ 1) {e : ℤ}
    (he : FML.ord F ((torusUnits σ (torusPermutationConj σ hg b) i.castSucc *
      (torusUnits σ (torusPermutationConj σ hg b) i.succ)⁻¹ : Fˣ) : F) = e) :
    letI := D.topology
    letI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    letI : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
      LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
    letI : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
    letI : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
    letI : T2Space σ.Extension := D.t2Space
    letI : MeasurableSpace F := borel F
    ∀ [MeasurableSpace (kpWhittakerSubgroup σ D hn)] [BorelSpace (kpWhittakerSubgroup σ D hn)]
      (μ : Measure (kpWhittakerSubgroup σ D hn)) [IsMulLeftInvariant μ] [IsMulRightInvariant μ]
      [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] (v : P.torusRepresentation.obj.obj),
      kpWhittakerTranspose hn ψ I μ ((P.weylTwist hg).torusEvaluation b) v =
        μF.real (FML.lattice F 2 : Set F) •
            (gaussSum (kpSimpleResidueCharacter ε hn i hg hn1 H hA b
                (Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)))⁻¹
                (residueAddChar ψ.complex hψ0) *
              kpSimpleShellFunction hn P i hg b v (LocalField.uniformizer F)) +
          (1 - (kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i.succ i.castSucc π⁻¹ :
            ℂ))⁻¹ *
            μF.real (FML.lattice F (-((kpSurvivingShellIndex n e : ℕ) : ℤ) + 1) : Set F) •
              (((Fintype.card 𝓀[F] - 1 : ℕ) : ℂ) * kpSimpleShellFunction hn P i hg b v
                (LocalField.uniformizer F ^ (-((kpSurvivingShellIndex n e : ℕ) : ℤ)))) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let : NonarchimedeanGroup (GeneralLinear (r + 1) F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F (r + 1)
  let : T2Space (GeneralLinear (r + 1) F) := LocalFieldTopology.generalLinear_t2Space F (r + 1)
  let : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  let : T2Space σ.Extension := D.t2Space
  let : MeasurableSpace F := borel F
  intro _ _ μ _ _ _ _ v
  have hskew : ∀ a b, H b a = (H a b)⁻¹ := hilbert_swap hζ hH
  rw [kpWhittakerTranspose_simple_torusEvaluation_eq_shellSum hn P ψ i hg μF hμF hnull I hI b H c
      hA hσ hn1 hχ1 hπ hχπ hψ0 hy hψy μ v,
    kpSimpleShellIntegral_one_eq_gaussSum_of_unitsCompatible hn P i hg ψ μF hμF H c hA hσ hskew hn1
      hχ1 hJ hψ0 b v,
    sum_kpSimpleShellIntegral_eq_of_hilbert hn P i hg hζ hH ψ μF hμF c hA hσ hn1 hχ1 hJ hψ0 b v he]

end Shells

end Langlands.KazhdanPatterson
