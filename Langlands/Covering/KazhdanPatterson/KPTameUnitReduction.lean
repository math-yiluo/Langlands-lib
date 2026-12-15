import Langlands.Covering.KazhdanPatterson.KPTameHilbertWeight
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeUnrestrictedStatement

/-! # Reduction of tame unit transfer to nonsplit scalar powers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinearGroup (integralSubgroup)
open Filter ValuativeRel KTheory _root_.Matrix _root_.Polynomial BaseChange
open LocalField LocalClassField ClassFieldTheory.Local CharZeroLocalField
open JacquetLanglands
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction
attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space

local notation "Δ" => kpWeylDiscriminantFactor

open Classical in
/-- The remaining weighted orbital comparison over a single factor field. -/
def KPTameNonsplitUnit (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (n : ℕ) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (g s u : GeneralLinear d L) (x : Lˣ),
    IsTopologicalJordanDecomposition (residueChar L) g s u →
    s ∈ integralSubgroup (Fin d) (valuation L).integer →
    u ∈ integralSubgroup (Fin d) (valuation L).integer →
    IsRegularSemisimple (g ^ n) → IsRegularSemisimple u →
    s.val ^ n = algebraMap L _ x → valuation L (x : L) = 1 → (¬ ∃ y : L, y ^ n = x) →
    ∀ χ : Lˣ →* ℂˣ, χ.ker = normSubgroup L (KummerNorm.radicalField L n (x : L)) →
      (∀ y : Lˣ, valuation L (y : L) = 1 → χ y = 1) →
      RelativeUnitComparison (integralSubgroup (Fin d) (valuation L).integer) g u
        (χ.comp determinant) ((Δ u : ℂ) * (if Even n then ((kpStarSign g : ℤ) : ℂ) else 1)) (Δ g)

private theorem factor_jordan {G : Type*} [Group G] [TopologicalSpace G]
    {ι : Type*} {N : ι → Type*} [∀ i, Group (N i)] [∀ i, TopologicalSpace (N i)]
    {p : ℕ} {M : Subgroup G} (f : M ≃ₜ* (∀ i, N i)) (g s u : M)
    (h : IsTopologicalJordanDecomposition p g.val s.val u.val) (i : ι) :
    IsTopologicalJordanDecomposition p (f g i) (f s i) (f u i) := by
  obtain ⟨hg, hsu, ⟨m, hm, hpm, hs⟩, hu⟩ := h
  have hs' : s ^ m = 1 := Subtype.ext (by simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hs)
  have hu' : Tendsto (fun j : ℕ => u ^ (p ^ j)) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hu
  refine ⟨?_, ?_, ⟨m, hm, hpm, ?_⟩, ?_⟩
  · rw [show g = s * u from Subtype.ext hg, map_mul, Pi.mul_apply]
  · have h' : s * u = u * s := Subtype.ext hsu.eq
    change f s i * f u i = f u i * f s i
    rw [← Pi.mul_apply, ← map_mul, h', map_mul, Pi.mul_apply]
  · rw [← Pi.pow_apply, ← map_pow, hs', map_one, Pi.one_apply]
  · have hfc : Continuous f := f.continuous
    simpa only [Function.comp_def, map_pow, Pi.pow_apply, map_one, Pi.one_apply] using
      ((continuous_apply i).comp hfc).continuousAt.tendsto.comp hu'

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ} [NeZero n]

private theorem factor_residueChar (F L : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra F L] [(valuation F).HasExtension (valuation L)] :
    residueChar L = residueChar F := by
  have h : valuation L (residueChar F : L) < 1 := by
    rw [← map_natCast (algebraMap F L), Valuation.HasExtension.val_map_lt_one_iff (valuation F)
      (valuation L)]
    exact valuation_residueChar_lt_one F
  have hd : residueChar L ∣ residueChar F := by
    by_contra hn
    exact h.ne (valuation_natCast_eq_one L hn)
  exact ((residueChar_prime F).eq_one_or_self_of_dvd _ hd).resolve_left (residueChar_prime L).ne_one

private theorem correction_integral (hnp : n.Coprime (residueChar F))
    (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    {g : GeneralLinear r F} (hg : g ∈ integralSubgroup (Fin r) (FML.ringOfIntegers F)) :
    kpDeterminantStarCorrection H c g = 1 := by
  have hn := valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hnp.symm)
  have ha : valuation F (determinant g : F) = 1 := (mem_unitGroup_iff_valuation _).1
    ((mem_unitGroup_iff_mem_ringOfIntegers _).2 (determinant_mem_unitSubgroup _ hg))
  have hNR := hilbertNormResidue_eq_one_of_valuation_eq_one hn hζ ha ha
  have hHH : H (determinant g) (determinant g) = 1 := by
    rcases hH with rfl | rfl
    · exact hNR
    · change (hilbertNormResidue hζ _ _)⁻¹ = 1
      rw [hNR, inv_one]
  rw [kpDeterminantStarCorrection, hHH, _root_.one_zpow]

omit [NeZero n] in
private theorem degree_coprime_residueChar (hnAbs : residueNormalizedAbsoluteValue F (n : F) = 1) :
    n.Coprime (residueChar F) := by
  have hge := vle_of_residueNormalizedAbsoluteValue_le F (x := (1 : F)) (y := (n : F))
    (by rw [hnAbs, map_one])
  have hv := (Valuation.Compatible.vle_iff_le (v := valuation F) (1 : F) (n : F)).1 hge
  rw [map_one] at hv
  apply Nat.Coprime.symm
  apply (residueChar_prime F).coprime_iff_not_dvd.mpr
  rintro ⟨a, ha⟩
  rw [ha, Nat.cast_mul, map_mul] at hv
  exact (valuation_residueChar_lt_one F).not_ge (hv.trans (mul_le_of_le_one_right zero_le
    (valuation_natCast_le_one F a)))


omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
private theorem map_sign_inv [CharZero F] (he : Even n) (ε : rootsOfUnity n F →* ℂˣ)
    (hε : Function.Injective ε) (z : ℤˣ) : (↑(ε (kpSignRootOfUnity he z))⁻¹ : ℂ) = (z : ℤ) := by
  rcases Int.units_eq_one_or z with rfl | rfl
  · simp
  have hs : (ε (kpSignRootOfUnity he (-1)) : ℂ) ^ 2 = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow, Int.units_sq, map_one, map_one,
      Units.val_one]
  have heq : (ε (kpSignRootOfUnity he (-1)) : ℂ) = -1 := by
    refine (sq_eq_one_iff.mp hs).resolve_left fun h => ?_
    have heq : kpSignRootOfUnity (F := F) he (-1) = 1 := hε (by rw [map_one]; exact Units.ext h)
    have hval := congrArg (fun z : rootsOfUnity n F => (z.val : F)) heq
    change ((Int.castRingHom F) (-1)) = 1 at hval
    norm_num at hval
  simp [heq]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
set_option maxHeartbeats 800000 in
private theorem tame_local_factor [CharZero F] {L : Type} [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L]
    (hζ : (primitiveRoots n F).Nonempty) (hζL : (primitiveRoots n L).Nonempty)
    {k : ℤ} {ε : rootsOfUnity n F →* ℂˣ} (hk : k = 1 ∨ k = -1) (hε : Function.Injective ε)
    (hnL : n.Coprime (residueChar L)) (hp : KPTameNonsplitUnit L n)
    {d : ℕ} (hd : 0 < d) (g s u : GeneralLinear d L) (x : Lˣ)
    (hj : IsTopologicalJordanDecomposition (residueChar L) g s u)
    (hs : s ∈ integralSubgroup (Fin d) (valuation L).integer)
    (hu : u ∈ integralSubgroup (Fin d) (valuation L).integer)
    (hr : IsRegularSemisimple (g ^ n)) (hx : s.val ^ n = algebraMap L _ x)
    (hv : valuation L (x : L) = 1) :
    RelativeUnitComparison (integralSubgroup (Fin d) (valuation L).integer) g u
      (ε.comp ((kpIntegralHilbertWeight hζ hζL k x).comp (determinant (n := d))))⁻¹
      ((Δ (g ^ n) : ℂ) * (↑(ε (if he : Even n then kpSignRootOfUnity he (kpFactorSign g s)
        else 1))⁻¹ : ℂ)) (Δ g) := by
  classical
  have hn := valuation_natCast_eq_one L ((residueChar_prime L).coprime_iff_not_dvd.mp hnL.symm)
  have habs : residueNormalizedAbsoluteValue L (n : L) = 1 := by
    rw [Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq
      (hn.trans (map_one (valuation L)).symm), map_one]
  have hzero : aeval s.val (X ^ n - C (x : L)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hx, sub_self]
  have hdiv := BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero s.val _ hzero
  by_cases hy : ∃ y : L, y ^ n = x
  · have hweight := kpIntegralHilbertWeight_eq_one_of_root hζ hζL k hy
    obtain ⟨y, hy⟩ := hy
    have hsplit := ((X_pow_sub_C_splits_of_isPrimitiveRoot
      ((mem_primitiveRoots (NeZero.pos n)).mp hζL.choose_spec) hy).pow
      (Fintype.card (Fin d))).of_dvd (pow_ne_zero _ (X_pow_sub_C_ne_zero (NeZero.pos n) _)) hdiv
    have hχ : (ε.comp ((kpIntegralHilbertWeight hζ hζL k x).comp
        (determinant (n := d))))⁻¹ = 1 := by
      ext b : 1
      simp [hweight]
    rw [hχ]
    simpa [kpFactorSign, hsplit] using
      (kpSplitFactorRelativeUnit g s u x hj hs hsplit hx hnL habs hr)
  have hns : ¬ s.val.charpoly.Splits := by
    intro hsp
    obtain ⟨y, hy'⟩ := hsp.exists_eval_eq_zero (by
      rw [Matrix.charpoly_degree_eq_dim, Fintype.card_fin]
      exact Nat.cast_ne_zero.mpr hd.ne')
    apply hy
    have he := eval_eq_zero_of_dvd_of_eval_eq_zero hdiv hy'
    refine ⟨y, ?_⟩
    simpa only [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff (by simpa using hd.ne' :
      Fintype.card (Fin d) ≠ 0), sub_eq_zero] using he
  have he : g ^ n = scalar x * u ^ n := by
    rw [hj.1, hj.2.1.mul_pow, show s ^ n = scalar x from Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)]
  have hru : IsRegularSemisimple (u ^ n) := by
    rw [he] at hr
    simpa only [map_inv, inv_mul_cancel_left] using isRegularSemisimple_scalar_mul hr x⁻¹
  have hlim : HasCoprimePowersTendingToOne n u := ⟨_, (residueChar_prime L).pos, hnL, hj.2.2.2⟩
  have hΔ : Δ (g ^ n) = Δ u := by
    rw [he, ← kpWeylDiscriminantFactor_pow_eq_of_tendsto_coprime u habs hlim hru,
      kpWeylDiscriminantFactor, weylDiscriminant_scalar_mul]; rfl
  have hsg : (↑(ε (if he : Even n then kpSignRootOfUnity he (kpFactorSign g s) else 1))⁻¹ : ℂ) =
      if Even n then ((kpStarSign g : ℤ) : ℂ) else 1 := by
    by_cases hev : Even n
    · rw [dite_eq_left hev, ite_eq_left hev, map_sign_inv hev ε hε, kpFactorSign, ite_eq_right hns]
    · simp [hev]
  rw [hΔ, hsg]
  obtain ⟨hker, _, hunit⟩ := kpTameHilbertWeight hζ hζL k ε hk hε hn x hv
  exact hp d hd g s u x hj hs hu hr (kp_regular_of_power hru) hx hv hy _ hker hunit

/-- Reduction to the even-degree sign and the nonsplit weighted comparison over local fields. -/
def KPTameUnitReduction : Prop :=
  (∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n],
    Even n → n.Coprime (residueChar F) → (primitiveRoots n F).Nonempty → KPFactorStarSign F r n) →
  (∀ (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (n : ℕ) [NeZero n],
    n.Coprime (residueChar L) → (primitiveRoots n L).Nonempty → KPTameNonsplitUnit L n) →
  KPUnitHeckeUnrestrictedStatement

set_option maxHeartbeats 2400000 in
theorem kpTameUnitReduction : KPTameUnitReduction := by
  classical
  intro hsign hp' F _ _ _ _ _ r n _ hnAbs hn hζ H hH ε hinj
  by_cases hr : r ≤ 1
  · exact kpUnitHeckeComparison_of_le_one hn hζ H hH ε hr
  cases r with
  | zero => omega
  | succ r =>
    intro hA c hc ψ hψ κ σ D hD χt χ hε hχ
    have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
      simp only [MonoidHom.inv_apply, hilbertNormResiduePairing_skew hζ hH x y, inv_inv,
        inv_mul_cancel]
    have hκ (b d : Fin (r + 1) → Fˣ) : κ (diagonalUnits b, diagonalUnits d) = torusPairing H 0 b d :=
      steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ _) hskew b d
    have hσ (b d : Fin (r + 1) → Fˣ) : σ (diagonalUnits b, diagonalUnits d) = torusPairing H c b d := by
      dsimp only [σ]
      rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
        determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
        zpow_zero, mul_one, torusPairing_apply]
      rfl
    apply kpHeckeIntegralIdentity_unit_of_integralUnitFunctions (Nat.succ_pos r) hn hζ κ H c hA hH
      hσ D hD ε χ χt hε hχ
    apply kpIntegralUnitIdentity_of_noncoprimeCentralizers hn hnAbs hζ κ H hH c D hD.1 ε
    have hnp := degree_coprime_residueChar hnAbs
    obtain ⟨k, hk, hHk⟩ : ∃ k : ℤ, (k = 1 ∨ k = -1) ∧ H = hilbertNormResiduePairing hζ ^ k := by
      rcases hH with h | h
      · exact ⟨1, Or.inl rfl, by simpa using h⟩
      · exact ⟨-1, Or.inr rfl, by simpa using h⟩
    apply kpIntegralNoncoprimeCentralizerIdentity_of_factorComparisons hn hnp hζ κ H c k D hD.1 ε
      (fun b d => (hσ b d).trans (by rw [hHk]))
    intro g hgK s u h _ hreg hg hu m hm hsm ι _ L _ _ _ _ _ _ _ d hd x hζL
      e f hx hxm he _ hf hJ
    let : ∀ i, CharZero (L i) := fun i => charZero_of_injective_algebraMap (algebraMap F (L i)).injective
    let G := f ⟨g, hg⟩
    let U := f ⟨u, hu⟩
    let s' : glCentralizer (s ^ n) := ⟨s, by
      rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
      exact (Commute.refl s).pow_right n⟩
    let S := f s'
    have hpower (i : ι) : (S i).val ^ n = algebraMap (L i) _ (x i) := by
      rw [Matrix.ext_iff_mulVec]
      intro w
      have H := hf (s' ^ n) (e.symm (Pi.single i w)) i
      rw [Subgroup.coe_pow, show s'.val = s from rfl, he, LinearEquiv.apply_symm_apply,
        Pi.single_eq_same, map_pow, Pi.pow_apply, Units.val_pow_eq_pow_val] at H
      rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, H]
    have hK : IsClosed (integralSubgroup (Fin (r + 1)) (FML.ringOfIntegers F) : Set (GeneralLinear (r + 1) F)) :=
      (GeneralLinearGroup.isCompact_integralSubgroup (Fin (r + 1)) (valuation F).integer
        (IsNonarchimedeanLocalField.isCompact_closedBall F 1)).isClosed
    obtain ⟨hsK, huK⟩ := (h.mem_subgroup_iff (residueChar_prime F).pos _ hK).mp hgK
    have hp := (residueChar_prime F).pos
    have hres (i) := factor_residueChar F (L i)
    have hj (i) : IsTopologicalJordanDecomposition (residueChar (L i)) (G i) (S i) (U i) := by
      rw [hres]; exact factor_jordan f ⟨g, hg⟩ s' ⟨u, hu⟩ h i
    have hG (v) (i) : e (g.val *ᵥ v) i = (G i).val *ᵥ e v i := hf ⟨g, hg⟩ v i
    obtain ⟨a, ha, hpa, hsa⟩ := (h.pow n).2.2.1
    let q (j : ℕ) := residueChar F ^ (a.totient * j)
    have hlim (i) : Tendsto (fun j => (G i ^ n) ^ q j) atTop (𝓝 (scalar (x i))) := by
      let b : glCentralizer (s ^ n) := ⟨g, hg⟩
      let t : glCentralizer (s ^ n) := ⟨s ^ n, by
        rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]⟩
      have ht : f t i = scalar (x i) := by
        apply Units.ext
        change (f t i).val = algebraMap (L i) _ (x i)
        rw [Matrix.ext_iff_mulVec]
        intro w
        have H' := hf t (e.symm (Pi.single i w)) i
        rw [show t.val = s ^ n from rfl, he, LinearEquiv.apply_symm_apply, Pi.single_eq_same] at H'
        rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec, H']
      have hlim' : Tendsto (fun j => (b ^ n) ^ q j) atTop (𝓝 t) := by
        apply tendsto_subtype_rng.mpr
        exact (h.pow n).tendsto_part hp ha hpa hsa
      have hfc : Continuous f := f.continuous
      rw [← ht]
      simpa only [Function.comp_def, map_pow, Pi.pow_apply] using
        ((continuous_apply i).comp hfc).continuousAt.tendsto.comp hlim'
    obtain ⟨hΔn, hΔ⟩ := kpTorsionCoordinateWeyl_pair e g G x hreg hG hx hm hxm q
      (fun j => pow_pos hp _) hlim
    let w (i) : rootsOfUnity n F := if he : Even n then kpSignRootOfUnity he (kpFactorSign (G i) (S i))
      else 1
    have hw : kpTwistedStarCoefficient hn H c g = ∏ i, w i := by
      rw [kpTwistedStarCoefficient, correction_integral hnp hζ H hH c hgK, one_mul]
      by_cases hev : Even n
      · have hsg := hsign F (r + 1) n hev hnp hζ g hgK hreg ι L d hd x e G S U hx hG hj hpower
        simp only [w, dite_eq_left hev, hsg, map_prod]
      · simp [w, hev]
    refine ⟨fun i => (Δ (G i ^ n) : ℂ) * (↑(ε (w i))⁻¹ : ℂ), fun i => (Δ (G i) : ℂ), 1,
      ?_, ?_, fun i => ?_⟩
    · rw [hΔn, hw, one_mul, Finset.prod_mul_distrib, Complex.ofReal_prod, map_prod,
        ← Finset.prod_inv_distrib, Units.coe_prod]
    · rw [hΔ, one_mul, Complex.ofReal_prod]
    · have hr : IsRegularSemisimple (G i ^ n) := by
        apply regularSemisimple_scalarCoordinate e (g ^ n) (fun j => f ⟨g, hg⟩ j ^ n) _ hreg i
        intro v j
        simpa only [Subgroup.coe_pow, map_pow, Pi.pow_apply] using hf (⟨g, hg⟩ ^ n) v j
      have hnL : n.Coprime (residueChar (L i)) := (hres i).symm ▸ hnp
      have hm0 : m ≠ 0 := fun h => by rw [h, Nat.cast_zero, map_zero] at hm; exact zero_ne_one hm
      have hv : valuation (L i) (x i : L i) = 1 := by
        apply (pow_eq_one_iff_of_nonneg zero_le hm0).mp
        rw [← map_pow, ← Units.val_pow_eq_pow_val, hxm, Units.val_one, map_one]
      exact tame_local_factor hζ (hζL i) hk hinj hnL (hp' (L i) n hnL (hζL i)) (hd i)
        (G i) (S i) (U i) (x i) (hj i) ((hJ s').mp hsK i) ((hJ ⟨u, hu⟩).mp huK i) hr (hpower i) hv

end Langlands.KazhdanPatterson
