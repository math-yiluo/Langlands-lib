import Langlands.Covering.KazhdanPatterson.KPTorsionCoordinateWeyl
import Langlands.Covering.KazhdanPatterson.KPIntegralFactorJordan
import Langlands.Covering.KazhdanPatterson.KPIntegralFactorComparisons

/-! # Reduction of the factor comparisons to prime rank and a sign in ranks at most three -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open GeneralLinearGroup (integralSubgroup)
open Filter ValuativeRel KTheory _root_.Matrix _root_.Polynomial BaseChange
open LocalField LocalClassField ClassFieldTheory.Local CharZeroLocalField
open JacquetLanglands
open scoped _root_.Topology

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space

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

omit [NeZero n] in
private theorem small_rank_of_even
    (hc : n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id))
    (he : Even n) : r ≤ 3 := by
  by_contra hr
  refine Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (even_iff_two_dvd.mp he)
    ((by decide : 2 ∣ 4).trans ?_) hc
  exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by decide, by decide⟩)

open Classical in
/-- The factor sign retained on a nonsplit torsion block. -/
def kpFactorSign {L : Type} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] {d : ℕ} (g s : GeneralLinear d L) : ℤˣ :=
  if s.val.charpoly.Splits then 1 else kpStarSign g

/-- The sign identity for decompositions by the scalar factors of the torsion power. -/
def KPFactorStarSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) : Prop :=
  ∀ g ∈ integralSubgroup (Fin r) (FML.ringOfIntegers F), IsRegularSemisimple (g ^ n) →
    ∀ (ι : Type) [Fintype ι] (L : ι → Type) [∀ i, Field (L i)]
      [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)] [∀ i, CharZero (L i)]
      [∀ i, TopologicalSpace (L i)] [∀ i, ValuativeRel (L i)]
      [∀ i, IsNonarchimedeanLocalField (L i)]
      [∀ i, (valuation F).HasExtension (valuation (L i))]
      (d : ι → ℕ), (∀ i, 0 < d i) → ∀ (x : ∀ i, (L i)ˣ)
      (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
      (G S U : ∀ i, GeneralLinear (d i) (L i)),
      Function.Surjective (aeval (fun i => (x i : L i)) : F[X] →ₐ[F] (∀ i, L i)) →
      (∀ v i, e (g.val *ᵥ v) i = (G i).val *ᵥ e v i) →
      (∀ i, IsTopologicalJordanDecomposition (residueChar (L i)) (G i) (S i) (U i)) →
      (∀ i, (S i).val ^ n = algebraMap (L i) _ (x i)) →
      kpStarSign g = ∏ i, kpFactorSign (G i) (S i)

local notation "Δ" => kpWeylDiscriminantFactor

/-- Normalized weighted comparison at a prime rank for the unique possible exceptional block. -/
def KPPrimeFactorUnit (r : ℕ) {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
    (k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
  ∀ (L : Type) [Field L] [Algebra F L] [FiniteDimensional F L] [CharZero L]
    [TopologicalSpace L] [ValuativeRel L] [IsNonarchimedeanLocalField L]
    [(valuation F).HasExtension (valuation L)], Module.finrank F L = 1 →
    ∀ (d : ℕ), d.Prime → d ∣ n → d ≤ r → r < 2 * d → ∀ (hζL : (primitiveRoots n L).Nonempty)
    (g s u : GeneralLinear d L) (x : Lˣ),
    IsTopologicalJordanDecomposition (residueChar L) g s u →
    s ∈ integralSubgroup (Fin d) (valuation L).integer →
    u ∈ integralSubgroup (Fin d) (valuation L).integer →
    IsRegularSemisimple (g ^ n) → s.val ^ n = algebraMap L _ x → Irreducible s.val.charpoly →
    RelativeUnitComparison (integralSubgroup (Fin d) (valuation L).integer) g u
      (ε.comp ((kpIntegralHilbertWeight hζ hζL k x).comp (determinant (n := d))))⁻¹
      ((Δ (g ^ n) : ℂ) * (↑(ε (if he : Even n then kpSignRootOfUnity he (kpStarSign g)
        else 1))⁻¹ : ℂ)) (Δ g)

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

/-- The factorwise reduction for the unit comparison. In even degree the numerical
hypothesis forces rank at most three. In odd degree there is no sign hypothesis to check. -/
def KPIntegralFactorAssembly {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ) {n : ℕ} [NeZero n]
    (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
  n.Coprime (((Finset.range (r + 1 + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id) →
  n.Coprime (residueChar F) →
  (H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹) →
  (Even n → r + 1 ≤ 3 → KPFactorStarSign F (r + 1) n) →
  KPPrimeFactorUnit (r + 1) hζ k ε → KPIntegralFactorComparisons (r := r) hn hζ H c k ε

set_option maxHeartbeats 1600000 in
theorem kpIntegralFactorAssembly [CharZero F] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) :
    KPIntegralFactorAssembly r hn hζ H c k ε := by
  classical
  intro hc hnp hH hsign hprime g hgK s u h _ hreg hg hu m hm _ ι _ L _ _ _ _ _ _ _ d hd x hζL
    e f hx hxm he _ hf hJ
  let : ∀ i, CharZero (L i) := fun i => charZero_of_injective_algebraMap (algebraMap F (L i)).injective
  let G := f ⟨g, hg⟩
  let U := f ⟨u, hu⟩
  obtain ⟨_, S, hS⟩ := kpIntegralFactorJordan hc hn hζ k hgK h hreg hg hu hd x hζL e f he hf hJ
  have hp := (residueChar_prime F).pos
  have hres (i) := factor_residueChar F (L i)
  have hj (i) : IsTopologicalJordanDecomposition (residueChar (L i)) (G i) (S i) (U i) := by
    rw [hres]; exact (hS i).1
  have hpower (i) := (hS i).2.2.2.2.1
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
    · have hsg := hsign hev (small_rank_of_even hc hev) g hgK hreg ι L d hd x e G S U hx hG hj hpower
      simp only [w, dite_eq_left hev, hsg, map_prod]
    · simp [w, hev]
  refine ⟨fun i => (Δ (G i ^ n) : ℂ) * (↑(ε (w i))⁻¹ : ℂ), fun i => (Δ (G i) : ℂ), 1,
    ?_, ?_, fun i => ?_⟩
  · rw [hΔn, hw, one_mul, Finset.prod_mul_distrib, Complex.ofReal_prod, map_prod,
      ← Finset.prod_inv_distrib, Units.coe_prod]
  · rw [hΔ, one_mul, Complex.ofReal_prod]
  · dsimp only
    obtain ⟨_, hs, hu', hr, hsx, hcase⟩ := hS i
    rcases hcase with ⟨_, hsplit, hweight⟩ | ⟨hir, hdv, hpr, hlt, hdim⟩
    · have hwi : w i = 1 := by simp [w, kpFactorSign, hsplit]
      have hnL : n.Coprime (residueChar (L i)) := (hres i).symm ▸ hnp
      have habs : residueNormalizedAbsoluteValue (L i) (n : L i) = 1 := by
        have hv := valuation_natCast_eq_one (L i)
          ((residueChar_prime (L i)).coprime_iff_not_dvd.mp hnL.symm)
        rw [Jacquet.residueNormalizedAbsoluteValue_eq_of_valuation_eq
          (hv.trans (map_one (valuation (L i))).symm), map_one]
      have hχ : (ε.comp ((kpIntegralHilbertWeight hζ (hζL i) k (x i)).comp
          (determinant (n := d i))))⁻¹ = 1 := by
        ext b : 1
        simp [hweight]
      rw [hχ, hwi, map_one, inv_one, Units.val_one, mul_one]
      exact kpSplitFactorRelativeUnit (G i) (S i) (U i) (x i) (hj i) hs hsplit hsx hnL habs hr
    · have hns : ¬ (S i).val.charpoly.Splits := by
        intro hsp
        have hle := hsp.natDegree_le_one_of_irreducible hir
        rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at hle
        exact hpr.one_lt.not_ge hle
      have hdle : d i ≤ r + 1 := by
        have he' := e.finrank_eq
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype] at he'
        rw [he']
        refine le_trans ?_ (Finset.single_le_sum (f := fun j => Module.finrank F (Fin (d j) → L j))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        simp [Module.finrank_pi_fintype, hdim]
      have hw' : w i = if he : Even n then kpSignRootOfUnity he (kpStarSign (G i)) else 1 := by
        simp only [w, kpFactorSign, ite_eq_right hns]
      rw [hw']
      exact hprime (L i) hdim (d i) hpr hdv hdle hlt (hζL i) (G i) (S i) (U i) (x i)
        (hj i) hs hu' hr hsx hir

end Langlands.KazhdanPatterson
