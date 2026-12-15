import Langlands.Covering.KazhdanPatterson.KPIrreducibleHilbertWeight

/-! # The common field degree and determinant character for a scalar power -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Polynomial _root_.Matrix ValuativeRel KTheory CharZeroLocalField
open ClassFieldTheory.Local ClassFieldTheory.Local.KummerNorm LocalClassField

variable {F L : Type*} [Field F] [Field L] {d n : ℕ} [NeZero n]

/-- Every irreducible factor of the binomial generates the same radical field. -/
theorem kpScalarPowerFactor (hζL : (primitiveRoots n L).Nonempty) (x : Lˣ)
    {p : L[X]} (hp : Irreducible p) (hd : p ∣ X ^ n - C (x : L)) :
    let : Fact (Irreducible p) := ⟨hp⟩
    Nonempty (radicalField L n (x : L) ≃ₐ[L] AdjoinRoot p) ∧
      p.natDegree = Module.finrank L (radicalField L n (x : L)) := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let E := AdjoinRoot p
  let α := AdjoinRoot.root p
  let P := X ^ n - C (x : L)
  have he : aeval α P = 0 := by
    obtain ⟨q, hq⟩ := hd
    rw [show P = p * q from hq, map_mul, show aeval α p = 0 from
      (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self, zero_mul]
  let : IsSplittingField L E P := by
    constructor
    · have h : α ^ n = algebraMap L E x := by
        simpa only [P, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using he
      rw [show P = X ^ n - C (x : L) from rfl, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
      exact X_pow_sub_C_splits_of_isPrimitiveRoot
        (((mem_primitiveRoots (NeZero.pos n)).mp hζL.choose_spec).map_of_injective
          (algebraMap L E).injective) h
    · apply top_unique
      rw [← AdjoinRoot.adjoinRoot_eq_top]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
        (mem_rootSet.mpr ⟨X_pow_sub_C_ne_zero (NeZero.pos n) _, he⟩))
  let R := radicalField L n (x : L)
  let e : R ≃ₐ[L] E := (IsSplittingField.algEquiv R P).trans (IsSplittingField.algEquiv E P).symm
  exact ⟨⟨e⟩, (e.toLinearEquiv.finrank_eq.trans (by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hp.ne_zero), AdjoinRoot.powerBasis_dim])).symm⟩

omit [NeZero n] in
private theorem degree_dvd_of_factors {m : ℕ} (p : L[X])
    (h : ∀ q : L[X], Irreducible q → q ∣ p → m ∣ q.natDegree) : m ∣ p.natDegree := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ p hp => rw [natDegree_eq_zero_of_isUnit hp]; exact dvd_zero _
  | h₃ a p ha hp ih =>
    rw [natDegree_mul hp.ne_zero ha]
    exact dvd_add (h p hp.irreducible (dvd_mul_right _ _))
      (ih fun q hq hqa => h q hq (hqa.trans (dvd_mul_left _ _)))

/-- For a matrix with scalar power, the radical degree divides the rank, counting
all multiplicities even when the characteristic polynomial is not squarefree. -/
theorem kpScalarPowerFactorRank (hζL : (primitiveRoots n L).Nonempty)
    (s : GeneralLinear d L) (x : Lˣ) (hs : s.val ^ n = algebraMap L _ x) :
    let m := Module.finrank L (radicalField L n (x : L))
    m ∣ d ∧ ∀ p : L[X], Irreducible p → p ∣ s.val.charpoly →
      p ∣ X ^ n - C (x : L) ∧ p.natDegree = m := by
  have hzero : aeval s.val (X ^ n - C (x : L)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hs, sub_self]
  have hdiv := BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero s.val _ hzero
  have hfac (p : L[X]) (hp : Irreducible p) (hd : p ∣ s.val.charpoly) :=
    hp.prime.dvd_of_dvd_pow (hd.trans hdiv)
  refine ⟨?_, fun p hp hd => ⟨hfac p hp hd, (kpScalarPowerFactor hζL x hp (hfac p hp hd)).2⟩⟩
  have h := degree_dvd_of_factors (m := Module.finrank L (radicalField L n (x : L)))
    s.val.charpoly fun p hp hd => dvd_of_eq (kpScalarPowerFactor hζL x hp (hfac p hp hd)).2.symm
  rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h

universe w
set_option maxHeartbeats 800000 in
private theorem kp_norm_index (K E : Type w) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] [Field E] [Algebra K E]
    [FiniteDimensional K E] [IsAbelianGalois K E] :
    (Langlands.LocalClassField.normSubgroup K E).index = Module.finrank K E := by
  have h : ∀ (D : Type w) [Field D] [Algebra K D] [FiniteDimensional K D] [IsAbelianGalois K D],
      (Langlands.LocalClassField.normSubgroup K D).index = Module.finrank K D :=
    @ClassFieldTheory.Local.normSubgroup_index_eq_finrank _ _ (padicField K)
  exact h E

/-- The order and unit restriction of the inverse complex Hilbert weight. -/
def KPTameHilbertWeight {F L : Type*} [Field F] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hζL : (primitiveRoots n L).Nonempty)
    (k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
    (k = 1 ∨ k = -1) → Function.Injective ε → valuation L (n : L) = 1 →
    ∀ x : Lˣ, valuation L (x : L) = 1 →
    let χ := (ε.comp (kpIntegralHilbertWeight hζ hζL k x))⁻¹
    χ.ker = normSubgroup L (radicalField L n (x : L)) ∧
    χ.ker.index = Module.finrank L (radicalField L n (x : L)) ∧
    ∀ y : Lˣ, valuation L (y : L) = 1 → χ y = 1

set_option maxHeartbeats 800000 in
/-- For a unit scalar, the determinant character is unramified with kernel index
exactly the radical degree, including repeated or distinct irreducible blocks. -/
theorem kpTameHilbertWeight [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L]
    (hζ : (primitiveRoots n F).Nonempty) (hζL : (primitiveRoots n L).Nonempty)
    (k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) : KPTameHilbertWeight hζ hζL k ε := by
  intro hk hε hn x hx χ
  have hker : χ.ker = (kpIntegralHilbertWeight hζ hζL k x).ker := by
    ext y
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    simp only [χ, MonoidHom.inv_apply, MonoidHom.comp_apply, inv_eq_one, map_eq_one_iff ε hε]
  have hnorm := hker.trans (kpIntegralHilbertWeight_ker hζ hζL k hk x)
  refine ⟨hnorm, ?_, ?_⟩
  · rw [hnorm]
    let R := radicalField L n (x : L)
    let : IsAbelianGalois L R := isAbelianGalois_radicalField hζL x
    exact kp_norm_index L R
  · intro y hy
    rw [← MonoidHom.mem_ker, hker, MonoidHom.mem_ker]
    simp only [kpIntegralHilbertWeight, MonoidHom.inv_apply, MonoidHom.comp_apply,
      MonoidHom.zpow_apply, hilbertNormResiduePairing_apply,
      hilbertNormResidue_eq_one_of_valuation_eq_one hn hζL hx hy, _root_.one_zpow, map_one, inv_one]

end Langlands.KazhdanPatterson
