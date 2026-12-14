import Langlands.Covering.KazhdanPatterson.KPIntegralCentralizerHilbertWeight
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.Covering.KazhdanPatterson.KPScalarPowerRank
import Langlands.ClassFieldTheory.Local.NormExistenceFiniteSupport
import Langlands.LocalField.CharZeroPadicRealization

/-! # The determinant weight of an irreducible scalar power -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.Polynomial _root_.Matrix ValuativeRel KTheory CharZeroLocalField
open ClassFieldTheory.Local ClassFieldTheory.Local.KummerNorm LocalClassField

variable {F L : Type*} [Field F] [Field L] {d n : ℕ} [NeZero n]

/-- If a matrix with irreducible characteristic polynomial has scalar `n`th power,
its characteristic field splits the full binomial, provided the base contains the roots of unity. -/
theorem kpIrreducibleScalarPower_splittingField (hζL : (primitiveRoots n L).Nonempty)
    (s : GeneralLinear d L) (x : Lˣ) (hs : s.val ^ n = algebraMap L _ x)
    (hir : Irreducible s.val.charpoly) :
    let : Fact (Irreducible s.val.charpoly) := ⟨hir⟩
    IsSplittingField L (AdjoinRoot s.val.charpoly) (X ^ n - C (x : L)) := by
  let : Fact (Irreducible s.val.charpoly) := ⟨hir⟩
  let E := AdjoinRoot s.val.charpoly
  let α := AdjoinRoot.root s.val.charpoly
  have hzero : aeval s.val (X ^ n - C (x : L)) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hs, sub_self]
  have hdvd := hir.prime.dvd_of_dvd_pow
    (BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero s.val _ hzero)
  have he : aeval α (X ^ n - C (x : L)) = 0 := by
    obtain ⟨P, hP⟩ := hdvd
    rw [hP, map_mul, show aeval α s.val.charpoly = 0 from
      (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self, zero_mul]
  constructor
  · have hp : α ^ n = algebraMap L E x := by
      simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using he
    rw [Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      (((mem_primitiveRoots (NeZero.pos n)).mp hζL.choose_spec).map_of_injective
        (algebraMap L E).injective) hp
  · apply top_unique
    rw [← AdjoinRoot.adjoinRoot_eq_top]
    exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr
      (mem_rootSet.mpr ⟨X_pow_sub_C_ne_zero (NeZero.pos n) _, he⟩))

/-- The degree of the radical field is exactly the matrix rank. -/
theorem kpIrreducibleScalarPower_finrank (hζL : (primitiveRoots n L).Nonempty)
    (s : GeneralLinear d L) (x : Lˣ) (hs : s.val ^ n = algebraMap L _ x)
    (hir : Irreducible s.val.charpoly) :
    Module.finrank L (radicalField L n (x : L)) = d := by
  let : Fact (Irreducible s.val.charpoly) := ⟨hir⟩
  let E := AdjoinRoot s.val.charpoly
  let p := X ^ n - C (x : L)
  let : IsSplittingField L E p := kpIrreducibleScalarPower_splittingField hζL s x hs hir
  let R := radicalField L n (x : L)
  let e : R ≃ₐ[L] E := (IsSplittingField.algEquiv R p).trans (IsSplittingField.algEquiv E p).symm
  exact e.toLinearEquiv.finrank_eq.trans (by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hir.ne_zero), AdjoinRoot.powerBasis_dim,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])

/-- For either orientation and any faithful coefficient character, the determinant
weight in an irreducible scalar-power block is unramified of full order. -/
def KPIrreducibleHilbertWeight {F L : Type*} [Field F] [Field L] [ValuativeRel L]
    [TopologicalSpace L] [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L]
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hζL : (primitiveRoots n L).Nonempty)
    (k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) : Prop :=
  (k = 1 ∨ k = -1) → Function.Injective ε → valuation L (n : L) = 1 →
  ∀ (d : ℕ) (s : GeneralLinear d L) (x : Lˣ), valuation L (x : L) = 1 →
    s.val ^ n = algebraMap L _ x → Irreducible s.val.charpoly →
    let χ := (ε.comp (kpIntegralHilbertWeight hζ hζL k x))⁻¹
    χ.ker.index = d ∧ ∀ y : Lˣ, valuation L (y : L) = 1 → χ y = 1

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

set_option maxHeartbeats 800000 in
theorem kpIrreducibleHilbertWeight [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] [Algebra F L]
    (hζ : (primitiveRoots n F).Nonempty) (hζL : (primitiveRoots n L).Nonempty)
    (k : ℤ) (ε : rootsOfUnity n F →* ℂˣ) : KPIrreducibleHilbertWeight hζ hζL k ε := by
  intro hk hε hn d s x hx hs hir χ
  have hker : χ.ker = (kpIntegralHilbertWeight hζ hζL k x).ker := by
    ext y
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker]
    simp only [χ, MonoidHom.inv_apply, MonoidHom.comp_apply, inv_eq_one, map_eq_one_iff ε hε]
  constructor
  · rw [hker, kpIntegralHilbertWeight_ker hζ hζL k hk x]
    let R := radicalField L n (x : L)
    let : IsAbelianGalois L R := isAbelianGalois_radicalField hζL x
    exact (kp_norm_index L R).trans
      (kpIrreducibleScalarPower_finrank hζL s x hs hir)
  · intro y hy
    rw [← MonoidHom.mem_ker, hker, MonoidHom.mem_ker]
    simp only [kpIntegralHilbertWeight, MonoidHom.inv_apply, MonoidHom.comp_apply,
      MonoidHom.zpow_apply, hilbertNormResiduePairing_apply,
      hilbertNormResidue_eq_one_of_valuation_eq_one hn hζL hx hy, _root_.one_zpow, map_one, inv_one]

end Langlands.KazhdanPatterson
