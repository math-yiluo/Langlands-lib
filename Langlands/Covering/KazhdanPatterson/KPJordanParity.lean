import Langlands.Covering.KazhdanPatterson.KPSplitTorsionStarSign
import Langlands.Covering.KazhdanPatterson.KPSplitFactorRelativeUnit
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanCases
import Langlands.BaseChange.TwistedVanDijk.Groups

/-! # Parity in the topological Jordan decomposition -/

noncomputable section
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open GeneralLinearGroup (integralSubgroup)
open Filter ValuativeRel BaseChange LocalField CharZeroLocalField JacquetLanglands
open scoped _root_.Topology
open private sign_scalar_unit from Langlands.Covering.KazhdanPatterson.KPSplitTorsionStarSign

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

/-- The topologically unipotent part is a square in the centralizer in odd residue characteristic. -/
theorem jordan_square {g s u : GeneralLinear r F}
    (hj : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hu : u ∈ integralSubgroup (Fin r) (valuation F).integer)
    (hp : Nat.Coprime 2 (residueChar F)) : ∃ v : GeneralLinear r F, Commute v g ∧ v ^ 2 = u := by
  let S := (↑(TwistedVanDijk.integralGL F r) : Set (GeneralLinear r F)) ∩ {v | Commute v g}
  have hs : IsCompact S := (TwistedVanDijk.isCompact_integralGL r).inter_right
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
  have hcl := (hs.image (show Continuous fun v : GeneralLinear r F => v ^ 2 from
    continuous_id.pow 2)).isClosed
  have hlim : Tendsto (fun j : ℕ => u ^ (residueChar F ^ j) * u) atTop (𝓝 u) := by
    simpa only [one_mul] using hj.2.2.2.mul_const u
  have hc : Commute u g := by rw [hj.1]; exact hj.2.1.symm.mul_right (Commute.refl _)
  have hmem : u ∈ (fun v => v ^ 2) '' S := by
    apply hcl.mem_of_tendsto hlim
    refine Eventually.of_forall fun j => ?_
    obtain ⟨k,hk⟩ := (show Odd (residueChar F ^ j) from (Nat.coprime_two_left.mp hp).pow)
    refine ⟨u ^ (k+1), ⟨Subgroup.pow_mem _ hu _, hc.pow_left _⟩, ?_⟩
    dsimp only
    rw [← pow_mul, hk, ← pow_succ, show (k+1)*2 = 2*k+1+1 by omega]
  obtain ⟨v,hv,h⟩ := hmem
  exact ⟨v,hv.2,h⟩

private theorem odd_scalar_part {s u : GeneralLinear r F} (hc : Commute s u)
    {e m : ℕ} (he : Odd e) (hm : 0 < m) (hs : s ^ m = 1)
    (hp : (residueChar F).Coprime m) (a : Fˣ) (ha : s ^ e = scalar a) :
    ∃ (z : Fˣ) (w : GeneralLinear r F) (q : ℕ), (∃ k : ℤ, z = a ^ k) ∧
      s = scalar z * w ∧ Commute w u ∧ 0 < q ∧ (residueChar F).Coprime q ∧ Odd q ∧ w ^ q = 1 := by
  obtain ⟨k,q,hq,hkm⟩ := Nat.exists_eq_two_pow_mul_odd hm.ne'
  have hbez := Nat.gcd_eq_gcd_ab e (2 ^ k)
  rw [(he.coprime_two_right.pow_right k).gcd_eq_one, Nat.cast_one] at hbez
  refine ⟨a ^ e.gcdA (2 ^ k), (s ^ (2 ^ k : ℕ)) ^ e.gcdB (2 ^ k), q, ⟨_,rfl⟩, ?_,
    (hc.pow_left _).zpow_left _, Nat.pos_of_ne_zero (by rintro rfl; simp [hkm] at hm),
    hp.of_dvd_right (hkm.symm ▸ dvd_mul_left q (2^k)), hq, ?_⟩
  · rw [map_zpow, ← ha, ← zpow_natCast (a := s) e, ← zpow_natCast (a := s) (2 ^ k),
      ← zpow_mul, ← zpow_mul, ← zpow_add, ← hbez, zpow_one]
  · rw [← zpow_natCast _ q, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← pow_mul, ← hkm, hs, one_zpow]

/-- The sign is trivial if an odd power of the semisimple part is scalar. -/
def KPJordanOddScalarSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) : Prop :=
  Even n → Nat.Coprime 2 (residueChar F) → valuation F (2 : F) = 1 →
  ∀ g s u : GeneralLinear r F, IsTopologicalJordanDecomposition (residueChar F) g s u →
    valuation F (determinant g : F) = 1 → IsRegularSemisimple (g ^ n) →
    ∀ (a : Fˣ) (e : ℕ), valuation F (a : F) = 1 → Odd e → s ^ e = scalar a → kpStarSign g = 1

theorem kpJordanOddScalarSign [CharZero F] : KPJordanOddScalarSign F (r+1) n := by
  intro hn hp h₂ g s u hj hg hr a e va he ha
  obtain ⟨m,hm,hpm,hsm⟩ := hj.2.2.1
  obtain ⟨z,w,q,⟨k,rfl⟩,hs,hc,hq,hpq,ho,hw⟩ := odd_scalar_part hj.2.1 he hm hsm hpm a ha
  have hj' : IsTopologicalJordanDecomposition (residueChar F) (w * u) w u :=
    ⟨rfl,hc,⟨q,hq,hpq,hw⟩,hj.2.2.2⟩
  have ht := hj'.hasCoprimePowersTendingToOne hp
    (ho.coprime_two_left.of_dvd_right (orderOf_dvd_of_pow_eq_one hw))
  let b := (a ^ k)⁻¹
  have heq : scalar b * g = w * u := by rw [hj.1,hs,← mul_assoc, show b = (a ^ k)⁻¹ from rfl,
    map_inv, inv_mul_cancel_left]
  have vh : valuation F (b : F) = 1 := by simp [b,va]
  have hreg : IsRegularSemisimple ((scalar b * g) ^ 2) := by
    obtain ⟨j,hj⟩ := hn.two_dvd
    apply kp_regular_of_power (n := j)
    rw [← pow_mul, ← hj, (show Commute (scalar b) g from Matrix.GeneralLinearGroup.scalar_commute b g).mul_pow, ← map_pow]
    exact isRegularSemisimple_scalar_mul hr _
  rw [← sign_scalar_unit g b vh hg h₂ hn hr]
  exact kpStarSign_eq_one_of_tendsto_coprime _ h₂ (even_two) (heq.symm ▸ ht) hreg

end Langlands.KazhdanPatterson
