import Langlands.Covering.KazhdanPatterson.KPTorsionCoordinateSign
import Langlands.Covering.KazhdanPatterson.KPTameUnitReduction
import Langlands.Covering.KazhdanPatterson.KPSplitTorsionStarSign

/-! # Tame factorization of the star sign in arbitrary rank -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open Filter ValuativeRel _root_.Matrix _root_.Polynomial BaseChange
open LocalField CharZeroLocalField JacquetLanglands
open scoped _root_.Topology
open private factor_residueChar from Langlands.Covering.KazhdanPatterson.KPTameUnitReduction
open private valuation_two_eq_one_of_even from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]

omit [NeZero n] [CharZero F] in
private theorem two_unit (he : Even n) (hp : n.Coprime (residueChar F)) :
    valuation F (2 : F) = 1 :=
  valuation_two_eq_one_of_even he (valuation_natCast_eq_one F
    ((residueChar_prime F).coprime_iff_not_dvd.mp hp.symm))

omit [NeZero n] in
private theorem sign_eq_factor (hd : 0 < r) (he : Even n) (hp : n.Coprime (residueChar F))
    (g s u : GeneralLinear r F) (x : Fˣ) (hj : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hs : s.val ^ n = algebraMap F _ x) (hg : IsRegularSemisimple (g ^ n)) :
    kpStarSign g = kpFactorSign g s := by
  cases r with
  | zero => omega
  | succ r =>
    rw [kpFactorSign]
    split
    · exact kpSplitTorsionStarSign he hp (two_unit he hp) g s u x hj ‹_› hs hg
    · rfl

/-- The factor sign identity for all ranks in even degree prime to the residue characteristic. -/
def KPTameFactorStarSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (r n : ℕ) [NeZero n] : Prop :=
  Even n → n.Coprime (residueChar F) → KPFactorStarSign F r n

set_option maxHeartbeats 800000 in
theorem kpTameFactorStarSign : KPTameFactorStarSign F r n := by
  intro he hp g _ hr ι _ L _ _ _ _ _ _ _ _ d hd x e G S U hx hG hj hs
  have hj' (i) : IsTopologicalJordanDecomposition (residueChar F) (G i ^ n) (scalar (x i)) (U i ^ n) := by
    rw [← factor_residueChar F (L i), ← show S i ^ n = scalar (x i) from
      Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hs i)]
    exact (hj i).pow n
  choose a ha hpa hsa using fun i => (hj' i).2.2.1
  let m := ∏ i, a i
  have hm : 0 < m := Finset.prod_pos fun i _ => ha i
  have hpm : (residueChar F).Coprime m := Nat.Coprime.prod_right fun i _ => hpa i
  have hs' (i) : (scalar (x i) : GeneralLinear (d i) (L i)) ^ m = 1 := by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    rw [show m = a i * k from hk, pow_mul, hsa, one_pow]
  have hxm (i) : x i ^ m = 1 := by
    have h := hs' i
    rw [← map_pow] at h
    let j : Fin (d i) := ⟨0, hd i⟩
    apply Units.ext
    have hentry := congrArg (fun A : GeneralLinear (d i) (L i) => A.val j j) h
    simpa [-map_pow, GeneralLinear.scalar, Matrix.scalar_apply] using hentry
  have hv := valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hpm)
  have hpos := (residueChar_prime F).pos
  let q (j : ℕ) := n * residueChar F ^ (m.totient * j)
  have hlim (i) : Tendsto (fun j => G i ^ q j) atTop (𝓝 (scalar (x i))) := by
    simpa only [q, pow_mul] using (hj' i).tendsto_part hpos hm hpm (hs' i)
  rw [BlockStar.torsionCoordinateSign (r := r) he (two_unit he hp) ι L d e g G x hr hG hx m hv hxm
    q (fun _ => Nat.mul_pos (NeZero.pos n) (pow_pos hpos _)) (fun _ => he.mul_right _) hlim]
  have hG' (k : ℕ) (v) (i) : e ((g ^ k).val *ᵥ v) i = (G i ^ k).val *ᵥ e v i := by
    induction k generalizing v with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Units.val_mul, ← mulVec_mulVec, ih, hG, pow_succ,
        Units.val_mul, ← mulVec_mulVec]
  refine Finset.prod_congr rfl fun i _ => sign_eq_factor (hd i) he ?_ (G i) (S i) (U i) (x i)
    (hj i) (hs i) (regularSemisimple_scalarCoordinate e (g ^ n) (fun j => G j ^ n) (hG' n) hr i)
  rwa [factor_residueChar F (L i)]

/-- Only the nonsplit weighted comparison remains as a hypothesis. -/
theorem kpUnitHeckeUnrestricted_of_nonsplit
    (h : ∀ (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [CharZero L] (n : ℕ) [NeZero n],
      n.Coprime (residueChar L) → (primitiveRoots n L).Nonempty → KPTameNonsplitUnit L n) :
    KPUnitHeckeUnrestrictedStatement := by
  apply kpTameUnitReduction _ h
  intro K _ _ _ _ _ d m _ he hp _
  exact kpTameFactorStarSign he hp

end Langlands.KazhdanPatterson
