import Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerUnitIdentity
import Langlands.Representation.AffineGeneric.Subgroup
import Langlands.BaseChange.CyclicInductionIwahoriContraction

/-! # Tame power extraction in the pro-unipotent Iwahori radical -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric LevelZero ValuativeRel _root_.Matrix CharZeroLocalField Filter
open scoped _root_.Topology
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
open private matrix_power_apply_eq_zero_of_gap from Langlands.BaseChange.CyclicInductionIwahoriContraction
open private pow_totient_mul_eq tendsto_totient_mul_atTop from Langlands.Covering.KazhdanPatterson.KPIntegralJordanDecomposition

section Group
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  {n p : ℕ}

omit [T2Space G] in
private theorem tame_limit (hn : 0 < n) (hp : 0 < p) (hcp : p.Coprime n)
    {x : G} (hx : Tendsto (fun j : ℕ => x ^ (p ^ j)) atTop (𝓝 1)) :
    ∃ k : ℕ → ℕ, (∀ j, p ^ (n.totient * j) = 1 + n * k j) ∧
      Tendsto (fun j => ((x ^ n) ^ (k j))⁻¹) atTop (𝓝 x) := by
  choose k hk using pow_totient_mul_eq hp hcp
  refine ⟨k, hk, ?_⟩
  have ht := (hx.comp (tendsto_totient_mul_atTop hn)).inv.mul_const x
  rw [inv_one, one_mul] at ht
  refine ht.congr fun j => ?_
  simp only [Function.comp_apply, hk, pow_add, pow_one, pow_mul, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel, mul_one]

private theorem tame_bijOn (J : Subgroup G) (hJ : IsCompact (J : Set G))
    (hn : 0 < n) (hp : 0 < p) (hcp : p.Coprime n)
    (ht : ∀ x ∈ J, Tendsto (fun j : ℕ => x ^ (p ^ j)) atTop (𝓝 1)) :
    Set.BijOn (fun x => x ^ n) (J : Set G) (J : Set G) := by
  refine ⟨fun x hx => J.pow_mem hx n, ?_, ?_⟩
  · intro x hx y hy h
    obtain ⟨k,hk,tx⟩ := tame_limit hn hp hcp (ht x hx)
    obtain ⟨l,hl,ty⟩ := tame_limit hn hp hcp (ht y hy)
    have he : k = l := funext fun j => Nat.eq_of_mul_eq_mul_left hn
      (Nat.add_left_cancel ((hk j).symm.trans (hl j)))
    change x ^ n = y ^ n at h
    rw [h, he] at tx
    exact tendsto_nhds_unique tx ty
  · intro x hx
    obtain ⟨k,_,tx⟩ := tame_limit hn hp hcp (ht x hx)
    have hc : IsClosed ((fun y : G => y ^ n) '' (J : Set G)) :=
      (hJ.image (continuous_id.pow n)).isClosed
    refine hc.mem_of_tendsto tx (Eventually.of_forall fun j => ?_)
    refine ⟨(x ^ k j)⁻¹, J.inv_mem (J.pow_mem hx _), ?_⟩
    dsimp only
    rw [inv_pow, ← pow_mul, Nat.mul_comm, pow_mul]
end Group

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}

theorem kpAffine_tendsto {g : GeneralLinear (m+1) F} (hg : g ∈ iwahoriRadical m) :
    Tendsto (fun j : ℕ => g ^ (residueChar F ^ j)) atTop (𝓝 1) := by
  let p := residueChar F
  let O := integers F
  let : CharP (Residue F) p := ringChar.charP _
  let : CharP (Matrix (Fin (m+1)) (Fin (m+1)) (Residue F)) p :=
    charP_of_injective_algebraMap (algebraMap (Residue F)
      (Matrix (Fin (m+1)) (Fin (m+1)) (Residue F))).injective p
  obtain ⟨y,hy⟩ := iwahoriRadical_le_maximalCompact hg
  let A := (GeneralLinearGroup.map (IsLocalRing.residue O) y).val - 1
  have ha : ∀ i j, j ≤ i → A i j = 0 := by
    intro i j hji
    have hv := ((mem_iwahoriRadical_iff.mp hg).1 i j).2 hji
    rw [← hy] at hv
    have he : resOf (((GeneralLinearGroup.map (Subring.subtype O) y).val - 1) i j) = 0 :=
      resOf_of_lt_one hv
    have eq : ((GeneralLinearGroup.map (Subring.subtype O) y).val - 1) i j =
        (((y.val - 1) i j : O) : F) := by
      change (O.subtype.mapMatrix y.val - 1) i j = O.subtype.mapMatrix (y.val - 1) i j
      rw [map_sub, map_one]
    rw [eq, resOf_coe] at he
    change ((IsLocalRing.residue O).mapMatrix y.val - 1) i j = 0
    rw [← map_one (IsLocalRing.residue O).mapMatrix, ← map_sub]
    exact he
  have hz : A ^ (m+1) = 0 := by
    ext i j
    exact matrix_power_apply_eq_zero_of_gap A ha _ i j (by have := j.isLt; omega)
  have hp : A ^ (p ^ (m+1)) = 0 :=
    pow_eq_zero_of_le (Nat.lt_pow_self (residueChar_prime F).one_lt).le hz
  have hred : GeneralLinearGroup.map (IsLocalRing.residue O) (y ^ (p ^ (m+1))) = 1 := by
    rw [map_pow]
    apply Units.ext
    change (GeneralLinearGroup.map (IsLocalRing.residue O) y).val ^ (p ^ (m+1)) = 1
    apply sub_eq_zero.mp
    simpa only [A, sub_pow_char_pow_of_commute p (m+1) (Commute.one_right (GeneralLinearGroup.map (IsLocalRing.residue O) y).val), one_pow] using hp
  have ht := tendsto_residueChar_powers_of_reduction_eq_one _ hred
  rw [map_pow, hy] at ht
  apply (tendsto_add_atTop_iff_nat (f := fun j : ℕ => g ^ (p ^ j)) (m+1)).1
  refine ht.congr fun j => ?_
  change (g ^ (p ^ (m+1))) ^ (p ^ j) = g ^ (p ^ (j + (m+1)))
  rw [← pow_mul, pow_add p j (m+1), Nat.mul_comm]

private theorem coprime_of_residue (hn : (n : Residue F) ≠ 0) :
    (residueChar F).Coprime n :=
  (residueChar_prime F).coprime_iff_not_dvd.mpr fun hd => hn ((ringChar.spec (Residue F) n).mpr hd)

theorem kpAffine_coprime (hn : (n : Residue F) ≠ 0)
    {g : GeneralLinear (m+1) F} (hg : g ∈ iwahoriRadical m) : HasCoprimePowersTendingToOne n g :=
  ⟨_, (residueChar_prime F).pos, (coprime_of_residue hn).symm, kpAffine_tendsto hg⟩

/-- Raising to a tame power is a bijection of the Iwahori radical. -/
def KPAffineTamePowerStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ}, (n : Residue F) ≠ 0 → ∀ m : ℕ,
    Set.BijOn (fun x : GeneralLinear (m+1) F => x ^ n) (iwahoriRadical (F := F) m : Set (GeneralLinear (m+1) F))
      (iwahoriRadical (F := F) m : Set (GeneralLinear (m+1) F))

theorem kpAffineTamePower : KPAffineTamePowerStatement := by
  intro F _ _ _ _ n hn m
  have hn' : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact hn Nat.cast_zero)
  exact tame_bijOn _ isCompact_iwahoriRadical hn' (residueChar_prime F).pos (coprime_of_residue hn)
    (fun _ hg => kpAffine_tendsto hg)

end Langlands.KazhdanPatterson
