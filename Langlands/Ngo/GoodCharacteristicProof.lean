import Langlands.Ngo.GoodCharacteristic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! # The order of the Weyl group in good characteristic -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo

open Polynomial Module

/-- A rational representation of a group of prime order is trivial in dimension less
than the degree of the corresponding cyclotomic polynomial. -/
private theorem end_eq_one_rat {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    {p : ℕ} (hp : p.Prime) (hdim : finrank ℚ V < p - 1) (f : Module.End ℚ V)
    (hf : f ^ p = 1) : f = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcop : IsCoprime (cyclotomic p ℚ) f.charpoly := by
    apply (cyclotomic.irreducible_rat hp.pos).coprime_iff_not_dvd.mpr
    intro h
    have hle := natDegree_le_of_dvd h f.charpoly_monic.ne_zero
    rw [natDegree_cyclotomic, Nat.totient_prime hp, f.charpoly_natDegree] at hle
    exact hdim.not_ge hle
  have hΦ : aeval f (cyclotomic p ℚ) * (f - 1) = 0 := by
    calc
      _ = aeval f (cyclotomic p ℚ * (X - 1)) := by simp
      _ = 0 := by rw [cyclotomic_prime_mul_X_sub_one]; simp [hf]
  obtain ⟨u, v, huv⟩ := hcop
  have hu := congrArg (aeval f) huv
  rw [map_add, map_mul, map_mul, f.aeval_self_charpoly, mul_zero, add_zero, map_one] at hu
  apply sub_eq_zero.mp
  calc
    f - 1 = (aeval f u * aeval f (cyclotomic p ℚ)) * (f - 1) := by rw [hu, one_mul]
    _ = 0 := by rw [mul_assoc, hΦ, mul_zero]

private theorem end_eq_one_int {M : Type*} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
    {p : ℕ} (hp : p.Prime) (hdim : finrank ℤ M < p - 1) (f : Module.End ℤ M)
    (hf : f ^ p = 1) : f = 1 := by
  apply LinearMap.baseChangeHom_injective ℤ M ℚ
  change f.baseChange ℚ = (1 : Module.End ℤ M).baseChange ℚ
  rw [LinearMap.baseChange_one]
  apply end_eq_one_rat hp
  · rwa [Module.finrank_baseChange]
  · rw [← LinearMap.baseChange_pow, hf, LinearMap.baseChange_one]

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootDatum ι X Y)

private theorem weyl_sub_mem (w : P.weylGroup) (x : X) : w • x - x ∈ P.rootSpan ℤ := by
  obtain ⟨g, hg⟩ := w
  change g • x - x ∈ P.rootSpan ℤ
  induction hg using RootPairing.weylGroup.induction generalizing x with
  | mem i =>
    change P.reflection i x - x ∈ P.rootSpan ℤ
    rw [P.reflection_apply, sub_right_comm, sub_self, zero_sub]
    exact (P.rootSpan ℤ).neg_mem ((P.rootSpan ℤ).smul_mem _ (P.rootSpanMem ℤ i).property)
  | one => simp
  | mul g h _ _ ihg ihh =>
    rw [mul_smul, ← sub_add_sub_cancel (g • h • x) (h • x) x]
    exact (P.rootSpan ℤ).add_mem (ihg _) (ihh _)

/-- Faithfulness on the roots also holds when the roots fail to span the whole lattice. -/
theorem weylGroupToPerm_injective [Finite ι] : Function.Injective P.weylGroupToPerm := by
  classical
  let := Fintype.ofFinite ι
  apply (injective_iff_map_eq_one P.weylGroupToPerm).mpr
  intro w hw
  apply Subtype.ext
  apply RootPairing.Equiv.weightHom_injective P
  ext x
  change w • x = x
  have hcor (i : ι) : P.coroot' i (w • x - x) = 0 := by
    have h : P.coroot' (P.weylGroupToPerm w i) (w • x) = P.coroot' i x :=
      w.val.coroot'_weightEquiv i x
    rw [hw] at h
    exact (map_sub _ _ _).trans (sub_eq_zero.mpr h)
  have hk : w • x - x ∈ LinearMap.ker P.RootForm := by
    rw [LinearMap.mem_ker]
    ext y
    simp only [P.rootForm_apply_apply, hcor, zero_mul, Finset.sum_const_zero, LinearMap.zero_apply]
  exact sub_eq_zero.mp (Submodule.disjoint_def.mp P.disjoint_rootSpan_ker_rootForm _
    (weyl_sub_mem P w x) hk)

/-- The Weyl group of a root datum with finitely many roots is finite. -/
theorem finite_weylGroup [Finite ι] : Finite P.weylGroup :=
  Finite.of_injective _ (weylGroupToPerm_injective P)

variable {P} (b : P.Base)

private theorem height_of_sum {s : Finset ι} (hs : s ⊆ b.support) {a : ι}
    (ha : P.root a = ∑ i ∈ s, P.root i) : b.height a = s.card := by
  classical
  have he : b.support.filter (· ∈ s) = s := Finset.filter_mem_eq_inter.trans
    (Finset.inter_eq_right.mpr hs)
  have h : P.root a = ∑ i ∈ b.support, (if i ∈ s then (1 : ℤ) else 0) • P.root i := by
    simp only [ite_smul, one_smul, zero_smul, ← Finset.sum_filter, he, ha]
  rw [b.height_eq_sum (f := fun i => if i ∈ s then 1 else 0) h, ← Finset.sum_filter, he]
  simp

private theorem pairing_as_coroot (i j : ι) : P.pairingIn ℤ i j = P.coroot' j (P.root i) :=
  P.algebraMap_pairingIn ℤ i j

variable [Finite ι]

/-- Choose a set of simple roots containing `i` of maximum size subject to its sum being
a root. Each member is orthogonal to every simple root outside the set. -/
private theorem exists_orthogonal_subset {i : ι} (hi : i ∈ b.support) :
    ∃ s : Finset ι, i ∈ s ∧ s.card + 1 ≤ coxeterBound b ∧
      ∀ j ∈ b.support, j ∉ s → ∀ k ∈ s, P.coroot' j (P.root k) = 0 := by
  classical
  let T := b.support.powerset.filter fun s => i ∈ s ∧ (∑ k ∈ s, P.root k) ∈ Set.range P.root
  have hT : T.Nonempty := by
    refine ⟨{i}, ?_⟩
    simp [T, hi]
  obtain ⟨s, hs, hmax⟩ := T.exists_max_image Finset.card hT
  obtain ⟨hsub, his, a, ha⟩ := Finset.mem_filter.mp hs
  replace hsub := Finset.mem_powerset.mp hsub
  have hht := height_of_sum b hsub ha
  refine ⟨s, his, ?_, ?_⟩
  · have h : (b.height a + 1).toNat ≤ coxeterBound b := by
      let := Fintype.ofFinite ι
      unfold coxeterBound
      exact Finset.le_sup (f := fun j => (b.height j + 1).toNat) (Finset.mem_univ a)
    omega
  intro j hj hjs k hk
  have hnonpos (l : ι) (hl : l ∈ s) : P.coroot' j (P.root l) ≤ 0 := by
    rw [← pairing_as_coroot]
    exact b.pairingIn_le_zero_of_ne (fun he => hjs (he ▸ hl)) (hsub hl) hj
  by_contra hn
  have hneg : P.pairingIn ℤ a j < 0 := by
    rw [pairing_as_coroot, ha, map_sum]
    exact Finset.sum_neg' hnonpos ⟨k, hk, lt_of_le_of_ne (hnonpos k hk) hn⟩
  have hop : P.root a ≠ - P.root j := by
    intro he
    let := P.indexNeg
    have han : a = -j := P.root.injective (by simpa using he)
    rw [han, b.height_reflectionPerm_self, b.height_one_of_mem_support hj] at hht
    omega
  have hmore : insert j s ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hj hsub),
      Finset.mem_insert_of_mem his, ?_⟩
    rw [Finset.sum_insert hjs, ← ha, add_comm]
    exact P.root_add_root_mem_of_pairingIn_neg hneg hop
  have hle := hmax _ hmore
  rw [Finset.card_insert_of_notMem hjs] at hle
  omega

variable [P.IsReduced]

/-- Each simple root lies in a Weyl-stable sublattice of rank at most `h - 1`. -/
private theorem exists_small_span {i : ι} (hi : i ∈ b.support) :
    ∃ q : Submodule ℤ X, P.root i ∈ q ∧ finrank ℤ q + 1 ≤ coxeterBound b ∧
      ∀ w : P.weylGroup, ∀ x ∈ q, w • x ∈ q := by
  obtain ⟨s, his, hcard, horth⟩ := exists_orthogonal_subset b hi
  let q := Submodule.span ℤ (P.root '' (s : Set ι))
  have hmem (l : ι) (hl : l ∈ s) : P.root l ∈ q :=
    Submodule.subset_span (Set.mem_image_of_mem P.root hl)
  refine ⟨q, hmem _ his, ?_, ?_⟩
  · have hle : finrank ℤ q ≤ s.card := calc
      _ ≤ (P.root '' (s : Set ι)).ncard :=
        finrank_span_le_ncard _ (s.finite_toSet.image _)
      _ ≤ (s : Set ι).ncard := Set.ncard_image_le
      _ = s.card := Set.ncard_coe_finset _
    omega
  have href (j : ι) : q ∈ Module.End.invtSubmodule (P.reflection j) := by
    apply (RootPairing.Base.forall_mem_support_invtSubmodule_iff (b := b) q).mp _ j
    intro l hl
    apply (Module.End.mem_invtSubmodule _).mpr
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change P.reflection l (P.root k) ∈ q
    rw [P.reflection_apply]
    by_cases hls : l ∈ s
    · exact q.sub_mem (hmem k hk) (q.smul_mem _ (hmem l hls))
    · rw [horth l hl hls k hk, zero_smul, sub_zero]
      exact hmem k hk
  rintro ⟨g, hg⟩
  change ∀ x ∈ q, g • x ∈ q
  induction hg using RootPairing.weylGroup.induction with
  | mem j => exact fun _ hx => (Module.End.mem_invtSubmodule _).mp (href j) hx
  | one => simp
  | mul g h _ _ ihg ihh =>
    intro x hx
    rw [mul_smul]
    exact ihg _ (ihh _ hx)

variable [Module.Free ℤ X] [Module.Finite ℤ X]

private theorem fixed_simple_of_pow_eq_one {p : ℕ} (hp : p.Prime) (hb : coxeterBound b < p)
    (w : P.weylGroup) (hw : w ^ p = 1) {i : ι} (hi : i ∈ b.support) :
    w • P.root i = P.root i := by
  obtain ⟨q, hmem, hrank, hstable⟩ := exists_small_span b hi
  have h : ∀ x ∈ q, P.weylGroupRootRep w x ∈ q := hstable w
  have hpow : ((P.weylGroupRootRep w).restrict h) ^ p = 1 := by
    rw [Module.End.pow_restrict]
    ext x
    rw [LinearMap.coe_restrict_apply, ← map_pow, hw, map_one]
    rfl
  have he := end_eq_one_int hp (by omega : finrank ℤ q < p - 1) _ hpow
  exact congrArg Subtype.val (LinearMap.congr_fun he (⟨_, hmem⟩ : q))

/-- Every prime divisor of the order of the Weyl group is at most the height bound. -/
theorem prime_le_coxeterBound {p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ Nat.card P.weylGroup) : p ≤ coxeterBound b := by
  by_contra! hb
  have : Fact p.Prime := ⟨hp⟩
  have := finite_weylGroup P
  obtain ⟨w, hw⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hpow : w ^ p = 1 := hw ▸ pow_orderOf_eq_one w
  have hfix : Submodule.span ℤ (P.root '' (b.support : Set ι)) ≤
      LinearMap.ker (P.weylGroupRootRep w - 1) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, hi, rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (fixed_simple_of_pow_eq_one b hp hb w hpow hi))
  have hone : w = 1 := by
    apply weylGroupToPerm_injective P
    rw [map_one]
    ext i
    apply P.root.injective
    rw [← P.weylGroup_apply_root]
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hfix (b.root_mem_span_int i)))
  rw [hone, orderOf_one] at hw
  exact hp.ne_one hw.symm

/-- Ngô's characteristic hypothesis ensures the Weyl group is finite of invertible order. -/
theorem weylOrderUnit : WeylOrderUnitStatement := by
  intro k _ ι _ X Y _ _ _ _ _ _ P _ b hgood
  have hfin := finite_weylGroup P
  refine ⟨hfin, isUnit_iff_ne_zero.mpr ?_⟩
  intro hzero
  have hdvd := ringChar.dvd hzero
  rcases hgood with hchar | hlarge
  · rw [hchar, zero_dvd_iff] at hdvd
    exact Nat.card_pos.ne' hdvd
  · have hp := (CharP.char_is_prime_or_zero k (ringChar k)).resolve_right (by omega)
    have := prime_le_coxeterBound b hp hdvd
    omega

end Langlands.Ngo
