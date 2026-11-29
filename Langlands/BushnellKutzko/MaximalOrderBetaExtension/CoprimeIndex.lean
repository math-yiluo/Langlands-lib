import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Perm.Cycle.Type
import Langlands.BushnellKutzko.MaximalOrderLineIdempotents
import Langlands.BushnellKutzko.SplitTypeJacquet.ProductQuotient
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.Assembly
import Langlands.BushnellKutzko.MaximalOrderBetaExtension.LineGeneration
import Langlands.BushnellKutzko.AdditiveDualityProof
import Langlands.BushnellKutzko.RadicalFiltrationProof
import Langlands.BushnellKutzko.CharacterCommutatorDepth

/-! # The index of `(J ∩ U) J¹` in `J(β, 𝔄)` is prime to `p`

Let `[𝔄, n, 0, β]` be a simple stratum and let `(ε, t)` be a line decomposition
(`IsLineDecomposition`; one exists when the lattice chain has period `e(F[β]|F)`, that is, when
the centralizer order `𝔅` is maximal, by `Stratum.exists_isLineDecomposition`). With `U` the
block upper unipotent subgroup of `ε`, the index `[J(β, 𝔄) : (J(β, 𝔄) ∩ U) J¹(β, 𝔄)]` is prime
to the residue characteristic `p` (`IsLineDecomposition.coprime_relIndex`). Here and below a
product `H J¹` of subgroups denotes the subgroup `H ⊔ J¹` that they generate. Under BK93's
identification of `J/J¹` with `GL_R(k_{F[β]})` (proof of (5.2.4), p. 168), which this file does
not construct, this is the index of the upper unipotent subgroup, a Sylow `p`-subgroup.
The proof applies a Sylow-type criterion (`relIndex_sup_coprime_of_pow_mem`: modulo a normal
subgroup of finite index, the index of a `p`-subgroup is congruent modulo `p` to its index in its
normalizer) to `(U(𝔅) ∩ U) J¹`. Elements of `U(𝔅)` normalizing it are block upper triangular
modulo `𝔓 = 𝔓(𝔄)`, and for the exponent `e` prime to `p` of the line decomposition (field
`corner_pow`) the power `b ^ e` of every such element `b` lies in it again.
-/

noncomputable section

open ValuativeRel

namespace Langlands.BushnellKutzko.MaximalOrderBetaExtension

section Criterion

/-- A quotient criterion for indices prime to a prime `p`. Let `Z` be a normal subgroup of finite
index of a group `K` and `H` a subgroup whose elements have `p`-power order modulo `Z`, and write
`H Z` for the subgroup `H ⊔ Z`. Suppose every
element of `K` is congruent modulo `Z` to an element of a subset `B`, and let `e` be a natural
number prime to `p` such that `b ^ e ∈ H Z` for every `b ∈ B` normalizing `H Z` (one exponent
for all `b`). Then `[K : H Z]` is prime to `p`: modulo `Z`, the index of the `p`-group `H Z / Z` in its normalizer is prime to `p` and
congruent to its index. -/
theorem index_sup_coprime_of_pow_mem {K : Type*} [Group K] {p : ℕ} [hp : Fact p.Prime]
    {Z H : Subgroup K} [Z.Normal] [Z.FiniteIndex] (hH : ∀ h ∈ H, ∃ n : ℕ, h ^ p ^ n ∈ Z)
    {B : Set K} (hB : ∀ g : K, ∃ b ∈ B, g⁻¹ * b ∈ Z) {e : ℕ} (he : e.Coprime p)
    (hN : ∀ b ∈ B, b ∈ Subgroup.normalizer ((H ⊔ Z : Subgroup K) : Set K) → b ^ e ∈ H ⊔ Z) :
    (H ⊔ Z).index.Coprime p := by
  let f := QuotientGroup.mk' Z
  have hf : Function.Surjective f := QuotientGroup.mk'_surjective Z
  have hker : f.ker = Z := QuotientGroup.ker_mk' Z
  have hcomap : (H.map f).comap f = H ⊔ Z := by rw [Subgroup.comap_map_eq, hker]
  have hmemY : ∀ g : K, f g ∈ H.map f ↔ g ∈ H ⊔ Z := fun g => by
    rw [← hcomap, Subgroup.mem_comap]
  have hpY : IsPGroup p (H.map f) := by
    rintro ⟨y, hy⟩
    obtain ⟨h, hh, rfl⟩ := Subgroup.mem_map.1 hy
    obtain ⟨n, hn⟩ := hH h hh
    refine ⟨n, Subtype.ext ?_⟩
    change f h ^ p ^ n = 1
    rw [← map_pow, ← MonoidHom.mem_ker, hker]
    exact hn
  obtain ⟨d, hd⟩ := IsPGroup.iff_card.1 hpY
  have hmod := Sylow.card_quotient_normalizer_modEq_card_quotient (G := K ⧸ Z) hd
  set N := Subgroup.normalizer ((H.map f : Subgroup (K ⧸ Z)) : Set (K ⧸ Z)) with hNdef
  have : ((H.map f).comap N.subtype).Normal := Subgroup.normal_in_normalizer
  have hexp : ∀ x : N ⧸ (H.map f).comap N.subtype, x ^ e = 1 := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H x =>
    obtain ⟨x, hx⟩ := x
    obtain ⟨g, rfl⟩ := hf x
    obtain ⟨b, hbB, hgb⟩ := hB g
    have hfb : f b = f g := by
      have h1 : f (g⁻¹ * b) = 1 := by rw [← MonoidHom.mem_ker, hker]; exact hgb
      rw [map_mul, map_inv, inv_mul_eq_one] at h1
      exact h1.symm
    have hbN : b ∈ Subgroup.normalizer ((H ⊔ Z : Subgroup K) : Set K) := by
      rw [Subgroup.mem_normalizer_iff]
      intro y
      rw [← hmemY, ← hmemY, map_mul, map_mul, map_inv, hfb]
      exact (Subgroup.mem_normalizer_iff.1 hx) (f y)
    have hbe := hN b hbB hbN
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, Subgroup.mem_comap]
    change f g ^ e ∈ H.map f
    rw [← hfb, ← map_pow, hmemY]
    exact hbe
  have hNc : ¬ p ∣ Nat.card (N ⧸ (H.map f).comap N.subtype) := by
    intro hdvd
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
    have h1 : p ∣ e := hx ▸ orderOf_dvd_of_pow_eq_one (hexp x)
    have h2 : p ∣ Nat.gcd e p := Nat.dvd_gcd h1 dvd_rfl
    rw [he] at h2
    exact hp.out.one_lt.ne' (Nat.eq_one_of_dvd_one h2)
  have hidx : (H ⊔ Z).index = Nat.card ((K ⧸ Z) ⧸ H.map f) := by
    rw [← hcomap, Subgroup.index_comap_of_surjective _ hf, Subgroup.index_eq_card]
  rw [hidx, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp.out]
  intro hdvd
  exact hNc (Nat.modEq_zero_iff_dvd.mp (hmod.trans (Nat.modEq_zero_iff_dvd.mpr hdvd)))

/-- The criterion `index_sup_coprime_of_pow_mem` for subgroups `Z, H, B` of a subgroup `K` of
an ambient group, with `p` prime and `H Z = H ⊔ Z`: if `K` normalizes `Z`, `[K : Z]` is finite,
every element `h` of `H` has a power `h ^ (p ^ n)` in `Z`, every `g ∈ K` has some `b ∈ B` with
`g⁻¹ b ∈ Z`, and `e` is a natural number prime to `p` such that `b ^ e ∈ H Z` for every `b ∈ B`
normalizing `H Z` (`b y b⁻¹, b⁻¹ y b ∈ H Z` for `y ∈ H Z`), then `[K : H Z]` is prime to `p`. -/
theorem relIndex_sup_coprime_of_pow_mem {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    {K Z H B : Subgroup G} (hZK : Z ≤ K) (hHK : H ≤ K) (hBK : B ≤ K)
    (hKZ : K ≤ Subgroup.normalizer (Z : Set G)) (hfin : Z.relIndex K ≠ 0)
    (hH : ∀ h ∈ H, ∃ n : ℕ, h ^ p ^ n ∈ Z) (hKB : ∀ g ∈ K, ∃ b ∈ B, g⁻¹ * b ∈ Z) {e : ℕ}
    (he : e.Coprime p)
    (hN : ∀ b ∈ B, (∀ y ∈ H ⊔ Z, b * y * b⁻¹ ∈ H ⊔ Z) → (∀ y ∈ H ⊔ Z, b⁻¹ * y * b ∈ H ⊔ Z) →
      b ^ e ∈ H ⊔ Z) :
    ((H ⊔ Z).relIndex K).Coprime p := by
  have : (Z.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKZ
  have : (Z.subgroupOf K).FiniteIndex := ⟨hfin⟩
  have hYK : H ⊔ Z ≤ K := sup_le hHK hZK
  have h1 : (H ⊔ Z).subgroupOf K = H.subgroupOf K ⊔ Z.subgroupOf K :=
    Subgroup.subgroupOf_sup hHK hZK
  rw [Subgroup.relIndex, h1]
  refine index_sup_coprime_of_pow_mem (B := {b : K | (b : G) ∈ B}) ?_ ?_ he ?_
  · intro h hh
    obtain ⟨n, hn⟩ := hH h hh
    exact ⟨n, by simpa [Subgroup.mem_subgroupOf] using hn⟩
  · intro g
    obtain ⟨b, hb, hgb⟩ := hKB g g.2
    exact ⟨⟨b, hBK hb⟩, hb, by simpa [Subgroup.mem_subgroupOf] using hgb⟩
  · intro b hb hbN
    rw [← h1, Subgroup.mem_subgroupOf]
    rw [← h1, Subgroup.mem_normalizer_iff] at hbN
    have hconj : ∀ y ∈ H ⊔ Z, (b : G) * y * (b : G)⁻¹ ∈ H ⊔ Z := by
      intro y hy
      have := (hbN ⟨y, hYK hy⟩).1 (by simpa [Subgroup.mem_subgroupOf] using hy)
      simpa [Subgroup.mem_subgroupOf] using this
    have hconj' : ∀ y ∈ H ⊔ Z, (b : G)⁻¹ * y * (b : G) ∈ H ⊔ Z := by
      intro y hy
      have hy' : (b : G)⁻¹ * y * (b : G) ∈ K :=
        K.mul_mem (K.mul_mem (K.inv_mem b.2) (hYK hy)) b.2
      refine (hbN ⟨_, hy'⟩).2 ?_
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using hy
    simpa using hN b hb hconj hconj'

end Criterion

section BlockCongruence

open Finset IdempotentBlocks

variable {A : Type*} [Ring A] {n : ℕ}

/-- `x` is block upper triangular modulo `I`: the blocks `ε i * x * ε j` with `j < i` lie in
`I`. -/
def IsUpperMod (I : AddSubgroup A) (ε : Fin n → A) (x : A) : Prop :=
  ∀ i j : Fin n, j < i → ε i * x * ε j ∈ I

/-- `x` is strictly block upper triangular modulo `I`: the blocks `ε i * x * ε j` with `j ≤ i`
lie in `I`. -/
def IsStrictUpperMod (I : AddSubgroup A) (ε : Fin n → A) (x : A) : Prop :=
  ∀ i j : Fin n, j ≤ i → ε i * x * ε j ∈ I

variable {ε : Fin n → A} (hε : CompleteOrthogonalIdempotents ε) {O : Subring A}
  {I : AddSubgroup A} (hI : ∀ x ∈ O, ∀ y ∈ I, x * y ∈ I ∧ y * x ∈ I) (hεO : ∀ i, ε i ∈ O)

include hεO in
theorem corner_mem {x : A} (hx : x ∈ O) (i j : Fin n) : ε i * x * ε j ∈ O :=
  O.mul_mem (O.mul_mem (hεO i) hx) (hεO j)

include hε in
/-- The `(i, j)` block of a product is the sum over `k` of the products of the `(i, k)` and
`(k, j)` blocks. -/
theorem block_mul_eq_sum (x y : A) (i j : Fin n) :
    ε i * (x * y) * ε j = ∑ k, (ε i * x * ε k) * (ε k * y * ε j) := by
  have hk : ∀ k, (ε i * x * ε k) * (ε k * y * ε j) = ε i * x * ε k * y * ε j := by
    intro k
    simp only [mul_assoc, ← mul_assoc (ε k) (ε k), (hε.idem k).eq]
  simp_rw [hk]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hε.complete, mul_one]
  simp only [mul_assoc]

include hε in
theorem isUpperMod_one : IsUpperMod I ε 1 := by
  intro i j hij
  rw [mul_one, hε.ortho hij.ne']
  exact zero_mem I

include hε hI hεO in
theorem IsUpperMod.mul {x y : A} (hx : x ∈ O) (hy : y ∈ O) (hxu : IsUpperMod I ε x)
    (hyu : IsUpperMod I ε y) : IsUpperMod I ε (x * y) := by
  intro i j hij
  rw [block_mul_eq_sum hε]
  refine sum_mem fun k _ => ?_
  by_cases hk : k < i
  · exact (hI _ (corner_mem hεO hy k j) _ (hxu i k hk)).2
  · exact (hI _ (corner_mem hεO hx i k) _ (hyu k j (lt_of_lt_of_le hij (not_lt.1 hk)))).1

include hε hI hεO in
theorem IsUpperMod.pow {x : A} (hx : x ∈ O) (hxu : IsUpperMod I ε x) (m : ℕ) :
    IsUpperMod I ε (x ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isUpperMod_one hε
  | succ m ih => rw [pow_succ]; exact ih.mul hε hI hεO (O.pow_mem hx m) hx hxu

include hε hI hεO in
/-- Let `ε` be a complete family of orthogonal idempotents in a subring `O`, and let `I` be stable
under left and right multiplication by `O`. Modulo `I`, the diagonal blocks of a product of
block upper triangular elements of `O` are the products of their diagonal blocks. -/
theorem corner_mul_sub_mem {x y : A} (hx : x ∈ O) (hy : y ∈ O) (hxu : IsUpperMod I ε x)
    (hyu : IsUpperMod I ε y) (k : Fin n) :
    ε k * (x * y) * ε k - (ε k * x * ε k) * (ε k * y * ε k) ∈ I := by
  rw [block_mul_eq_sum hε, ← Finset.add_sum_erase _ _ (Finset.mem_univ k), add_sub_cancel_left]
  refine sum_mem fun m hm => ?_
  rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hm) with h | h
  · exact (hI _ (corner_mem hεO hy m k) _ (hxu k m h)).2
  · exact (hI _ (corner_mem hεO hx k m) _ (hyu m k h)).1

include hε hI hεO in
theorem corner_pow_sub_mem {x : A} (hx : x ∈ O) (hxu : IsUpperMod I ε x) (k : Fin n) (m : ℕ) :
    ε k * x ^ (m + 1) * ε k - (ε k * x * ε k) ^ (m + 1) ∈ I := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := corner_mul_sub_mem hε hI hεO (O.pow_mem hx (m + 1)) hx
      (hxu.pow hε hI hεO hx (m + 1)) hxu k
    have h2 := (hI _ (corner_mem hεO hx k k) _ ih).2
    rw [pow_succ x (m + 1), pow_succ (ε k * x * ε k) (m + 1)]
    have : ε k * (x ^ (m + 1) * x) * ε k - (ε k * x * ε k) ^ (m + 1) * (ε k * x * ε k) =
        (ε k * (x ^ (m + 1) * x) * ε k - (ε k * x ^ (m + 1) * ε k) * (ε k * x * ε k)) +
        (ε k * x ^ (m + 1) * ε k - (ε k * x * ε k) ^ (m + 1)) * (ε k * x * ε k) := by
      rw [sub_mul]; abel
    rw [this]
    exact add_mem h h2

include hε in
theorem isStrictUpperMod_sub_one {w : A} (hwu : IsUpperMod I ε w)
    (hdiag : ∀ k, ε k * w * ε k - ε k ∈ I) : IsStrictUpperMod I ε (w - 1) := by
  intro i j hij
  rcases hij.lt_or_eq with h | h
  · rw [mul_sub, sub_mul, mul_one, hε.ortho h.ne', sub_zero]
    exact hwu i j h
  · subst h
    rw [mul_sub, sub_mul, mul_one, (hε.idem j).eq]
    exact hdiag j

include hε hI hεO in
/-- Let `ε` be a complete family of orthogonal idempotents in a subring `O`, and let `I` be stable
under left and right multiplication by `O`. A unit `w ∈ O` with `w - 1` strictly block upper
triangular modulo `I` is `h z` with `h` a block upper unipotent unit, `h, h⁻¹ ∈ O`, and
`z - 1 ∈ I`. -/
theorem exists_upperUnipotent_mul_sub_one_mem {w : Aˣ} (hw : (w : A) ∈ O)
    (hwu : IsStrictUpperMod I ε ((w : A) - 1)) :
    ∃ h : Aˣ, (h : A) ∈ O ∧ ((h⁻¹ : Aˣ) : A) ∈ O ∧ UpperFrom ε 1 ((h : A) - 1) ∧
      ((h⁻¹ * w : Aˣ) : A) - 1 ∈ I := by
  set x := (w : A) - 1 with hx
  have hxO : x ∈ O := O.sub_mem hw O.one_mem
  let f : Fin n → Fin n → A := fun i j => if i < j then ε i * x * ε j else 0
  set N := ∑ i, ∑ j, f i j with hN
  have hNO : N ∈ O := O.sum_mem fun i _ => O.sum_mem fun j _ => by
    by_cases h : i < j
    · simp only [f, h, ↓reduceIte]; exact corner_mem hεO hxO i j
    · simp only [f, h, ↓reduceIte]; exact O.zero_mem
  have hNu : UpperFrom ε 1 N := UpperFrom.sum _ fun i _ => UpperFrom.sum _ fun j _ => by
    intro a b hab
    by_cases h : i < j
    · simp only [f, h, ↓reduceIte]
      by_cases hai : a = i
      · subst hai
        have hjb : j ≠ b := by
          intro hjb
          subst hjb
          rw [Fin.lt_def] at h
          omega
        rw [show ε a * (ε a * x * ε j) * ε b = ε a * ε a * x * (ε j * ε b) by
          simp only [mul_assoc], hε.ortho hjb, mul_zero]
      · rw [show ε a * (ε i * x * ε j) * ε b = ε a * ε i * x * ε j * ε b by
          simp only [mul_assoc], hε.ortho hai, zero_mul, zero_mul, zero_mul]
    · simp only [f, h, ↓reduceIte, mul_zero, zero_mul]
  have hdI : x - N ∈ I := by
    have hsum : x - N = ∑ i, ∑ j, (ε i * x * ε j - f i j) := by
      conv_lhs => rw [← IdempotentBlocks.sum_blocks hε x]
      rw [hN, ← Finset.sum_sub_distrib]
      simp only [← Finset.sum_sub_distrib]
    rw [hsum]
    refine sum_mem fun i _ => sum_mem fun j _ => ?_
    by_cases h : i < j
    · simp only [f, h, ↓reduceIte, sub_self]; exact zero_mem I
    · simp only [f, h, ↓reduceIte, sub_zero]; exact hwu i j (not_lt.1 h)
  have hnil : (-N) ^ n = 0 := pow_eq_zero_of_upperFrom_one hε hNu.neg
  let h : Aˣ :=
    { val := 1 + N
      inv := ∑ k ∈ range n, (-N) ^ k
      val_inv := by
        have := mul_neg_geom_sum (-N) n
        rwa [sub_neg_eq_add, hnil, sub_zero] at this
      inv_val := by
        have := geom_sum_mul_neg (-N) n
        rwa [sub_neg_eq_add, hnil, sub_zero] at this }
  have hval : (h : A) = 1 + N := rfl
  have hinv : ((h⁻¹ : Aˣ) : A) = ∑ k ∈ range n, (-N) ^ k := rfl
  have hinvO : ((h⁻¹ : Aˣ) : A) ∈ O := by
    rw [hinv]
    exact O.sum_mem fun k _ => O.pow_mem (O.neg_mem hNO) k
  refine ⟨h, by rw [hval]; exact O.add_mem O.one_mem hNO, hinvO, ?_, ?_⟩
  · rw [hval, add_sub_cancel_left]
    exact hNu
  · have hwh : x - N = (w : A) - (h : A) := by rw [hx, hval]; abel
    have : ((h⁻¹ * w : Aˣ) : A) - 1 = ((h⁻¹ : Aˣ) : A) * (x - N) := by
      rw [hwh, mul_sub, Units.inv_mul, Units.val_mul]
    rw [this]
    exact (hI _ hinvO _ hdI).1

include hε hI hεO in
/-- Let `ε` be a complete family of orthogonal idempotents in a subring `O`, let `I` be stable
under left and right multiplication by `O`, let `e` be a system of matrix units in `O` with
diagonal `ε`, and `b` a unit with
`b, b⁻¹ ∈ O` such that `b e a c b⁻¹` is strictly block upper triangular modulo `I` for all
`a < c`. Then `b` is block upper triangular modulo `I`. -/
theorem isUpperMod_of_conj_matrixUnit {e : Fin n → Fin n → A} (he : IsMatrixUnits ε e)
    (heO : ∀ i j, e i j ∈ O) {b : Aˣ} (hb : (b : A) ∈ O) (hbi : ((b⁻¹ : Aˣ) : A) ∈ O)
    (hconj : ∀ a c : Fin n, a < c →
      IsStrictUpperMod I ε ((b : A) * e a c * ((b⁻¹ : Aˣ) : A))) :
    IsUpperMod I ε b := by
  suffices H : ∀ a : Fin n, ∀ l : Fin n, a < l → ε l * b * ε a ∈ I from
    fun i j hij => H j i hij
  intro a
  refine WellFoundedGT.induction (motive := fun a => ∀ l : Fin n, a < l → ε l * b * ε a ∈ I) a ?_
  intro a ih l hal
  have hc : (a : ℕ) + 1 < n := by
    have := l.2
    rw [Fin.lt_def] at hal
    omega
  set c : Fin n := ⟨a + 1, hc⟩ with hcdef
  have hac : a < c := by rw [Fin.lt_def]; simp [c]
  have hcl : c ≤ l := by
    rw [Fin.le_def]
    rw [Fin.lt_def] at hal
    simp only [c]
    omega
  set X := (b : A) * e a c * ((b⁻¹ : Aˣ) : A) with hX
  have hXO : X ∈ O := O.mul_mem (O.mul_mem hb (heO a c)) hbi
  have hba : (b : A) * ε a = X * b * e c a := by
    rw [hX, mul_assoc _ ((b⁻¹ : Aˣ) : A), Units.inv_mul, mul_one, mul_assoc,
      he.mul_same a c a, he.diag_eq]
  have hsum : ε l * b * ε a = ε l * (X * b) * ε c * e c a := by
    rw [mul_assoc (ε l * (X * b)) (ε c), he.idem_mul, mul_assoc (ε l) (b : A), hba,
      mul_assoc (ε l) (X * b)]
  rw [hsum, block_mul_eq_sum hε, Finset.sum_mul]
  refine sum_mem fun k _ => ?_
  by_cases hk : k ≤ l
  · exact (hI _ (heO c a) _ (hI _ (corner_mem hεO hb k c) _ (hconj a c hac l k hk)).2).2
  · have hck : c < k := lt_of_le_of_lt hcl (not_le.1 hk)
    exact (hI _ (heO c a) _ (hI _ (corner_mem hεO hXO l k) _ (ih c hac k hck)).1).2

end BlockCongruence

section Concrete

open Finset IdempotentBlocks

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {V : Type*} [AddCommGroup V] [Module F V]

local notation "A" => Module.End F V
local notation "G" => (Module.End F V)ˣ

/-- Multiplying by an element of the maximal ideal `𝔭_F` raises the level in the filtration
`𝔓^k` of a lattice chain. -/
theorem smul_mem_endFiltration_add_one (L : LatticeChain 𝒪[F] F V) {c : 𝒪[F]} (hc : c ∈ 𝓂[F])
    {k : ℤ} {x : A} (hx : x ∈ L.endFiltration k) : c • x ∈ L.endFiltration (k + 1) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hP : 𝓂[F] • L.endFiltration k ≤ L.endFiltration (k + 1) := by
    rw [hϖ.maximalIdeal_eq, Submodule.ideal_span_singleton_smul,
      ← L.endFiltration_add_period_eq_smul hϖ]
    apply L.endFiltration_antitone
    have := L.period_pos
    omega
  exact hP (Submodule.smul_mem_smul hc hx)

/-- `U^1(𝔄)` has finite index in `U(𝔄)`: the map `g ↦ g + 𝔓` identifies `U(𝔄) / U^1(𝔄)` with a
subset of the finite quotient `𝔄 / 𝔓`. -/
theorem unitFiltration_one_relIndex_ne_zero (L : LatticeChain 𝒪[F] F V) :
    (L.unitFiltration 1).relIndex (L.unitFiltration 0) ≠ 0 := by
  have : Finite (L.endFiltration 0 ⧸
      (L.endFiltration 1).comap (L.endFiltration 0).subtype) :=
    finite_endFiltrationQuotient L 0 1 (by norm_num)
  have hmem : ∀ g : L.unitFiltration 0, ((g : G) : A) ∈ L.endFiltration 0 := fun g =>
    L.mem_order_iff_mem_endFiltration.1 (L.mem_unitFiltration_zero.1 g.2).1
  have hmemi : ∀ g : L.unitFiltration 0, (((g : G)⁻¹ : G) : A) ∈ L.endFiltration 0 := fun g =>
    L.mem_order_iff_mem_endFiltration.1 (L.mem_unitFiltration_zero.1 g.2).2
  let f : L.unitFiltration 0 → L.endFiltration 0 ⧸
      (L.endFiltration 1).comap (L.endFiltration 0).subtype :=
    fun g => Submodule.Quotient.mk ⟨_, hmem g⟩
  have key : ∀ g h : L.unitFiltration 0,
      f g = f h ↔ g⁻¹ * h ∈ (L.unitFiltration 1).subgroupOf (L.unitFiltration 0) := by
    intro g h
    rw [Subgroup.mem_subgroupOf, L.mem_unitFiltration_of_sub_one_iff le_rfl]
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _ ↔ _
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    change ((g : G) : A) - ((h : G) : A) ∈ L.endFiltration 1 ↔
      (((g : G)⁻¹ * (h : G) : G) : A) - 1 ∈ L.endFiltration ((1 : ℕ) : ℤ)
    have e1 : (((g : G)⁻¹ * (h : G) : G) : A) - 1 =
        -((((g : G)⁻¹ : G) : A) * (((g : G) : A) - ((h : G) : A))) := by
      rw [Units.val_mul, mul_sub, Units.inv_mul, neg_sub]
    have e2 : ((g : G) : A) - ((h : G) : A) =
        -(((g : G) : A) * ((((g : G)⁻¹ * (h : G) : G) : A) - 1)) := by
      rw [Units.val_mul, mul_sub, ← mul_assoc, Units.mul_inv, one_mul, mul_one, neg_sub]
    constructor
    · intro hx
      rw [e1]
      refine neg_mem ?_
      simpa only [zero_add, Nat.cast_one] using L.mul_mem_endFiltration (hmemi g) hx
    · intro hx
      rw [e2]
      refine neg_mem ?_
      simpa only [zero_add, Nat.cast_one] using L.mul_mem_endFiltration (hmem g) hx
  let φ : L.unitFiltration 0 ⧸ (L.unitFiltration 1).subgroupOf (L.unitFiltration 0) →
      L.endFiltration 0 ⧸ (L.endFiltration 1).comap (L.endFiltration 0).subtype :=
    Quotient.lift f fun a b hab => (key a b).2 (QuotientGroup.leftRel_apply.1 hab)
  have hφ : Function.Injective φ := by
    intro x y hxy
    induction x using QuotientGroup.induction_on with
    | H x =>
    induction y using QuotientGroup.induction_on with
    | H y =>
    exact QuotientGroup.eq.2 ((key x y).1 hxy)
  have : Finite (L.unitFiltration 0 ⧸ (L.unitFiltration 1).subgroupOf (L.unitFiltration 0)) :=
    Finite.of_injective φ hφ
  exact Subgroup.index_ne_zero_of_finite

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The order `𝔅 = 𝔄 ∩ End_{F[β]}(V)` multiplies the radical `𝔓` into itself on both sides. -/
theorem centralizerOrder_mul_mem (L : LatticeChain 𝒪[F] F V) (β : A) :
    ∀ x ∈ centralizerOrder L β, ∀ y ∈ (L.endFiltration 1).toAddSubgroup,
      x * y ∈ (L.endFiltration 1).toAddSubgroup ∧ y * x ∈ (L.endFiltration 1).toAddSubgroup := by
  intro x hx y hy
  have hx0 : x ∈ L.endFiltration 0 := hx.1
  have hy1 : y ∈ L.endFiltration 1 := hy
  exact ⟨(Submodule.mem_toAddSubgroup _).2
      (by simpa only [zero_add] using L.mul_mem_endFiltration hx0 hy1),
    (Submodule.mem_toAddSubgroup _).2
      (by simpa only [add_zero] using L.mul_mem_endFiltration hy1 hx0)⟩

/-- Let `p` be a prime with `p ∈ 𝔭_F` (the residue characteristic). An element `h` of `U(𝔅)`
that is block upper unipotent for a complete family of `R` orthogonal idempotents satisfies
`h ^ (p ^ R) ∈ U^1(𝔅)`: `h - 1` is nilpotent of order at most `R`, and the binomial
coefficients `C(p ^ R, i)`, `0 < i < p ^ R`, are divisible by `p`. -/
theorem pow_prime_pow_mem_relativeUnitFiltration_one (L : LatticeChain 𝒪[F] F V) (β : A)
    {R : ℕ} {ε : Fin R → A} (hε : CompleteOrthogonalIdempotents ε) {p : ℕ} (hp : p.Prime)
    (hpm : (p : 𝒪[F]) ∈ 𝓂[F]) {h : G}
    (hh : h ∈ relativeUnitFiltration L β 0 ⊓ upperUnipotent hε) :
    h ^ p ^ R ∈ relativeUnitFiltration L β 1 := by
  have hhO := ((mem_relativeUnitFiltration_zero_iff L β h).1 hh.1).1
  have hxO : (h : A) - 1 ∈ centralizerOrder L β :=
    (centralizerOrder L β).sub_mem hhO (centralizerOrder L β).one_mem
  have hxu : UpperFrom ε 1 ((h : A) - 1) := hh.2
  have hnil : ((h : A) - 1) ^ R = 0 := pow_eq_zero_of_upperFrom_one hε hxu
  have hRN : R ≤ p ^ R := (Nat.lt_pow_self hp.one_lt : R < p ^ R).le
  have hxN : ((h : A) - 1) ^ p ^ R = 0 := by
    rw [← Nat.add_sub_cancel' hRN, pow_add, hnil, zero_mul]
  have hval : ((h ^ p ^ R : G) : A) - 1 =
      ∑ i ∈ range (p ^ R), ((h : A) - 1) ^ (i + 1) * ((p ^ R).choose (i + 1) : A) := by
    have h1 : (h : A) = ((h : A) - 1) + 1 := by rw [sub_add_cancel]
    rw [Units.val_pow_eq_pow_val, h1, (Commute.one_right _).add_pow, sum_range_succ', ← h1]
    simp
  have hmem : ((h ^ p ^ R : G) : A) - 1 ∈ L.endFiltration 1 := by
    rw [hval]
    refine Submodule.sum_mem _ fun i hi => ?_
    rcases Nat.lt_or_ge (i + 1) (p ^ R) with hlt | hge
    · obtain ⟨d, hd⟩ := hp.dvd_choose_pow (Nat.succ_ne_zero i) hlt.ne
      have hT : ((h : A) - 1) ^ (i + 1) * ((p ^ R).choose (i + 1) : A) =
          (p : 𝒪[F]) • (((h : A) - 1) ^ (i + 1) * (d : A)) := by
        rw [hd, mul_comm p d, Nat.cast_mul, Nat.cast_smul_eq_nsmul, nsmul_eq_mul', mul_assoc]
      rw [hT]
      have h0 : ((h : A) - 1) ^ (i + 1) * (d : A) ∈ L.endFiltration 0 :=
        ((centralizerOrder L β).mul_mem ((centralizerOrder L β).pow_mem hxO _)
          (natCast_mem (centralizerOrder L β) d)).1
      simpa only [zero_add] using smul_mem_endFiltration_add_one L hpm h0
    · have hi' : i + 1 = p ^ R := by
        have := Finset.mem_range.1 hi
        omega
      rw [hi', hxN, zero_mul]
      exact zero_mem _
  exact ⟨pow_mem hh.1.1 _, (L.mem_unitFiltration_of_sub_one_iff le_rfl).2 hmem⟩

variable (S : Stratum 𝒪[F] F V) (hr : S.r = 0) (hs : S.IsSimple) (q : S.DefiningSequenceChoice)

include hr hs in
/-- For a simple stratum `[𝔄, n, 0, β]`, `J¹(β, 𝔄)` has finite index in `J(β, 𝔄)`: `J = U(𝔅) J¹`
and `U(𝔅) ∩ U^1(𝔄) ⊆ J¹`, so the index is at most `[U(𝔄) : U^1(𝔄)]`. -/
theorem simpleJGroup_one_relIndex_ne_zero :
    (simpleJGroup S.chain S.n S.b q.tail 1).relIndex (simpleJ S.chain S.n S.b q.tail) ≠ 0 := by
  have hBJ : relativeUnitFiltration S.chain S.b 0 ≤ simpleJ S.chain S.n S.b q.tail :=
    relativeUnitFiltration_le_simpleJ _ _ _ _
  have hJ1J := simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail
  have hBN := SplitTypeJacquet.relativeUnits_le_normalizer_simpleJOne S hr hs q
  have hJeq := SplitTypeJacquet.simpleJ_eq_sup S hr hs q
  have hJN : simpleJ S.chain S.n S.b q.tail ≤
      Subgroup.normalizer (simpleJGroup S.chain S.n S.b q.tail 1 : Set G) := by
    rw [hJeq]
    exact sup_le hBN Subgroup.le_normalizer
  have h1 : (simpleJGroup S.chain S.n S.b q.tail 1).relIndex (simpleJ S.chain S.n S.b q.tail) =
      (simpleJGroup S.chain S.n S.b q.tail 1).relIndex (relativeUnitFiltration S.chain S.b 0) := by
    have : ((simpleJGroup S.chain S.n S.b q.tail 1).subgroupOf
        (simpleJ S.chain S.n S.b q.tail)).Normal :=
      Subgroup.normal_subgroupOf_of_le_normalizer hJN
    have hsup : (relativeUnitFiltration S.chain S.b 0).subgroupOf (simpleJ S.chain S.n S.b q.tail) ⊔
        (simpleJGroup S.chain S.n S.b q.tail 1).subgroupOf (simpleJ S.chain S.n S.b q.tail) =
          ⊤ := by
      rw [← Subgroup.subgroupOf_sup hBJ hJ1J, ← hJeq, Subgroup.subgroupOf_self]
    have h2 := Subgroup.relIndex_sup_right
      (H := (relativeUnitFiltration S.chain S.b 0).subgroupOf (simpleJ S.chain S.n S.b q.tail))
      (K := (simpleJGroup S.chain S.n S.b q.tail 1).subgroupOf (simpleJ S.chain S.n S.b q.tail))
    rw [hsup, Subgroup.relIndex_top_right, Subgroup.relIndex_subgroupOf hBJ] at h2
    exact h2
  have h3 : (S.chain.unitFiltration 1).relIndex (relativeUnitFiltration S.chain S.b 0) ≠ 0 :=
    fun h0 => unitFiltration_one_relIndex_ne_zero S.chain
      (Subgroup.relIndex_eq_zero_of_le_right
        (fun g (hg : g ∈ relativeUnitFiltration S.chain S.b 0) => hg.2) h0)
  have h4 : S.chain.unitFiltration 1 ⊓ relativeUnitFiltration S.chain S.b 0 ≤
      simpleJGroup S.chain S.n S.b q.tail 1 := fun g hg =>
    SplitTypeJacquet.relativeUnitFiltration_one_le_simpleJOne S q ⟨hg.2.1, hg.1⟩
  rw [h1]
  intro h0
  apply h3
  rw [← Subgroup.inf_relIndex_right]
  have hd := Subgroup.relIndex_dvd_of_le_left (relativeUnitFiltration S.chain S.b 0) h4
  rw [h0] at hd
  exact Nat.eq_zero_of_zero_dvd hd

include hr hs in
/-- For a simple stratum `[𝔄, n, 0, β]`, every `g ∈ J(β, 𝔄)` has some `b ∈ U(𝔅)` with
`g⁻¹ b ∈ J¹(β, 𝔄)`. -/
theorem exists_relativeUnitFiltration_inv_mul_mem {g : G}
    (hg : g ∈ simpleJ S.chain S.n S.b q.tail) :
    ∃ b ∈ relativeUnitFiltration S.chain S.b 0,
      g⁻¹ * b ∈ simpleJGroup S.chain S.n S.b q.tail 1 := by
  rw [SplitTypeJacquet.simpleJ_eq_sup S hr hs q, ← SetLike.mem_coe,
    Subgroup.coe_mul_of_left_le_normalizer_right _ _
      (SplitTypeJacquet.relativeUnits_le_normalizer_simpleJOne S hr hs q)] at hg
  obtain ⟨b, hb, j, hj, rfl⟩ := hg
  refine ⟨b, hb, ?_⟩
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  exact inv_mem hj

variable {S}

include hr hs in
/-- Let `[𝔄, n, 0, β]` be a simple stratum with a line decomposition `(ε, t)`. For every element
`y` of `(U(𝔅) ∩ U) J¹`, the blocks `ε i (y - 1) ε j` with `j ≤ i` lie in `𝔓`. -/
theorem isStrictUpperMod_sub_one_of_mem {R : ℕ} {ε : Fin R → A}
    {hε : CompleteOrthogonalIdempotents ε} {t : G} (hL : IsLineDecomposition S hε t) {y : G}
    (hy : y ∈ (relativeUnitFiltration S.chain S.b 0 ⊓ upperUnipotent hε) ⊔
      simpleJGroup S.chain S.n S.b q.tail 1) :
    IsStrictUpperMod (S.chain.endFiltration 1).toAddSubgroup ε ((y : A) - 1) := by
  have hN : relativeUnitFiltration S.chain S.b 0 ⊓ upperUnipotent hε ≤
      Subgroup.normalizer (simpleJGroup S.chain S.n S.b q.tail 1 : Set G) :=
    inf_le_left.trans (SplitTypeJacquet.relativeUnits_le_normalizer_simpleJOne S hr hs q)
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ hN] at hy
  obtain ⟨h, hh, j, hj, rfl⟩ := hy
  have hhO := ((mem_relativeUnitFiltration_zero_iff S.chain S.b h).1 hh.1).1
  have hj1 : (j : A) - 1 ∈ S.chain.endFiltration 1 :=
    (S.chain.mem_unitFiltration_of_sub_one_iff le_rfl).1
      (simpleJGroup_le_unitFiltration S.chain S.n S.b q.tail 1 hj)
  have hI := centralizerOrder_mul_mem S.chain S.b
  intro a c hca
  have h1 : ε a * ((h : A) - 1) * ε c = 0 := (mem_upperUnipotent hε).1 hh.2 a c hca
  have h2 : (h : A) * ((j : A) - 1) ∈ (S.chain.endFiltration 1).toAddSubgroup :=
    (hI _ hhO _ hj1).1
  have heq : ((h * j : G) : A) - 1 = ((h : A) - 1) + (h : A) * ((j : A) - 1) := by
    rw [Units.val_mul, mul_sub, mul_one]
    abel
  rw [heq, mul_add, add_mul, h1, zero_add]
  exact (hI _ (hL.mem_centralizerLattice c) _ (hI _ (hL.mem_centralizerLattice a) _ h2).1).2

include hr hs in
/-- Let `[𝔄, n, 0, β]` be a simple stratum with a line decomposition `(ε, t)`. An element
`b ∈ U(𝔅)` conjugating `(U(𝔅) ∩ U) J¹` into itself is block upper triangular
modulo `𝔓`: it conjugates the elementary unipotents `1 + e a c`, `a < c`, into
`(U(𝔅) ∩ U) J¹`. -/
theorem isUpperMod_of_conj_mem {R : ℕ} {ε : Fin R → A}
    {hε : CompleteOrthogonalIdempotents ε} {t : G} (hL : IsLineDecomposition S hε t) {b : G}
    (hb : b ∈ relativeUnitFiltration S.chain S.b 0)
    (hconj : ∀ y ∈ (relativeUnitFiltration S.chain S.b 0 ⊓ upperUnipotent hε) ⊔
        simpleJGroup S.chain S.n S.b q.tail 1,
      b * y * b⁻¹ ∈ (relativeUnitFiltration S.chain S.b 0 ⊓ upperUnipotent hε) ⊔
        simpleJGroup S.chain S.n S.b q.tail 1) :
    IsUpperMod (S.chain.endFiltration 1).toAddSubgroup ε (b : A) := by
  obtain ⟨e, he, heB, -⟩ := hL.matrixUnits
  obtain ⟨hbO, hbiO⟩ := (mem_relativeUnitFiltration_zero_iff S.chain S.b b).1 hb
  refine isUpperMod_of_conj_matrixUnit hε (centralizerOrder_mul_mem S.chain S.b)
    hL.mem_centralizerLattice he heB hbO hbiO ?_
  intro a c hac
  have hsq : e a c * e a c = 0 := he.mul_self_of_ne hac.ne
  have hu : unitOfSqZero (e a c) hsq ∈
      relativeUnitFiltration S.chain S.b 0 ⊓ upperUnipotent hε := by
    refine ⟨(mem_relativeUnitFiltration_zero_iff S.chain S.b _).2 ⟨?_, ?_⟩, ?_⟩
    · rw [unitOfSqZero_val]
      exact (centralizerOrder _ _).add_mem (centralizerOrder _ _).one_mem (heB a c)
    · rw [unitOfSqZero_inv_val]
      exact (centralizerOrder _ _).sub_mem (centralizerOrder _ _).one_mem (heB a c)
    · refine (mem_upperUnipotent hε).2 fun i j hji => ?_
      rw [unitOfSqZero_val, add_sub_cancel_left]
      rcases eq_or_ne i a with rfl | hia
      · rw [mul_assoc, he.mul_idem_of_ne (lt_of_le_of_lt hji hac).ne', mul_zero]
      · rw [he.idem_mul_of_ne hia, zero_mul]
  have h := isStrictUpperMod_sub_one_of_mem hr hs q hL (hconj _ (Subgroup.mem_sup_left hu))
  have heq : ((b * unitOfSqZero (e a c) hsq * b⁻¹ : G) : A) - 1 =
      (b : A) * e a c * ((b⁻¹ : G) : A) := by
    rw [Units.val_mul, Units.val_mul, unitOfSqZero_val, mul_add, mul_one, add_mul,
      Units.mul_inv, add_sub_cancel_left]
  rwa [heq] at h

/-- Let `S` be a stratum with a line decomposition `(ε, t)`. Let `b ∈ U(𝔅)` with `b` and `b⁻¹`
block upper triangular modulo `𝔓`, and let `e > 0` be such that `c ^ e ∈ ε k + t 𝔅` for every
`c = ε k x ε k` with `x ∈ 𝔅` for which some `y ∈ 𝔅` satisfies `c y = ε k`. Then
`b ^ e ∈ (U(𝔅) ∩ U) J¹`. (The proof shows that the diagonal blocks of `b ^ e` are congruent to
`ε k` modulo `𝔓` and writes `b ^ e = h z` with `h ∈ U(𝔅) ∩ U` and `z ∈ U^1(𝔅) ⊆ J¹`.) -/
theorem pow_mem_of_isUpperMod {R : ℕ} {ε : Fin R → A}
    {hε : CompleteOrthogonalIdempotents ε} {t : G} (hL : IsLineDecomposition S hε t) {e : ℕ}
    (he0 : 0 < e)
    (hpow : ∀ k, ∀ x ∈ centralizerLattice S.chain S.b 0, ∀ y ∈ centralizerLattice S.chain S.b 0,
      ε k * x * ε k * y = ε k →
        ∃ z ∈ centralizerLattice S.chain S.b 0, (ε k * x * ε k) ^ e = ε k + (t : A) * z)
    {b : G} (hb : b ∈ relativeUnitFiltration S.chain S.b 0)
    (hbu : IsUpperMod (S.chain.endFiltration 1).toAddSubgroup ε (b : A))
    (hbiu : IsUpperMod (S.chain.endFiltration 1).toAddSubgroup ε ((b⁻¹ : G) : A)) :
    b ^ e ∈ (relativeUnitFiltration S.chain S.b 0 ⊓ upperUnipotent hε) ⊔
      simpleJGroup S.chain S.n S.b q.tail 1 := by
  have hI := centralizerOrder_mul_mem S.chain S.b
  have hεO : ∀ i, ε i ∈ centralizerOrder S.chain S.b := hL.mem_centralizerLattice
  obtain ⟨hbO, hbiO⟩ := (mem_relativeUnitFiltration_zero_iff S.chain S.b b).1 hb
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he0.ne'
  have hdiag : ∀ k, ε k * (b : A) ^ (m + 1) * ε k - ε k ∈
      (S.chain.endFiltration 1).toAddSubgroup := by
    intro k
    have h1 := corner_mul_sub_mem hε hI hεO hbO hbiO hbu hbiu k
    rw [Units.mul_inv, mul_one, (hε.idem k).eq] at h1
    have hcO : ε k * (b : A) * ε k ∈ centralizerOrder S.chain S.b := corner_mem hεO hbO k k
    have hc'O : ε k * ((b⁻¹ : G) : A) * ε k ∈ centralizerOrder S.chain S.b :=
      corner_mem hεO hbiO k k
    have hπI : ε k * (b : A) * ε k * (ε k * ((b⁻¹ : G) : A) * ε k) - ε k ∈
        S.chain.endFiltration 1 := by
      have := neg_mem h1
      rwa [neg_sub] at this
    have hπO : ε k * (b : A) * ε k * (ε k * ((b⁻¹ : G) : A) * ε k) - ε k ∈
        centralizerOrder S.chain S.b :=
      (centralizerOrder _ _).sub_mem ((centralizerOrder _ _).mul_mem hcO hc'O) (hεO k)
    obtain ⟨u, hu, huv⟩ := S.chain.exists_mem_unitFiltration le_rfl hπI
    have huβ : Commute S.b (u : A) := by
      rw [huv]
      exact (Commute.one_right _).add_right (commute_of_mem_centralizerLattice hπO)
    have huiO : ((u⁻¹ : G) : A) ∈ centralizerOrder S.chain S.b :=
      mem_centralizerLattice_of_commute
        (S.chain.mem_order_iff_mem_endFiltration.1 (S.chain.mem_unitFiltration_zero.1
          (S.chain.unitFiltration_antitone (Nat.zero_le 1) hu)).2)
        huβ.units_inv_right.eq
    have hεc : ε k * (ε k * (b : A) * ε k) = ε k * (b : A) * ε k := by
      rw [← mul_assoc, ← mul_assoc, (hε.idem k).eq]
    have hcc : ε k * (b : A) * ε k * (ε k * ((b⁻¹ : G) : A) * ε k) = ε k * (u : A) := by
      rw [huv, mul_add, mul_one, mul_sub, ← mul_assoc (ε k) (ε k * (b : A) * ε k), hεc,
        (hε.idem k).eq]
      abel
    have hcy : ε k * (b : A) * ε k * (ε k * ((b⁻¹ : G) : A) * ε k * ((u⁻¹ : G) : A)) =
        ε k := by
      rw [← mul_assoc, hcc, mul_assoc, Units.mul_inv, mul_one]
    obtain ⟨z, hzO, hz⟩ := hpow k _ hbO _ ((centralizerOrder _ _).mul_mem hc'O huiO) hcy
    have h2 := corner_pow_sub_mem hε hI hεO hbO hbu k m
    rw [hz] at h2
    have h3 : (t : A) * z ∈ S.chain.endFiltration 1 := by
      simpa only [add_zero] using
        S.chain.mul_mem_endFiltration hL.val_mem_centralizerLattice_one.1 hzO.1
    have : ε k * (b : A) ^ (m + 1) * ε k - ε k =
        (ε k * (b : A) ^ (m + 1) * ε k - (ε k + (t : A) * z)) + (t : A) * z := by
      abel
    rw [this]
    exact add_mem h2 h3
  have hwO : ((b ^ (m + 1) : G) : A) ∈ centralizerOrder S.chain S.b := by
    rw [Units.val_pow_eq_pow_val]
    exact (centralizerOrder _ _).pow_mem hbO _
  have hwu : IsUpperMod (S.chain.endFiltration 1).toAddSubgroup ε ((b ^ (m + 1) : G) : A) := by
    rw [Units.val_pow_eq_pow_val]
    exact hbu.pow hε hI hεO hbO (m + 1)
  have hstrict := isStrictUpperMod_sub_one hε hwu fun k => by
    rw [Units.val_pow_eq_pow_val]
    exact hdiag k
  obtain ⟨h, hhO, hhiO, hhu, hz⟩ := exists_upperUnipotent_mul_sub_one_mem hε hI hεO hwO hstrict
  have hhB : h ∈ relativeUnitFiltration S.chain S.b 0 :=
    (mem_relativeUnitFiltration_zero_iff S.chain S.b h).2 ⟨hhO, hhiO⟩
  have hhU : h ∈ upperUnipotent hε := hhu
  have hz1 : h⁻¹ * b ^ (m + 1) ∈ simpleJGroup S.chain S.n S.b q.tail 1 :=
    SplitTypeJacquet.relativeUnitFiltration_one_le_simpleJOne S q
      ⟨(mul_mem (inv_mem hhB) (pow_mem hb _)).1,
        (S.chain.mem_unitFiltration_of_sub_one_iff le_rfl).2 hz⟩
  have hfac : b ^ (m + 1) = h * (h⁻¹ * b ^ (m + 1)) := (mul_inv_cancel_left h _).symm
  rw [hfac]
  exact mul_mem (Subgroup.mem_sup_left ⟨hhB, hhU⟩) (Subgroup.mem_sup_right hz1)

include hr hs in
/-- **The coprime index (compare BK93, proof of (5.2.4)).** For a simple stratum `[𝔄, n, 0, β]`
and a line decomposition `(ε, t)`, the index `[J(β, 𝔄) : (J(β, 𝔄) ∩ U) J¹(β, 𝔄)]` is prime to
the residue characteristic `p` of `F`, where `U` is the block upper unipotent subgroup of `ε` and
`(J ∩ U) J¹` is the subgroup `(J ∩ U) ⊔ J¹`. -/
theorem _root_.Langlands.BushnellKutzko.IsLineDecomposition.coprime_relIndex
    {R : ℕ} {ε : Fin R → A}
    {hε : CompleteOrthogonalIdempotents ε} {t : G} (hL : IsLineDecomposition S hε t) :
    (((simpleJ S.chain S.n S.b q.tail ⊓ upperUnipotent hε) ⊔
        simpleJGroup S.chain S.n S.b q.tail 1).relIndex
      (simpleJ S.chain S.n S.b q.tail)).Coprime (ringChar (IsLocalRing.ResidueField 𝒪[F])) := by
  have : CharP (IsLocalRing.ResidueField 𝒪[F]) (ringChar (IsLocalRing.ResidueField 𝒪[F])) :=
    ringChar.charP _
  have hp := CharP.prime_ringChar (IsLocalRing.ResidueField 𝒪[F])
  have : Fact (ringChar (IsLocalRing.ResidueField 𝒪[F])).Prime := ⟨hp⟩
  have hpm : ((ringChar (IsLocalRing.ResidueField 𝒪[F]) : ℕ) : 𝒪[F]) ∈ 𝓂[F] := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
    exact ringChar.Nat.cast_ringChar
  have hBJ : relativeUnitFiltration S.chain S.b 0 ≤ simpleJ S.chain S.n S.b q.tail :=
    relativeUnitFiltration_le_simpleJ _ _ _ _
  have hJ1J := simpleJGroup_one_le_simpleJ S.chain S.n S.b q.tail
  have hBN := SplitTypeJacquet.relativeUnits_le_normalizer_simpleJOne S hr hs q
  have hJN : simpleJ S.chain S.n S.b q.tail ≤
      Subgroup.normalizer (simpleJGroup S.chain S.n S.b q.tail 1 : Set G) := by
    rw [SplitTypeJacquet.simpleJ_eq_sup S hr hs q]
    exact sup_le hBN Subgroup.le_normalizer
  obtain ⟨e, he0, hcop, hpow⟩ := hL.corner_pow
  have key := relIndex_sup_coprime_of_pow_mem (p := ringChar (IsLocalRing.ResidueField 𝒪[F]))
    (H := relativeUnitFiltration S.chain S.b 0 ⊓ upperUnipotent hε)
    (B := relativeUnitFiltration S.chain S.b 0) hJ1J (inf_le_left.trans hBJ) hBJ hJN
    (simpleJGroup_one_relIndex_ne_zero S hr hs q)
    (fun h hh => ⟨R, SplitTypeJacquet.relativeUnitFiltration_one_le_simpleJOne S q
      (pow_prime_pow_mem_relativeUnitFiltration_one S.chain S.b hε hp hpm hh)⟩)
    (fun g hg => exists_relativeUnitFiltration_inv_mul_mem S hr hs q hg) hcop
    (fun b hb h1 h2 => pow_mem_of_isUpperMod q hL he0 hpow hb
      (isUpperMod_of_conj_mem hr hs q hL hb h1)
      (isUpperMod_of_conj_mem hr hs q hL (inv_mem hb) fun y hy => by
        rw [inv_inv]
        exact h2 y hy))
  exact Nat.Coprime.coprime_dvd_left
    (Subgroup.relIndex_dvd_of_le_left _ (sup_le_sup_right (inf_le_inf_right _ hBJ) _)) key

end Concrete

end Langlands.BushnellKutzko.MaximalOrderBetaExtension
