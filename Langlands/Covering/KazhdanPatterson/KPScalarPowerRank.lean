import Langlands.Algebra.PowerGeneratorDegree
import Langlands.BushnellKutzko.PureStratumTopNonsplitProof

/-! # The composite rank restriction for a scalar power -/

namespace Langlands.KazhdanPatterson

open _root_.Polynomial _root_.Matrix

private theorem degree_restriction {n m r : ℕ}
    (hc : n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id))
    (hm : 1 < m) (hmn : m ∣ n) (hmr : m ≤ r) : m.Prime ∧ r < 2 * m := by
  have h (k : ℕ) (hk : 1 < k) (hle : k ≤ r) (hd : m ∣ k) : k.Prime := by
    by_contra hp
    refine Nat.not_coprime_of_dvd_of_dvd hm hmn (hd.trans ?_) hc
    exact Finset.dvd_lcm (f := id) (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), hk, hp⟩)
  refine ⟨h m hm hmr (dvd_refl _), lt_of_not_ge fun hle => ?_⟩
  exact Nat.not_prime_mul (by decide : 2 ≠ 1) hm.ne' (h (2 * m) (by omega) hle (dvd_mul_left _ _))

variable {F : Type*} [Field F] {n d r : ℕ}

private theorem degree_dvd_of_power_factor {a ζ : F} (ha : a ≠ 0)
    (hn : (n : F) ≠ 0) (hζ : IsPrimitiveRoot ζ n) (hno : ¬ ∃ y : F, y ^ n = a)
    (p : F[X]) (hp : Irreducible p) (hd : p ∣ X ^ n - C a) :
    1 < p.natDegree ∧ p.natDegree ∣ n := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let E := AdjoinRoot p
  let x : E := AdjoinRoot.root p
  have hx : x ^ n = algebraMap F E a := by
    have he : aeval x (X ^ n - C a) = 0 := by
      obtain ⟨q, hq⟩ := hd
      rw [hq, map_mul, show aeval x p = 0 from (AdjoinRoot.aeval_eq p).trans AdjoinRoot.mk_self, zero_mul]
    simpa only [map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] using he
  have hn' : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h, Nat.cast_zero]))
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, zero_pow hn'.ne'] at hx
    exact ha ((algebraMap F E).injective (by rw [map_zero, hx]))
  have hdim : Module.finrank F E = p.natDegree := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hp.ne_zero), AdjoinRoot.powerBasis_dim]
  let : FiniteDimensional F E := (AdjoinRoot.powerBasis hp.ne_zero).finite
  have hdiv := Langlands.Algebra.powerGeneratorDegree F E n ζ a x hn hζ hx0 hx
    AdjoinRoot.adjoinRoot_eq_top
  rw [hdim] at hdiv
  refine ⟨?_, hdiv⟩
  have hpos := hp.natDegree_pos
  by_contra! hle
  have he : Module.finrank F E = 1 := by omega
  obtain ⟨y, hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2 x
  apply hno
  exact ⟨y, (algebraMap F E).injective (by rw [map_pow, hy, hx])⟩

/-- For a matrix whose `n`th power is a scalar with no `n`th root in the
base field, the composite rank restriction forces one irreducible block. -/
def KPScalarPowerRank (F : Type*) [Field F] (n r : ℕ) : Prop :=
  n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id) →
  (n : F) ≠ 0 → ∀ ζ : F, IsPrimitiveRoot ζ n → ∀ d : ℕ, 0 < d → d ≤ r →
  ∀ (A : Matrix (Fin d) (Fin d) F) (a : F), a ≠ 0 → A ^ n = algebraMap F _ a →
    (¬ ∃ y : F, y ^ n = a) → Irreducible A.charpoly ∧ d ∣ n ∧ d.Prime ∧ r < 2 * d


theorem kpScalarPowerRank : KPScalarPowerRank F n r := by
  intro hc hn ζ hζ d hd hdr A a ha hA hno
  have hzero : aeval A (X ^ n - C a) = 0 := by
    rw [map_sub, map_pow, aeval_X, aeval_C, hA, sub_self]
  have hdiv := BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero A _ hzero
  have hdim : A.charpoly.natDegree = d := by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hfac (p : F[X]) (hp : Irreducible p) (hpA : p ∣ A.charpoly) :
      p.natDegree ∣ n ∧ p.natDegree.Prime ∧ r < 2 * p.natDegree := by
    have hle := natDegree_le_of_dvd hpA (Matrix.charpoly_monic A).ne_zero
    obtain ⟨hm, hmn⟩ := degree_dvd_of_power_factor ha hn hζ hno p hp
      (hp.prime.dvd_of_dvd_pow (hpA.trans hdiv))
    exact ⟨hmn, degree_restriction hc hm hmn (by omega)⟩
  have hir : Irreducible A.charpoly := by
    rw [(Matrix.charpoly_monic A).irreducible_iff_natDegree']
    refine ⟨fun h => ?_, ?_⟩
    · rw [h, natDegree_one] at hdim
      omega
    intro f g _ hg hfg hsmall
    rw [Finset.mem_Ioc] at hsmall
    have hnu : ¬ IsUnit g := fun hu => hsmall.1.ne' (natDegree_eq_zero_of_isUnit hu)
    obtain ⟨p, hp, hpg⟩ := WfDvdMonoid.exists_irreducible_factor hnu hg.ne_zero
    have hle := natDegree_le_of_dvd hpg hg.ne_zero
    have hbig := (hfac p hp (hpg.trans (hfg ▸ dvd_mul_left g f))).2.2
    omega
  exact ⟨hir, hdim ▸ hfac A.charpoly hir (dvd_refl _)⟩

/-- In a product of scalar-power blocks the nonsplit case occurs at most once,
and then the factor field has degree one over the base. -/
theorem kpScalarPowerRank_product {ι : Type*} [Fintype ι] {L : ι → Type*}
    [∀ i, Field (L i)] [∀ i, Algebra F (L i)] [∀ i, FiniteDimensional F (L i)]
    {d : ι → ℕ} (hd : ∀ i, 0 < d i)
    (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (hc : n.Coprime (((Finset.range (r + 1)).filter (fun k => 1 < k ∧ ¬ k.Prime)).lcm id))
    (hn : (n : F) ≠ 0) {ζ : F} (hζ : IsPrimitiveRoot ζ n)
    (A : ∀ i, Matrix (Fin (d i)) (Fin (d i)) (L i)) (x : ∀ i, (L i)ˣ)
    (hA : ∀ i, A i ^ n = algebraMap (L i) _ (x i)) :
    (∀ i, ((∃ y : L i, y ^ n = x i) ∧ (A i).charpoly.Splits) ∨
      (Irreducible (A i).charpoly ∧ d i ∣ n ∧ (d i).Prime ∧ r < 2 * d i ∧
        Module.finrank F (L i) = 1)) ∧
    Set.Subsingleton {i | ¬ ∃ y : L i, y ^ n = x i} := by
  classical
  let w (i : ι) := d i * Module.finrank F (L i)
  have he : r = ∑ i, w i := by
    have he := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype] at he
    simpa only [w, Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul] using he
  have hw (i : ι) : d i ≤ w i := Nat.le_mul_of_pos_right _ Module.finrank_pos
  have hζ' (i : ι) := hζ.map_of_injective (algebraMap F (L i)).injective
  have hn' (i : ι) : (n : L i) ≠ 0 := by
    rw [← map_natCast (algebraMap F (L i))]
    exact (map_ne_zero_iff _ (algebraMap F (L i)).injective).mpr hn
  have hb (i : ι) (hi : ¬ ∃ y : L i, y ^ n = x i) :
      Irreducible (A i).charpoly ∧ d i ∣ n ∧ (d i).Prime ∧ r < 2 * d i ∧
        Module.finrank F (L i) = 1 := by
    have hle : w i ≤ r := by
      rw [he]
      exact Finset.single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    obtain ⟨hir, hdiv, hp, hr⟩ := kpScalarPowerRank hc (hn' i) _ (hζ' i) _ (hd i)
      ((hw i).trans hle) (A i) _ (x i).ne_zero (hA i) hi
    refine ⟨hir, hdiv, hp, hr, ?_⟩
    have hp' : 0 < Module.finrank F (L i) := Module.finrank_pos
    by_contra hne
    have htwo : 2 ≤ Module.finrank F (L i) := by omega
    have hge : 2 * d i ≤ w i := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ htwo
    omega
  constructor
  · intro i
    by_cases hi : ∃ y : L i, y ^ n = x i
    · refine Or.inl ⟨hi, ?_⟩
      obtain ⟨y, hy⟩ := hi
      have hs := X_pow_sub_C_splits_of_isPrimitiveRoot (hζ' i) hy
      have hp : 0 < n := Nat.pos_of_ne_zero (fun h => hn (by rw [h, Nat.cast_zero]))
      refine (hs.pow (Fintype.card (Fin (d i)))).of_dvd
        (pow_ne_zero _ (X_pow_sub_C_ne_zero hp _))
        (BushnellKutzko.charpoly_dvd_pow_card_of_aeval_eq_zero (A i) _ ?_)
      rw [map_sub, map_pow, aeval_X, aeval_C, hA, sub_self]
    exact Or.inr (hb i hi)
  · intro i hi j hj
    by_contra hij
    have hle : w i + w j ≤ r := by
      rw [he, ← Finset.sum_pair hij]
      exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    have hi' := (hb i hi).2.2.2.1
    have hj' := (hb j hj).2.2.2.1
    have := hw i
    have := hw j
    omega

end Langlands.KazhdanPatterson
