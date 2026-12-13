import Langlands.Representation.Hecke.LevelHeckeSample

/-! # Eventual identities for samples of locally constant class functions -/

noncomputable section

namespace Langlands.Shimura.LevelHecke

open Filter Function
open scoped Pointwise

variable {G F I : Type*} [Group G] [Field F] [TopologicalSpace G] [IsTopologicalGroup G]
    {K : Subgroup G} {J : I → Subgroup K} {l : Filter I}

/-- The subgroups in the family eventually lie in every identity neighborhood. -/
def ShrinksToOne (l : Filter I) (J : I → Subgroup K) : Prop :=
  ∀ V : Set G, IsOpen V → 1 ∈ V → ∀ᶠ i in l, ∀ j : J i, (j.val : G) ∈ V

omit [Field F] in
theorem ShrinksToOne.eventually_constant (hJ : ShrinksToOne l J)
    {T : G → F} (hT : IsLocallyConstant T) {C : Set G} (hC : IsCompact C) :
    ∀ᶠ i in l, ∀ g ∈ C, ∀ j : J i, T (g * (j.val : G)) = T g := by
  have ho : IsOpen {z : G × G | T (z.1 * z.2) = T z.1} :=
    ((hT.comp_continuous (continuous_fst.mul continuous_snd)).prodMk
      (hT.comp_continuous continuous_fst)) {z : F × F | z.1 = z.2}
  obtain ⟨U, V, _, hV, hu, hv, huv⟩ := generalized_tube_lemma hC
    (isCompact_singleton (x := (1 : G))) ho (by rintro ⟨x, y⟩ ⟨_, hy⟩; simp_all)
  filter_upwards [hJ V hV (hv rfl)] with i hi
  exact fun g hg j => huv (show (g, (j.val : G)) ∈ U ×ˢ V from ⟨hu hg, hi j⟩)

private def carrierSet (a : LevelHeckeAlgebra F K) : Set G :=
  (Quotient.out '' (a.val.support : Set (G ⧸ K))) * (K : Set G)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem carrierSet_mem (a : LevelHeckeAlgebra F K) {q : G ⧸ K}
    (hq : q ∈ a.val.support) (k : K) : q.out * (k : G) ∈ carrierSet a :=
  ⟨q.out, ⟨q, hq, rfl⟩, k, k.property, rfl⟩

variable [CompactSpace K] [∀ i, Fintype (K ⧸ J i)]

private theorem carrierSet_compact (a : LevelHeckeAlgebra F K) : IsCompact (carrierSet a) :=
  (a.val.support.finite_toSet.image _).isCompact.mul (isCompact_iff_compactSpace.mpr inferInstance)

variable (hJ : ShrinksToOne l J) (hi : ∀ᶠ i in l, (Fintype.card (K ⧸ J i) : F) ≠ 0)
    {T : G → F} (hT : IsLocallyConstant T)

include hJ hi hT

theorem eventually_levelSample_mul (a b : LevelHeckeAlgebra F K) {C : Set G} (hC : IsCompact C) :
    ∀ᶠ i in l, ∀ g ∈ C, levelSample (J i) (a * b) T g =
      levelSample (J i) a (levelSample (J i) b T) g := by
  filter_upwards [hi, hJ.eventually_constant hT
    ((hC.mul (carrierSet_compact a)).mul (carrierSet_compact b))] with i hidx he
  intro g hg
  apply levelSample_mul _ hidx
  intro q hq k r hr t j
  refine he _ ?_ j
  rw [mul_assoc (g * _)]
  exact Set.mul_mem_mul (Set.mul_mem_mul hg (carrierSet_mem a hq k)) (carrierSet_mem b hr t)

theorem eventually_levelSample_pow (a : LevelHeckeAlgebra F K) (m : ℕ) (hm : 0 < m)
    {C : Set G} (hC : IsCompact C) :
    ∀ᶠ i in l, ∀ g ∈ C, levelSample (J i) (a ^ m) T g = (levelSample (J i) a)^[m] T g := by
  induction m, hm using Nat.le_induction generalizing C with
  | base => simp
  | succ n hn ih =>
    filter_upwards [eventually_levelSample_mul hJ hi hT a (a^n) hC,
      ih (hC.mul (carrierSet_compact a))] with i he he'
    intro g hg
    rw [pow_succ', he g hg, iterate_succ_apply', levelSample_eq, levelSample_eq]
    refine Finset.sum_congr rfl fun q hq => ?_
    unfold cosetSample
    congr 2
    refine Finset.sum_congr rfl fun u _ => ?_
    refine he' _ ?_
    rw [mul_assoc]
    exact Set.mul_mem_mul hg (carrierSet_mem a hq u.out)

variable (hcy : ∀ g k, T (g * k) = T (k * g))
include hcy

theorem eventually_levelSample_comm (a b : LevelHeckeAlgebra F K) :
    ∀ᶠ i in l, levelSample (J i) (a * b) T 1 = levelSample (J i) (b * a) T 1 := by
  filter_upwards [eventually_levelSample_mul hJ hi hT a b (isCompact_singleton (x := (1 : G))),
    eventually_levelSample_mul hJ hi hT b a (isCompact_singleton (x := (1 : G)))] with i hab hba
  rw [hab 1 rfl, hba 1 rfl, levelSample_translationSum, levelSample_translationSum]
  exact translationSum_swap _ _ _ _ hcy

theorem eventually_levelSample_zero_of_mk_eq_zero (a : LevelHeckeAlgebra F K)
    (ha : TwistedCocentre.mk id a = 0) : ∀ᶠ i in l, levelSample (J i) a T 1 = 0 := by
  rw [TwistedCocentre.mk_eq_zero_iff, twistedCommutatorSubgroup] at ha
  simp only [← levelSampleLinear_apply]
  induction ha using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨b, c, rfl⟩ := hx
    filter_upwards [eventually_levelSample_comm hJ hi hT hcy b c] with i he
    rw [id_eq, map_sub, sub_eq_zero]
    exact he
  | zero => simp
  | add x y _ _ hx hy =>
    filter_upwards [hx, hy] with i hi' hj'
    rw [map_add, hi', hj', zero_add]
  | neg x _ hx =>
    filter_upwards [hx] with i hi'
    rw [map_neg, hi', neg_zero]

variable (p : ℕ) [hp : Fact p.Prime] [CharP F p] (hfix : ∀ g, T g ^ p = T g)
include hfix

theorem eventually_levelSample_prime (a : LevelHeckeAlgebra F K) :
    ∀ᶠ i in l, levelSample (J i) (a ^ p) T 1 =
      levelSample (J i) a (fun g => T (g ^ p)) 1 ^ p := by
  filter_upwards [eventually_levelSample_pow hJ hi hT a p hp.out.pos
    (isCompact_singleton (x := (1 : G)))] with i he
  rw [he 1 rfl, levelSample_translationSum]
  exact translationSum_prime p _ _ hcy hfix

/-- A zero cocentre class of a Frobenius power forces the original samples to
vanish against the class function pulled back by the corresponding group power. -/
theorem eventually_levelSample_zero_of_pow_mk_eq_zero (a : LevelHeckeAlgebra F K) (n : ℕ)
    (ha : TwistedCocentre.mk id (a ^ p ^ n) = 0) :
    ∀ᶠ i in l, levelSample (J i) a (fun g => T (g ^ p ^ n)) 1 = 0 := by
  induction n generalizing a with
  | zero =>
    simp only [pow_zero, pow_one] at ha ⊢
    exact eventually_levelSample_zero_of_mk_eq_zero hJ hi hT hcy a ha
  | succ n ih =>
    rw [pow_succ', pow_mul] at ha
    have hcy' (g k : G) : T ((g * k) ^ p ^ n) = T ((k * g) ^ p ^ n) := by
      rw [show (g * k) ^ p ^ n = g * ((k * g) ^ p ^ n * g⁻¹) by rw [← mul_assoc, ← mul_pow_mul,
        mul_assoc, mul_inv_cancel, mul_one], hcy, mul_assoc, inv_mul_cancel, mul_one]
    filter_upwards [ih (a ^ p) ha,
      eventually_levelSample_prime hJ hi (T := fun g => T (g ^ p ^ n)) (hT.comp_continuous (continuous_id.pow (p ^ n))) hcy'
        p (fun g => hfix _) a] with i hz he
    rw [he] at hz
    simpa only [pow_succ', pow_mul] using eq_zero_of_pow_eq_zero hz

end Langlands.Shimura.LevelHecke
