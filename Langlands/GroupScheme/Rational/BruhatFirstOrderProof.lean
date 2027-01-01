import Langlands.GroupScheme.Rational.BruhatFirstOrderStatement
import Langlands.GroupScheme.Rational.BruhatOrderNormalization
import Langlands.GroupScheme.Rational.RelativeWeylCoxeterProof
import Langlands.GroupScheme.Rational.MultipliableRelativeRootMultiplicityProof
import Langlands.GroupScheme.Rational.CoxeterCocharacterStabilizer

/-! # Linear and higher terms in the normalized Bruhat sum -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Aubert.General.RationalPointFamily

namespace Langlands.GroupScheme

private theorem sum_powers_first_order {W : Type*} [Fintype W] [One W]
    (L : W → ℕ) (hL : ∀ w, L w = 0 ↔ w = 1) (q : ℝ) (hq : 1 ≤ q)
    (B : ℕ) (hB : Nat.card W ≤ B) :
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ (B : ℝ) / q ^ 2 ∧
      ∑ w, q⁻¹ ^ L w = 1 + (Nat.card {w // L w = 1} : ℝ) / q + E := by
  classical
  have hp : 0 < q := zero_lt_one.trans_le hq
  let R (w : W) := if 2 ≤ L w then q⁻¹ ^ L w else 0
  have hR (w : W) : 0 ≤ R w ∧ R w ≤ 1 / q ^ 2 := by
    unfold R
    split
    · rename_i h
      rw [inv_pow, one_div]
      exact ⟨by positivity, inv_anti₀ (by positivity) (pow_le_pow_right₀ hq h)⟩
    · exact ⟨le_rfl, by positivity⟩
  refine ⟨∑ w, R w, Finset.sum_nonneg fun w _ => (hR w).1, ?_, ?_⟩
  · calc
      _ ≤ ∑ _w : W, 1 / q ^ 2 := Finset.sum_le_sum fun w _ => (hR w).2
      _ = (Nat.card W : ℝ) / q ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card,
          ← mul_div_assoc, mul_one]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hB) (by positivity)
  · have hw (w : W) : q⁻¹ ^ L w =
        (if w = 1 then 1 else 0) + (if L w = 1 then q⁻¹ else 0) + R w := by
      unfold R
      by_cases h : L w = 0
      · rw [ite_eq_left ((hL w).mp h), h]
        norm_num
      have hn := mt (hL w).mpr h
      by_cases h' : L w = 1
      · simp [h', hn]
      simp [h', hn, show 2 ≤ L w by omega]
    simp_rw [hw]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← Finset.sum_filter, Finset.sum_const,
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp [div_eq_mul_inv]

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  (i : S.toGrp ⟶ G)

private theorem ncard_le_weight_sum [LocallyOfFiniteType G.X.hom]
    (A : Set (characterLattice S)) (hf : A.Finite) (ha : A ⊆ relativeRoots i) :
    A.ncard ≤ ∑ᶠ α ∈ A, Module.finrank k (weightSpace i α) := by
  classical
  have := Lie.finiteDimensional_lieKernel G
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, Set.ncard_eq_toFinset_card A hf]
  calc
    _ = ∑ _α ∈ hf.toFinset, 1 := by simp
    _ ≤ _ := by
      refine Finset.sum_le_sum fun α h => Nat.pos_of_ne_zero fun h0 => ?_
      rw [Submodule.finrank_eq_zero] at h0
      exact (ha (hf.mem_toFinset.mp h)).2 h0

omit [IsAffineHom G.X.hom] in
private theorem weyl_card_bound (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) :
    letI := hG.isAffineHom
    Nat.card (relativeWeylGroup i) ≤ (Lie.dimension G).factorial := by
  classical
  let := hG.isAffineHom
  let := hG.smooth
  let := hi.isSplitSubtorus.mono
  have hS := hi.isSplitSubtorus.1
  have hf := hS.finite_relativeRoots i
  let := hf.to_subtype
  have := Lie.finiteDimensional_lieKernel G
  have h := Nat.card_le_card_of_injective _ (hG.relativeWeylRootPermutation_injective i hi)
  rw [Nat.card_perm] at h
  refine h.trans (Nat.factorial_le ?_)
  rw [Nat.card_coe_set_eq]
  refine (ncard_le_weight_sum i _ hf (Set.Subset.refl _)).trans ?_
  rw [finsum_mem_eq_finite_toFinset_sum _ hf, ← Langlands.Plancherel.finrank_biSup_eq_sum
    (isInternal_weightSpace_of_isSplitTorus k G S hS i).submodule_iSupIndep hf.toFinset]
  exact Submodule.finrank_le _

variable [Mono i.hom.hom.left] (ν : cocharacterLattice S)
  {M : CoxeterMatrix (SimpleRoot i ν)} {cs : CoxeterSystem M (relativeWeylGroup i)}

private def allInversions (w : relativeWeylGroup i) : Set (characterLattice S) :=
  {α ∈ positiveRelativeRoots i ν | latticePairing S (schemeWeylCharacterAction i w α) ν < 0}

private theorem length_le_weighted [LocallyOfFiniteType G.X.hom] (hS : IsSplitTorus S.toGrp)
    (hcs : IsRelativeWeylCoxeterRealization i ν cs) (w : relativeWeylGroup i) :
    cs.length w ≤ weightedInversionNumber i ν w := by
  have hf : (allInversions i ν w).Finite :=
    (hS.finite_positiveRelativeRoots i ν).subset fun _ h => h.1
  rw [hcs.2.2.2.1]
  refine (Set.ncard_le_ncard (t := allInversions i ν w) ?_ hf).trans
    (ncard_le_weight_sum i _ hf fun _ h => h.1.1)
  intro α hα
  refine ⟨hα.1.1, ?_⟩
  have h := hα.2.2
  rw [map_neg, LinearMap.neg_apply, neg_pos] at h
  exact h

private theorem weighted_zero_iff [LocallyOfFiniteType G.X.hom] (hS : IsSplitTorus S.toGrp)
    (hcs : IsRelativeWeylCoxeterRealization i ν cs) (w : relativeWeylGroup i) :
    weightedInversionNumber i ν w = 0 ↔ w = 1 := by
  constructor
  · intro h
    exact cs.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero ((length_le_weighted i ν hS hcs w).trans h.le))
  · rintro rfl
    have h : allInversions i ν 1 = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro α hα
      have h := hα.2
      rw [map_one] at h
      exact hα.1.2.not_gt h
    change (∑ᶠ α ∈ allInversions i ν 1, Module.finrank k (weightSpace i α)) = 0
    rw [h, finsum_mem_empty]

private theorem simple_inverts (hcs : IsRelativeWeylCoxeterRealization i ν cs)
    (a : SimpleRoot i ν) : a.val ∈ allInversions i ν (cs.simple a) := by
  refine ⟨a.property.1, ?_⟩
  rw [hcs.simple_action_self, map_neg, LinearMap.neg_apply, neg_lt_zero]
  exact a.property.1.2

private theorem simple_singleton (hcs : IsRelativeWeylCoxeterRealization i ν cs)
    (a : SimpleRoot i ν) (h2 : (2 : ℕ) • a.val ∉ relativeRoots i) :
    allInversions i ν (cs.simple a) = {a.val} := by
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (simple_inverts i ν hcs a))
  intro α hα
  change α = a.val
  by_contra hn
  have hne : α ≠ (2 : ℕ) • a.val := fun he => h2 (he ▸ hα.1.1)
  exact hα.2.not_gt (hcs.2.1 a α hα.1 hn hne).2

private theorem card_weighted_one [LocallyOfFiniteType G.X.hom] (hS : IsSplitTorus S.toGrp)
    (hcs : IsRelativeWeylCoxeterRealization i ν cs)
    (h2 : ∀ a : SimpleRoot i ν, Module.finrank k (weightSpace i a.val) = 1 →
      (2 : ℕ) • a.val ∉ relativeRoots i) :
    Nat.card {w // weightedInversionNumber i ν w = 1} = multiplicityOneSimpleRootCount i ν := by
  classical
  let A := {a : SimpleRoot i ν // Module.finrank k (weightSpace i a.val) = 1}
  have hsingle (a : A) : allInversions i ν (cs.simple a.val) = {a.val.val} :=
    simple_singleton i ν hcs a.val (h2 a.val a.property)
  let f : A → {w // weightedInversionNumber i ν w = 1} := fun a => ⟨cs.simple a.val, by
    change (∑ᶠ α ∈ allInversions i ν (cs.simple a.val), Module.finrank k (weightSpace i α)) = 1
    rw [hsingle, finsum_mem_singleton]
    exact a.property⟩
  suffices hf : Function.Bijective f from (Nat.card_congr (Equiv.ofBijective f hf)).symm
  constructor
  · intro a b h
    have he : cs.simple a.val = cs.simple b.val := congrArg Subtype.val h
    have he' := congrArg (allInversions i ν) he
    rw [hsingle, hsingle] at he'
    exact Subtype.ext (Subtype.ext (Set.singleton_injective he'))
  · rintro ⟨w, hw⟩
    have hl : cs.length w = 1 := by
      have hle := length_le_weighted i ν hS hcs w
      have hn : cs.length w ≠ 0 := fun h =>
        Nat.one_ne_zero (hw.symm.trans ((weighted_zero_iff i ν hS hcs w).mpr
          (cs.length_eq_zero_iff.mp h)))
      omega
    obtain ⟨a, rfl⟩ := cs.length_eq_one_iff.mp hl
    have hf : (allInversions i ν (cs.simple a)).Finite :=
      (hS.finite_positiveRelativeRoots i ν).subset fun _ h => h.1
    change (∑ᶠ α ∈ allInversions i ν (cs.simple a), Module.finrank k (weightSpace i α)) = 1 at hw
    rw [finsum_mem_eq_finite_toFinset_sum _ hf] at hw
    have hm : Module.finrank k (weightSpace i a.val) = 1 := by
      refine le_antisymm ?_ (Nat.pos_of_ne_zero ?_)
      · exact (Finset.single_le_sum (f := fun α => Module.finrank k (weightSpace i α))
          (fun _ _ => Nat.zero_le _) (hf.mem_toFinset.mpr (simple_inverts i ν hcs a))).trans hw.le
      · have := Lie.finiteDimensional_lieKernel G
        exact fun h => a.property.1.1.2 (Submodule.finrank_eq_zero.mp h)
    exact ⟨⟨a, hm⟩, rfl⟩

/-- First-order expansion of the normalized order relative to the torus factor. -/
theorem bruhatFirstOrder : BruhatFirstOrderStatement.{u} := by
  intro k _ _ G _ hG S T _ i hi j hj hz ν hν
  let := hG.smooth
  let := hi.isSplitSubtorus.mono
  have hS := hi.isSplitSubtorus.1
  obtain ⟨hW, -, M, cs, hcs⟩ := relativeWeylCoxeter k G hG S i hi ν hν
  let := Fintype.ofFinite (relativeWeylGroup i)
  have h2 (a : SimpleRoot i ν) (ha : Module.finrank k (weightSpace i a.val) = 1)
      (hd : (2 : ℕ) • a.val ∈ relativeRoots i) : False := by
    have h := multipliableRelativeRootMultiplicity k G hG S T i hi j hj hz.2.symm a.val
      a.property.1.1 hd
    omega
  have hq : 1 ≤ (Nat.card k : ℝ) := by exact_mod_cast (Nat.card_pos (α := k))
  obtain ⟨E, hp, hb, hsum⟩ := sum_powers_first_order _ (weighted_zero_iff i ν hS hcs)
    _ hq _ (weyl_card_bound i hG hi)
  refine ⟨E, hp, hb, ?_⟩
  rw [normalized_bruhatOrder i hG hi ν hν j hz, finsum_eq_sum_of_fintype, hsum,
    card_weighted_one i ν hS hcs h2]

end Langlands.GroupScheme
