import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent
import Langlands.Geometry.Building.FiniteRealTorusSpace
import Langlands.Geometry.Building.IntegerRootReflections
import Langlands.GroupScheme.Rational.ReflectionNegation
import Langlands.GroupScheme.Rational.RootGeneratedWeylRepresentatives
import Langlands.LinearAlgebra.FiniteConeBoundary
import Langlands.LinearAlgebra.RationalPositiveFunctional
import Mathlib.LinearAlgebra.RootSystem.Finite.Lemmas
import Mathlib.RingTheory.Localization.Integer

/-! # Translating an ordinary concave depth function to nonnegative depths

The inequalities defining concavity imply nonnegativity on every nonnegative
integral relation among the roots. A separating functional gives an apartment
translation that raises every depth to a nonnegative value.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj TensorProduct nonZeroDivisors
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LocalGalois.Separable
open Langlands.LinearAlgebra Langlands.LinearAlgebra.RationalSpan

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Building

private theorem sum_nonneg_of_zero_sum {L : Type*} [AddCommGroup L]
    (R : Set L) (g : L → ℝ) (h0 : 0 ≤ g 0)
    (hadd : ∀ a ∈ R ∪ {0}, ∀ b ∈ R ∪ {0}, a + b ∈ R ∪ {0} → g (a + b) ≤ g a + g b)
    (hp : ∀ a ∈ R, ∃ p : L →+ ℤ, 0 < p a ∧ ∀ b ∈ R, p b < 0 → a + b ∈ R ∪ {0})
    (l : List L) (hmem : ∀ a ∈ l, a ∈ R ∪ {0}) (hsum : l.sum = 0) :
    0 ≤ (l.map g).sum := by
  suffices ∀ n : ℕ, ∀ l : List L, l.length = n →
      (∀ a ∈ l, a ∈ R ∪ {0}) → l.sum = 0 → 0 ≤ (l.map g).sum by
    exact this l.length l rfl hmem hsum
  clear l hmem hsum
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro l hlen hmem hsum
    cases l with
    | nil => simp
    | cons a l =>
      have hlt : l.length < n := by simp only [List.length_cons] at hlen; omega
      have ha := hmem a (by simp)
      have hl (b : L) (hb : b ∈ l) := hmem b (List.mem_cons_of_mem _ hb)
      by_cases ha0 : a = 0
      · subst a
        have hsl : l.sum = 0 := by simpa using hsum
        simpa only [List.map_cons, List.sum_cons] using
          add_nonneg h0 (ih _ hlt l rfl hl hsl)
      have haR : a ∈ R := ha.resolve_right fun h => ha0 (Set.mem_singleton_iff.mp h)
      obtain ⟨p, hpa, hp⟩ := hp a haR
      have hpsum : p a + (l.map p).sum = 0 := by
        simpa only [List.sum_cons, map_add, map_list_sum, map_zero] using congrArg p hsum
      have hneg : ∃ b ∈ l, p b < 0 := by
        by_contra! h
        have hs : 0 ≤ (l.map p).sum :=
          List.sum_nonneg fun value hvalue => by
            obtain ⟨root, hroot, heq⟩ := List.mem_map.mp hvalue
            rw [← heq]
            exact h root hroot
        linarith
      obtain ⟨b, hb, hpb⟩ := hneg
      have hbR : b ∈ R := (hl b hb).resolve_right fun h => by
        rw [Set.mem_singleton_iff.mp h, map_zero] at hpb
        exact (lt_irrefl _ hpb)
      have hab := hp b hbR hpb
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
      let l' := (a + b) :: (l₁ ++ l₂)
      have hsmall : l'.length < n := by
        simp only [l', List.length_cons, List.length_append] at hlen ⊢
        omega
      have hmem' : ∀ c ∈ l', c ∈ R ∪ {0} := by
        intro c hc
        dsimp only [l'] at hc
        rw [List.mem_cons, List.mem_append] at hc
        rcases hc with rfl | hc | hc
        · exact hab
        · exact hl c (List.mem_append_left _ hc)
        · exact hl c (List.mem_append_right _ (List.mem_cons_of_mem _ hc))
      have hsum' : l'.sum = 0 := by
        simp only [List.sum_cons, List.sum_append, l'] at hsum ⊢
        convert hsum using 1
        abel
      have h' := ih _ hsmall l' rfl hmem' hsum'
      simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, l'] at h' ⊢
      linarith [hadd a ha b (Or.inl hbR) hab]

/-- Nonnegative natural relations suffice to test the sign of the cost on a strictly
positive real relation among integral coordinate vectors. -/
private theorem sum_nonneg_of_int_coordinate_relations {I J : Type*} [Fintype J]
    (w : J → I → ℤ) (g : J → ℝ)
    (hint : ∀ n : J → ℕ, (∑ j, n j • w j) = 0 → 0 ≤ ∑ j, (n j : ℝ) * g j)
    (c : J → ℝ) (hc : ∀ j, 0 < c j)
    (hrel : (∑ j, c j • (fun i => (w j i : ℝ))) = 0) :
    0 ≤ ∑ j, c j * g j := by
  classical
  by_contra! hcost
  let cost := ∑ j, c j * g j
  let total := ∑ j, c j
  let ε := -cost / (total + 1)
  have htotal : 0 ≤ total := Finset.sum_nonneg fun j _ => (hc j).le
  have htpos : 0 < total + 1 := by linarith
  have hε : 0 < ε := div_pos (neg_pos.mpr hcost) htpos
  have hεmul : ε * (total + 1) = -cost := div_mul_cancel₀ _ htpos.ne'
  choose q hq hq' using fun j => exists_rat_btwn (show g j < g j + ε from lt_add_of_pos_right _ hε)
  have hqsum : (∑ j, (q j : ℝ) * c j) < 0 := by
    calc
      _ ≤ ∑ j, (g j + ε) * c j :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hq' j).le (hc j).le
      _ = cost + ε * total := by
        dsimp only [total, cost]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ < 0 := by rw [mul_add, mul_one] at hεmul; linarith
  let row (i : I) (j : J) : ℚ := w j i
  let W := Submodule.span ℚ (Set.range row)
  let L : (J → ℚ) →ₗ[ℚ] ℝ := Fintype.linearCombination ℚ c
  have hL (x : J → ℚ) : L x = ∑ j, (x j : ℝ) * c j := by
    simp [L, Fintype.linearCombination_apply, Algebra.smul_def]
  have hW : W ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change row i ∈ L.ker
    rw [LinearMap.mem_ker, hL]
    have h := congrFun hrel i
    simpa only [row, Rat.cast_intCast, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply, mul_comm (c _)] using h
  let v : Option J → J → ℚ := fun i => i.elim (-q) (fun j => Pi.single j 1)
  have hv (i : Option J) : 0 < L (v i) := by
    cases i with
    | none =>
      change 0 < L (-q)
      rw [map_neg, hL]
      exact neg_pos.mpr hqsum
    | some j =>
      rw [hL]
      change 0 < ∑ k, (((Pi.single j (1 : ℚ) : J → ℚ) k) : ℝ) * c k
      rw [Finset.sum_eq_single j]
      · simpa using hc j
      · intro k _ hkj
        simp [hkj]
      · simp
  obtain ⟨L', hW', hv'⟩ := exists_rat_dual_positive_annihilating W v L hW hv
  let t (j : J) : ℚ := L' (Pi.single j 1)
  have ht (j : J) : 0 < t j := hv' (some j)
  have hL' (x : J → ℚ) : L' x = ∑ j, x j * t j := by
    calc
      L' x = L' (∑ j, x j • (Pi.single j (1 : ℚ))) := by
        congr 1
        ext j
        simp [Pi.single_apply]
      _ = _ := by simp [map_sum, map_smul, t, smul_eq_mul]
  have htrel (i : I) : ∑ j, t j * (w j i : ℚ) = 0 := by
    have h := LinearMap.mem_ker.mp (hW' (Submodule.subset_span (Set.mem_range_self i)))
    simpa only [hL', row, mul_comm (_ : ℚ) (t _)] using h
  have htq : ∑ j, (q j : ℝ) * (t j : ℝ) < 0 := by
    have h := hv' none
    change 0 < L' (-q) at h
    rw [map_neg, hL', neg_pos] at h
    exact_mod_cast h
  obtain ⟨D, hD⟩ := IsLocalization.exist_integer_multiples_of_finite (ℤ⁰) t
  choose m hm using hD
  let d : ℤ := D
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast nonZeroDivisors.coe_ne_zero D
  let n (j : J) := (d * m j).toNat
  have hn (j : J) : (n j : ℚ) = (d : ℚ) ^ 2 * t j := by
    have h : (m j : ℚ) = (d : ℚ) * t j := hm j
    have he : ((d * m j : ℤ) : ℚ) = (d : ℚ) ^ 2 * t j := by
      rw [Int.cast_mul, h]
      ring
    have hn0 : 0 ≤ d * m j := by
      exact_mod_cast (show (0 : ℚ) ≤ ((d * m j : ℤ) : ℚ) from
        he.ge.trans' (mul_nonneg (sq_nonneg (d : ℚ)) (ht j).le))
    dsimp only [n]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hn0, he]
  have hnrel : ∑ j, n j • w j = 0 := by
    funext i
    have hc' : ∑ j, (n j : ℚ) * (w j i : ℚ) = 0 := by
      simp_rw [hn, mul_assoc]
      rw [← Finset.mul_sum, htrel, mul_zero]
    have hi : ∑ j, (n j : ℤ) * w j i = 0 := by exact_mod_cast hc'
    rw [Finset.sum_apply, Pi.zero_apply]
    change (∑ j, n j • w j i) = 0
    simpa only [nsmul_eq_mul] using hi
  have hn' (j : J) : (n j : ℝ) = (d : ℝ) ^ 2 * (t j : ℝ) := by exact_mod_cast hn j
  have htpos (j : J) : 0 ≤ (t j : ℝ) := by exact_mod_cast (ht j).le
  have htsum : ∑ j, (t j : ℝ) * g j < 0 :=
    (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hq j).le (htpos j)).trans_lt (by
        simpa only [mul_comm (q _ : ℝ)] using htq)
  have hdsq : 0 < (d : ℝ) ^ 2 := sq_pos_of_ne_zero (by exact_mod_cast hd)
  have hncost := hint n hnrel
  simp_rw [hn', mul_assoc] at hncost
  rw [← Finset.mul_sum] at hncost
  exact (not_lt_of_ge hncost) (mul_neg_of_pos_of_neg hdsq htsum)

private theorem exists_coordinate_translation {I J : Type*} [Fintype I] [Fintype J]
    (w : J → I → ℤ) (g : J → ℝ) (hopp : ∀ j, ∃ k, w k = -w j)
    (hint : ∀ n : J → ℕ, (∑ j, n j • w j) = 0 → 0 ≤ ∑ j, (n j : ℝ) * g j) :
    ∃ t : I → ℝ, ∀ j, 0 ≤ g j + ∑ i, (w j i : ℝ) * t i := by
  classical
  let vertical : (I → ℝ) × ℝ := (0, 1)
  let w' (j : J) (i : I) : ℝ := w j i
  let aug : Option J → (I → ℝ) × ℝ := fun j => j.elim vertical (fun k => (w' k, g k))
  have hno : ¬ ∃ c : Option J → ℝ, (∀ j, 0 < c j) ∧ (∑ j, c j • aug j) = 0 := by
    rintro ⟨c, hc, h⟩
    have hfst : (∑ j, c (some j) • w' j) = 0 := by
      have h' := congrArg (LinearMap.fst ℝ (I → ℝ) ℝ) h
      rw [map_sum, map_zero] at h'
      simpa [map_smul, Fintype.sum_option, aug, vertical] using h'
    have hsnd : c none + ∑ j, c (some j) * g j = 0 := by
      have h' := congrArg (LinearMap.snd ℝ (I → ℝ) ℝ) h
      rw [map_sum, map_zero] at h'
      simpa [map_smul, Fintype.sum_option, aug, vertical, smul_eq_mul] using h'
    linarith [hc none, sum_nonneg_of_int_coordinate_relations w g hint
      (fun j => c (some j)) (fun j => hc (some j)) hfst]
  obtain ⟨L, -, hL, j, hj⟩ := FiniteConeBoundary.exists_supporting_functional aug
    (fun _ => 0) (fun _ => le_rfl) (by simpa only [zero_smul, Finset.sum_const_zero] using hno)
  have hL0 : 0 ≤ L vertical := hL none
  have hLv : 0 < L vertical := by
    refine lt_of_le_of_ne hL0 fun he => ?_
    cases j with
    | none => exact (ne_of_gt hj) he.symm
    | some j =>
      obtain ⟨k, hk⟩ := hopp j
      have hw : w' k = -w' j := by
        ext i
        simp [w', hk]
      have ha : aug (some j) + aug (some k) = (g j + g k) • vertical := by
        change (w' j + w' k, g j + g k) = ((g j + g k) • (0 : I → ℝ), (g j + g k) * 1)
        rw [hw, add_neg_cancel, smul_zero, mul_one]
      have hz := congrArg L ha
      rw [map_add, map_smul, ← he, smul_zero] at hz
      linarith [hL (some k)]
  let t (i : I) := L (Pi.single i 1, 0) / L vertical
  refine ⟨t, fun j => ?_⟩
  have hsplit : L (aug (some j)) = L (w' j, 0) + g j * L vertical := by
    have he : aug (some j) = (w' j, 0) + g j • vertical := by simp [aug, vertical]
    rw [he, map_add, map_smul, smul_eq_mul]
  have hs : (w' j, (0 : ℝ)) = ∑ i, w' j i • (Pi.single i (1 : ℝ), 0) := by
    have hsum : (∑ i, w' j i • (Pi.single i (1 : ℝ) : I → ℝ)) = w' j := by
      ext i
      simp [Pi.single_apply]
    have hsum' := congrArg (LinearMap.inl ℝ (I → ℝ) ℝ) hsum
    rw [map_sum] at hsum'
    simpa only [map_smul, LinearMap.inl_apply] using hsum'.symm
  have ht : (∑ i, (w j i : ℝ) * t i) = L (w' j, 0) / L vertical := by
    simp_rw [t, ← mul_div_assoc]
    rw [← Finset.sum_div, hs, map_sum]
    simp only [map_smul, smul_eq_mul, w']
  rw [ht, ← mul_le_mul_iff_of_pos_right hLv, zero_mul, add_mul, div_mul_cancel₀ _ hLv.ne']
  rw [add_comm, ← hsplit]
  exact hL (some j)

private theorem sum_map_flatten_replicate {X J M : Type*} [AddCommMonoid M]
    (s : Finset J) (n : J → ℕ) (a : J → X) (h : X → M) :
    ((s.toList.map (fun j => List.replicate (n j) (a j))).flatten.map h).sum =
      ∑ j ∈ s, n j • h (a j) := by
  simp only [List.map_flatten, List.map_map, List.sum_flatten, Function.comp_apply,
    List.map_replicate, List.sum_replicate, Finset.sum_map_toList]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  (B : MaximalUnramified.BuildingData F G)

set_option maxHeartbeats 3200000 in
/-- The real depth inequalities admit a common shift by a real cocharacter. -/
theorem exists_nonnegative_concave_shift (g : characterLattice B.S → ℝ)
    (hg : KPApartmentData.IsDepthConcave (i := B.i) (fun a => DepthIndex.ord (g a))) :
    ∃ v : V B.S, ∀ a ∈ relativeRoots B.i ∪ {0}, 0 ≤ g a + eval B.S a v := by
  classical
  have : Smooth G.X.hom := B.isConnectedReductive.smooth
  let R := relativeRoots B.i
  have hS := B.isMaximalSplitTorus.1.1
  have hfR : R.Finite := hS.finite_relativeRoots B.i
  let := hfR.fintype
  let D := RelativeRootReflectionData.ofOppositeFactorPairs B.i hS B.hasOppositeFactorPairs
  let P := D.rootPairing hS hfR
  let : P.IsCrystallographic := D.rootPairing_isCrystallographic hS hfR
  have hgadd (a : characterLattice B.S) (ha : a ∈ R ∪ {0})
      (b : characterLattice B.S) (hb : b ∈ R ∪ {0}) (hab : a + b ∈ R ∪ {0}) :
      g (a + b) ≤ g a + g b := by
    have h := hg a ha b hb hab
    rwa [DepthIndex.ord_add_ord, DepthIndex.ord_le_ord] at h
  have hg0 : 0 ≤ g 0 := by
    have h := hgadd 0 (Or.inr rfl) 0 (Or.inr rfl) (by simp)
    rw [zero_add] at h
    linarith
  have hp (a : characterLattice B.S) (ha : a ∈ R) :
      ∃ p : characterLattice B.S →+ ℤ, 0 < p a ∧ ∀ b ∈ R, p b < 0 → a + b ∈ R ∪ {0} := by
    let α : relativeRoots B.i := ⟨a, ha⟩
    let p := ((latticePairing B.S).flip (D.coroot α)).toAddMonoidHom
    refine ⟨p, ?_, fun b hb hpb => ?_⟩
    · change 0 < latticePairing B.S a (D.coroot α)
      rw [D.pair_self α]
      norm_num
    let β : relativeRoots B.i := ⟨b, hb⟩
    by_cases hab : a + b = 0
    · exact Or.inr hab
    have hval : P.pairingIn ℤ β α = p b := by
      apply Int.cast_injective (α := ℚ)
      change algebraMap ℤ ℚ (P.pairingIn ℤ β α) = ((p b : ℤ) : ℚ)
      rw [P.algebraMap_pairingIn, ← P.root_coroot_eq_pairing,
        D.rootPairing_toLinearMap, D.rootPairing_root, D.rootPairing_coroot]
      exact RelativeRootSystem.corootFunctional_rootVector B.i (D.coroot α) β
    have hne : P.root β ≠ -P.root α := by
      intro he
      have h := congrArg Subtype.val he
      change toRat b = -toRat a at h
      apply hab
      apply hS.character_toRat_injective
      rw [map_add, map_zero, h, add_neg_cancel]
    obtain ⟨root, hroot⟩ := P.root_add_root_mem_of_pairingIn_neg
      (show P.pairingIn ℤ β α < 0 by rwa [hval]) hne
    have he' := congrArg Subtype.val hroot
    change toRat root.val = toRat b + toRat a at he'
    have he : root.val = a + b := hS.character_toRat_injective (by rw [he', map_add, add_comm])
    exact Or.inl (he ▸ root.2)
  let J := (R ∪ {0} : Set (characterLattice B.S))
  let : Fintype J := (hfR.union (Set.finite_singleton 0)).fintype
  obtain ⟨I, hI, ⟨e⟩⟩ := B.isMaximalSplitTorus.1.1
  let := hI
  let := Fintype.ofFinite I
  let eC : B.S ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let A := (characterLattice.congr eC).trans (splitTorus.characterLatticeEquiv (inertiaFixedField F) I)
  have hconst (j : J) : ∃ k : J, A k.val = -A j.val := by
    have hk : -j.val ∈ R ∪ {0} := by
      rcases j.2 with hj | hj
      · exact Or.inl (RelativeRootReflectionData.neg_mem_relativeRoots B.i D hj)
      · rw [Set.mem_singleton_iff.mp hj, neg_zero]
        exact Or.inr rfl
    exact ⟨⟨-j.val, hk⟩, map_neg A.toAddMonoidHom j.val⟩
  have hnat (n : J → ℕ) (hn : ∑ j, n j • A j.val = 0) :
      0 ≤ ∑ j, (n j : ℝ) * g j.val := by
    have hs : ∑ j, n j • j.val = 0 := by
      apply A.injective
      change A.toAddMonoidHom (∑ j, n j • j.val) = A.toAddMonoidHom 0
      rw [map_sum, map_zero]
      simp_rw [map_nsmul]
      exact hn
    let l := ((Finset.univ : Finset J).toList.map fun j => List.replicate (n j) j.val).flatten
    have hmem : ∀ a ∈ l, a ∈ R ∪ {0} := by
      intro a ha
      obtain ⟨l', hl', ha'⟩ := List.mem_flatten.mp ha
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl'
      have he := (List.mem_replicate.mp ha').2
      exact he ▸ j.2
    have hls : l.sum = 0 := by
      have h := sum_map_flatten_replicate (Finset.univ : Finset J) n Subtype.val id
      simpa only [l, List.map_id, id] using h.trans hs
    have h := sum_nonneg_of_zero_sum R g hg0 hgadd hp l hmem hls
    have he := sum_map_flatten_replicate (Finset.univ : Finset J) n Subtype.val g
    change (l.map g).sum = _ at he
    rw [he] at h
    simpa only [nsmul_eq_mul] using h
  obtain ⟨t, ht⟩ := exists_coordinate_translation (fun j : J => A j.val)
    (fun j => g j.val) hconst hnat
  let v := (cocharacterRealCongr eC).symm ((splitCocharacterCoordinates (inertiaFixedField F) I).symm t)
  refine ⟨v, fun a ha => ?_⟩
  have hva : eval B.S a v = ∑ i, (A a i : ℝ) * t i := by
    rw [eval_eq_pair, ← pair_congr eC, characterRealCongr_tmul, pair_eq_sum]
    simp [v, A, characterLattice.congr_apply]
  rw [hva]
  exact ht ⟨a, ha⟩

/-- Translating the apartment point and adding the same direction to the depths preserves
the subgroup. The point and depths can be chosen so that the depths are nonnegative. -/
theorem exists_nonnegative_ordinary_depthMoyPrasad_eq
    (hT : IsTorus B.centralizer.Z) (x : B.Apartment) (g : characterLattice B.S → ℝ)
    (hg : KPApartmentData.IsDepthConcave (i := B.i) (fun a => DepthIndex.ord (g a))) :
    ∃ (y : B.Apartment) (g' : characterLattice B.S → ℝ),
      KPApartmentData.IsDepthConcave (i := B.i) (fun a => DepthIndex.ord (g' a)) ∧
      (∀ a ∈ relativeRoots B.i, 0 ≤ g' a) ∧
      B.depthMoyPrasad hT x (fun a => DepthIndex.ord (g a)) =
        B.depthMoyPrasad hT y (fun a => DepthIndex.ord (g' a)) := by
  obtain ⟨v, hv⟩ := exists_nonnegative_concave_shift B g hg
  let v' : TranslationSpace B.i := Submodule.Quotient.mk v
  let y := v' +ᵥ x
  let g' (a : characterLattice B.S) := g a + eval B.S a v
  refine ⟨y, g', ?_, fun a ha => hv a (Or.inl ha), ?_⟩
  · intro a ha b hb hab
    have h := hg a ha b hb hab
    rw [DepthIndex.ord_add_ord, DepthIndex.ord_le_ord] at h ⊢
    simp only [g', eval_add_char]
    linarith
  · have h0 : g' 0 = g 0 := by simp [g', eval_zero_char]
    unfold MaximalUnramified.BuildingData.depthMoyPrasad
    dsimp only []
    rw [h0]
    congr 1
    refine iSup_congr fun a => ?_
    simp only [KPApartmentData.depthFiltration_ord, y, KPApartmentData.filtration_vadd,
      g', v', rootForm_mk, add_sub_cancel_right]

end Langlands.Geometry.Building
