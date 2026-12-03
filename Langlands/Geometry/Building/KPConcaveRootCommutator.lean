import Langlands.Geometry.Building.KPConcaveMoyPrasadProduct
import Langlands.Geometry.Building.ChamberPositiveCollection
import Langlands.GroupScheme.Rational.ClosedRootSubsetAdditiveClosure

/-! # Concavity and the commutator bound for root filtrations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.LinearAlgebra.RationalSpan
open scoped CategoryTheory.MonObj TensorProduct commutatorElement

namespace Langlands.Geometry.Building.KPApartmentData

private theorem le_sum_of_rootPairing {J V W : Type*} [Finite J]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (P : RootPairing J ℚ V W) [P.IsCrystallographic] (f : V → DepthIndex)
    (hf : ∀ a ∈ Set.range P.root ∪ {0}, ∀ b ∈ Set.range P.root ∪ {0},
      a + b ∈ Set.range P.root ∪ {0} → f (a + b) ≤ f a + f b)
    (L : Multiset V) (hne : L ≠ 0) (hL : ∀ a ∈ L, a ∈ Set.range P.root ∪ {0})
    (hs : L.sum ∈ Set.range P.root ∪ {0}) :
    f L.sum ≤ (L.map f).sum := by
  classical
  induction L using Multiset.strongInductionOn with
  | ih L ih =>
    have hremove : ∃ a ∈ L, L.sum - a ∈ Set.range P.root ∪ {0} := by
      rcases hs with ⟨j, hj⟩ | hzero
      · have hpos : 0 < (L.map (P.coroot' j)).sum := by
          rw [← map_multiset_sum, ← hj]
          simp
        obtain ⟨a, ha, hapos⟩ : ∃ a ∈ L, 0 < P.coroot' j a := by
          by_contra! h
          have hnonpos : (L.map (P.coroot' j)).sum ≤ 0 := by
            apply Multiset.sum_nonneg (α := ℚᵒᵈ)
            intro r hr
            obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hr
            exact h a ha
          exact (not_lt_of_ge hnonpos) hpos
        refine ⟨a, ha, ?_⟩
        by_cases heq : a = L.sum
        · exact Or.inr (by simp [heq])
        rcases hL a ha with ⟨i, hi⟩ | hazero
        · have hij : i ≠ j := by
            intro hij
            exact heq (hi.symm.trans (hij ▸ hj))
          have hpair : 0 < P.pairingIn ℤ i j := by
            have hp : (0 : ℚ) < P.pairing i j := by
              simpa only [← hi, P.root_coroot'_eq_pairing] using hapos
            exact_mod_cast (show (0 : ℚ) < (P.pairingIn ℤ i j : ℚ) by
              change 0 < algebraMap ℤ ℚ (P.pairingIn ℤ i j)
              rwa [P.algebraMap_pairingIn])
          left
          rw [← hj, ← hi, ← neg_sub, RootPairing.neg_mem_range_root_iff]
          exact P.root_sub_root_mem_of_pairingIn_pos hpair hij
        · have ha0 : a = 0 := hazero
          simp [ha0] at hapos
      · obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have hs0 : L.sum = 0 := hzero
        refine ⟨a, ha, ?_⟩
        rw [hs0, zero_sub]
        rcases hL a ha with h | h
        · exact Or.inl ((P.neg_mem_range_root_iff).mpr h)
        · have ha0 : a = 0 := h
          exact Or.inr (by simp [ha0])
    obtain ⟨a, ha, hsub⟩ := hremove
    have hcons := Multiset.cons_erase ha
    by_cases htail : L.erase a = 0
    · rw [htail] at hcons
      rw [← hcons]
      simp
    have hsum : a + (L.erase a).sum = L.sum := by
      rw [← Multiset.sum_cons, hcons]
    have htailSum : (L.erase a).sum ∈ Set.range P.root ∪ {0} := by
      rw [show (L.erase a).sum = L.sum - a by
        exact eq_sub_iff_add_eq.mpr (by simpa only [add_comm] using hsum)]
      exact hsub
    have hind := ih (L.erase a) (Multiset.erase_lt.mpr ha) htail
      (fun b hb => hL b (Multiset.mem_of_mem_erase hb)) htailSum
    calc
      f L.sum = f (a + (L.erase a).sum) := by rw [hsum]
      _ ≤ f a + f (L.erase a).sum := hf a (hL a ha) _ htailSum (hsum ▸ hs)
      _ ≤ f a + ((L.erase a).map f).sum := add_le_add_right hind _
      _ = (L.map f).sum := by rw [← Multiset.sum_cons, ← Multiset.map_cons, hcons]

variable {k : Type u} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] [IsAffineHom G.X.hom]

/-- Binary concavity bounds the depth of a root that is a positive integral combination of
 two roots, by the root subtraction argument of KP Lemma 7.3.2(2). -/
theorem IsDepthConcave.le_nsmul_add_nsmul (hT : IsSplitTorus S.toGrp)
    (hRoots : HasRelativeRootSystem i) {f : characterLattice S → DepthIndex}
    (hf : IsDepthConcave (i := i) f) {a b : characterLattice S}
    (ha : a ∈ relativeRoots i) (hb : b ∈ relativeRoots i) {p q : ℕ} (hp : 0 < p)
    (hab : p • a + q • b ∈ relativeRoots i) :
    f (p • a + q • b) ≤ p • f a + q • f b := by
  classical
  obtain ⟨J, hJ, P, _, hcr, _, hroots, _, _⟩ := hRoots
  let := hJ
  let := hcr
  let fr : relativeRootSpan i → DepthIndex := fun y =>
    if h : ∃ χ : characterLattice S, toRat χ = y.val then f h.choose else 0
  have hfr {y : relativeRootSpan i} {χ : characterLattice S} (hχ : toRat χ = y.val) :
      fr y = f χ := by
    have h : ∃ ψ : characterLattice S, toRat ψ = y.val := ⟨χ, hχ⟩
    dsimp only [fr]
    rw [dite_eq_left h]
    exact congrArg f (hT.character_toRat_injective (h.choose_spec.trans hχ.symm))
  have hroot (y : relativeRootSpan i) (χ : characterLattice S) (hχ : toRat χ = y.val) :
      y ∈ Set.range P.root ↔ χ ∈ relativeRoots i := by
    constructor
    · intro hy
      obtain ⟨ψ, hψ, hψy⟩ := hroots ▸
        (show y.val ∈ Subtype.val '' Set.range P.root from ⟨y, hy, rfl⟩)
      rwa [← hT.character_toRat_injective (hψy.trans hχ.symm)]
    · intro hmem
      obtain ⟨z, hz, hzy⟩ := hroots.symm ▸
        (show y.val ∈ toRat '' relativeRoots i from ⟨χ, hmem, hχ⟩)
      exact (Subtype.ext hzy : z = y) ▸ hz
  have hunion (y : relativeRootSpan i) (χ : characterLattice S) (hχ : toRat χ = y.val) :
      y ∈ Set.range P.root ∪ {0} ↔ χ ∈ relativeRoots i ∪ {0} := by
    rw [Set.mem_union, Set.mem_union, hroot y χ hχ, Set.mem_singleton_iff, Set.mem_singleton_iff]
    exact or_congr_right ⟨fun h => hT.character_toRat_injective
      (by rw [hχ, h, map_zero]; rfl), fun h => Subtype.ext (by rw [← hχ, h, map_zero]; rfl)⟩
  have hlift (y : relativeRootSpan i) (hy : y ∈ Set.range P.root ∪ {0}) :
      ∃ χ : characterLattice S, toRat χ = y.val := by
    rcases hy with hy | hy
    · obtain ⟨χ, _, hχ⟩ := hroots ▸
        (show y.val ∈ Subtype.val '' Set.range P.root from ⟨y, hy, rfl⟩)
      exact ⟨χ, hχ⟩
    · have h : y = 0 := hy
      exact ⟨0, by rw [h, map_zero]; rfl⟩
  have hfrConcave (y : relativeRootSpan i) (hy : y ∈ Set.range P.root ∪ {0})
      (z : relativeRootSpan i) (hz : z ∈ Set.range P.root ∪ {0})
      (hyz : y + z ∈ Set.range P.root ∪ {0}) : fr (y + z) ≤ fr y + fr z := by
    obtain ⟨χ, hχ⟩ := hlift y hy
    obtain ⟨ψ, hψ⟩ := hlift z hz
    have hsum : toRat (χ + ψ) = (y + z).val := by rw [map_add, hχ, hψ]; rfl
    rw [hfr hsum, hfr hχ, hfr hψ]
    exact hf _ ((hunion _ _ hχ).mp hy) _ ((hunion _ _ hψ).mp hz)
      ((hunion _ _ hsum).mp hyz)
  let y : relativeRootSpan i := ⟨toRat a, toRat_mem_ratSpan ha⟩
  let z : relativeRootSpan i := ⟨toRat b, toRat_mem_ratSpan hb⟩
  let L := Multiset.replicate p y + Multiset.replicate q z
  have hsum : L.sum = p • y + q • z := by simp [L]
  have hratSum : toRat (p • a + q • b) = L.sum.val := by
    rw [hsum, map_add, map_nsmul, map_nsmul]
    rfl
  have hne : L ≠ 0 := by
    intro h
    have hc := congrArg Multiset.card h
    simp [L] at hc
    omega
  have hL (w : relativeRootSpan i) (hw : w ∈ L) : w ∈ Set.range P.root ∪ {0} := by
    rcases Multiset.mem_add.mp hw with hw | hw
    · rw [Multiset.eq_of_mem_replicate hw]
      exact Or.inl ((hroot y a rfl).mpr ha)
    · rw [Multiset.eq_of_mem_replicate hw]
      exact Or.inl ((hroot z b rfl).mpr hb)
  have h := le_sum_of_rootPairing P fr hfrConcave L hne hL
    (Or.inl ((hroot _ _ hratSum).mpr hab))
  rw [hfr hratSum] at h
  simpa only [L, Multiset.map_add, Multiset.map_replicate, Multiset.sum_add,
    Multiset.sum_replicate, hfr (y := y) (χ := a) rfl, hfr (y := z) (χ := b) rfl] using h

variable {ω : kˣ → ℝ} (D : KPApartmentData i ω)

/-- At a real depth `t`, comparison with `ord t` gives an inclusion into the augmented filtration. -/
theorem filtration_le_depthFiltration (x : D.Apartment) (a : characterLattice S)
    {d : DepthIndex} {t : ℝ} (h : d ≤ DepthIndex.ord t) :
    D.filtration x a t ≤ D.depthFiltration x a d := by
  induction d using DepthIndex.ind with
  | ord r =>
    rw [depthFiltration_ord]
    exact D.filtration_antitone x a (DepthIndex.ord_le_ord.mp h)
  | strict r =>
    rw [depthFiltration_strict]
    exact D.filtration_le_filtrationPlus x a (DepthIndex.strict_le_ord.mp h)
  | top => exact (DepthIndex.not_top_le_ord t h).elim

/-- A nonidentity element of a root filtration has a finite real value satisfying the
 augmented depth bound. -/
theorem exists_value_of_mem_depthFiltration {x : D.Apartment} {a : characterLattice S}
    (ha : a ∈ relativeRoots i) {d : DepthIndex} {g : rationalPoints G}
    (hg : g ∈ D.depthFiltration x a d) (hg1 : g ≠ 1) :
    ∃ t : ℝ, g ∈ rootGroupPoints i a ∧ x.val a g = t ∧ d ≤ DepthIndex.ord t := by
  induction d using DepthIndex.ind with
  | ord r =>
    rw [depthFiltration_ord] at hg
    obtain ⟨t, ht⟩ := exists_val_eq_coe x ha hg.1 hg1
    have h := hg.2
    rw [ht, WithTop.coe_le_coe] at h
    exact ⟨t, hg.1, ht, DepthIndex.ord_le_ord.mpr h⟩
  | strict r =>
    rw [depthFiltration_strict, mem_filtrationPlus] at hg
    obtain ⟨t, ht⟩ := exists_val_eq_coe x ha hg.1 hg1
    have h := hg.2
    rw [ht, WithTop.coe_lt_coe] at h
    exact ⟨t, hg.1, ht, DepthIndex.strict_le_ord.mpr h⟩
  | top =>
    rw [depthFiltration_top] at hg
    exact (hg1 (Subgroup.mem_bot.mp hg)).elim

/-- Augmented root filtrations lie in their root groups. -/
theorem depthFiltration_le_rootGroupPoints (x : D.Apartment) (a : characterLattice S)
    (d : DepthIndex) : D.depthFiltration x a d ≤ rootGroupPoints i a := by
  induction d using DepthIndex.ind with
  | ord r => rw [depthFiltration_ord]; exact fun _ h => h.1
  | strict r => rw [depthFiltration_strict]; exact D.filtrationPlus_le_rootGroupPoints x a r
  | top => rw [depthFiltration_top]; exact bot_le

/-- V3 for concave functions with ordinary, strict and infinite values. -/
theorem depthFiltration_commutator_le (hT : IsSplitTorus S.toGrp)
    (hRoots : HasRelativeRootSystem i) (x : D.Apartment)
    {f : characterLattice S → DepthIndex} (hf : IsDepthConcave (i := i) f)
    {a b : characterLattice S} (ha : a ∈ relativeRoots i) (hb : b ∈ relativeRoots i)
    (hnon : ∀ t : ℝ, 0 < t → ((1 : ℝ) ⊗ₜ[ℤ] b : Vstar S) ≠ -(t • (1 : ℝ) ⊗ₜ[ℤ] a)) :
    ⁅D.depthFiltration x a (f a), D.depthFiltration x b (f b)⁆ ≤
      ⨆ (p : ℕ) (q : ℕ) (_ : 0 < p) (_ : 0 < q)
        (_ : p • a + q • b ∈ relativeRoots i),
        D.depthFiltration x (p • a + q • b) (f (p • a + q • b)) := by
  apply Subgroup.commutator_le.mpr
  intro u hu v hv
  by_cases hu1 : u = 1
  · simpa only [hu1, commutatorElement_one_left] using Subgroup.one_mem _
  by_cases hv1 : v = 1
  · simpa only [hv1, commutatorElement_one_right] using Subgroup.one_mem _
  obtain ⟨r, hur, hru, hfa⟩ := D.exists_value_of_mem_depthFiltration ha hu hu1
  obtain ⟨s, hvs, hsv, hfb⟩ := D.exists_value_of_mem_depthFiltration hb hv hv1
  have hu' : u ∈ D.filtration x a r := ⟨hur, hru.ge⟩
  have hv' : v ∈ D.filtration x b s := ⟨hvs, hsv.ge⟩
  refine (D.filtration_commutator_le x ha hb hnon r s).trans ?_
    (Subgroup.commutator_mem_commutator hu' hv')
  gcongr with p q hp hq hab
  apply D.filtration_le_depthFiltration
  calc
    f (p • a + q • b) ≤ p • f a + q • f b := hf.le_nsmul_add_nsmul hT hRoots ha hb hp hab
    _ ≤ p • DepthIndex.ord r + q • DepthIndex.ord s := by gcongr
    _ = DepthIndex.ord (p * r + q * s) := by
      simp only [← DepthIndex.ordAddMonoidHom_apply, ← map_nsmul, ← map_add, nsmul_eq_mul]

end Langlands.Geometry.Building.KPApartmentData
