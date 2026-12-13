import Langlands.Representation.RealReductive.CartanWeylPairingLocalization
import Langlands.Representation.RealReductive.ConnectedCartanCommutativity
import Langlands.Representation.RealReductive.CompactCartanConjugacy
import Langlands.Representation.RealReductive.CartanZeroReductive
import Langlands.Representation.RealReductive.CartanAdaptedPositiveSystem

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

open Set
open private conjSubalgebra_mul from Langlands.Representation.RealReductive.CartanFrameCompact

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
    [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G)

/-- Pairwise inequivalent θ-stable representatives covering the regular locus. -/
def IsWeylCartanFamily {r : ℕ} (b : Fin r → LieSubalgebra ℝ R.lieAlgebra) : Prop :=
  (∀ i, R.IsThetaStableCartan (b i)) ∧
  (∀ (i j : Fin r) (g : R.zeroGroup),
    (R.cartanSubgroup (b i)).map (MulAut.conj g).toMonoidHom = R.cartanSubgroup (b j) → i = j) ∧
  (⋃ i, R.cartanRegularConjugates (b i)) = {g : R.zeroGroup | R.IsRegular (g : G)}

variable {t : LieSubalgebra ℝ R.lieAlgebra}

/-- On a full group, split rank zero for a θ-stable Cartan implies compactness. -/
theorem isCompactCartan_of_splitRank_zero (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan t) (hz : R.splitRank t = 0) : R.IsCompactCartan t := by
  refine ⟨ht.1, fun X hX => ?_⟩
  obtain ⟨K, Y, hK, hY, he⟩ := exists_cartan_compact_add_split ht ⟨X, hX⟩
  have hy : (Y : R.lieAlgebra) ∈ R.lieSplitComponent := by
    rw [R.lieSplitComponent_eq_cartan_inf_pSpace (h := t) ⟨ht, hz⟩]
    exact ⟨Y.property, hY⟩
  have hy0 : Y = 0 := Subtype.ext
    (R.eq_zero_of_mem_lieSplitComponent_of_exp_mem hI hy (by rw [h₀]; trivial))
  rw [hy0, add_zero] at he
  rw [he] at hK
  exact hK

variable [ConnectedSpace G]

/-- A θ-stable Cartan can be retained when choosing representatives. -/
theorem exists_weylCartanFamily (ht : R.IsThetaStableCartan t) :
    ∃ (r : ℕ) (b : Fin r → LieSubalgebra ℝ R.lieAlgebra),
      R.IsWeylCartanFamily b ∧ ∃ i, b i = t := by
  classical
  have hI := R.isInnerType_of_connectedSpace
  obtain ⟨U, hU, hrep⟩ := R.exists_finset_cartanSubalgebra_conj hI
  choose k hk using fun i : ↥U => R.exists_thetaStableCartan_conj hI (hU i i.property)
  let b (i : ↥U) := R.conjSubalgebra (k i : G) i
  let S := insert (R.cartanRegularConjugates t)
    (Finset.univ.image (fun i : ↥U => R.cartanRegularConjugates (b i)))
  have hm : R.cartanRegularConjugates t ∈ S := Finset.mem_insert_self _ _
  have hmem (i : ↥S) : ∃ a, R.IsThetaStableCartan a ∧ R.cartanRegularConjugates a = i.val := by
    rcases Finset.mem_insert.mp i.property with hi | hi
    · exact ⟨_, ht, hi.symm⟩
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi
    exact ⟨_, hk j, hj⟩
  let p : ↥S := ⟨R.cartanRegularConjugates t, hm⟩
  choose a ha he using hmem
  let c (i : ↥S) := if i = p then t else a i
  have hc (i : ↥S) : R.IsThetaStableCartan (c i) ∧ R.cartanRegularConjugates (c i) = i.val := by
    by_cases h : i = p
    · subst i
      simp only [c, ite_true]
      exact ⟨ht, rfl⟩
    · simp only [c, ite_eq_right h]
      exact ⟨ha i, he i⟩
  let e := (Fintype.equivFin ↥S).symm
  refine ⟨_, fun i => c (e i), ⟨fun i => (hc (e i)).1, ?_, ?_⟩, e.symm p, ?_⟩
  · intro i j g hg
    apply e.injective
    apply Subtype.ext
    rw [← (hc (e i)).2, ← (hc (e j)).2]
    exact R.cartanRegularConjugates_eq_of_map_cartanSubgroup g hg
  · ext g
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨i, x, s, hs, rfl⟩
      simpa only [mem_ofPred_eq, Subgroup.coe_mul, Subgroup.coe_inv, inv_inv] using
        (R.isRegular_conjugate_iff (x : G)⁻¹ (s : G)).mpr hs
    · intro hg
      let a₀ := R.fixedSubalgebra (g : G)
      obtain ⟨i, hi, y, hy⟩ := hrep a₀ (R.isCartanSubalgebra_fixedSubalgebra_of_innerType hI hg)
      let j : ↥U := ⟨i, hi⟩
      let z := k j * y
      have hm' : (R.cartanSubgroup a₀).map (MulAut.conj z).toMonoidHom =
          R.cartanSubgroup (b j) := by
        rw [← R.cartanSubgroup_conjSubalgebra]
        change R.cartanSubgroup (R.conjSubalgebra ((k j : G) * (y : G)) a₀) = _
        rw [conjSubalgebra_mul, hy]
      let s : ↥S := ⟨R.cartanRegularConjugates (b j), Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)⟩
      refine ⟨e.symm s, ?_⟩
      dsimp only
      rw [e.apply_symm_apply, (hc s).2]
      change g ∈ R.cartanRegularConjugates (b j)
      rw [← R.cartanRegularConjugates_eq_of_map_cartanSubgroup z hm']
      exact ⟨1, ⟨g, R.mem_cartanSubgroup_fixedSubalgebra g⟩, hg, by simp⟩
  · simp [c]

theorem exists_weylCartanFamily_of_compact (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsCompactCartan t) :
    ∃ (r : ℕ) (b : Fin r → LieSubalgebra ℝ R.lieAlgebra), R.IsWeylCartanFamily b ∧
      ∃ i, b i = t ∧ ∀ j, j ≠ i → 0 < R.splitRank (b j) := by
  obtain ⟨r, b, hb, i, rfl⟩ := R.exists_weylCartanFamily ht.isThetaStableCartan
  refine ⟨r, b, hb, i, rfl, fun j hji => Nat.pos_of_ne_zero fun hz => ?_⟩
  have hj := R.isCompactCartan_of_splitRank_zero hI h₀ (hb.1 j) hz
  obtain ⟨k, hk⟩ := R.exists_conjSubalgebra_eq_of_isCompactCartan hj ht
  let g : R.zeroGroup := ⟨k, by rw [h₀]; trivial⟩
  apply hji
  apply hb.2.1 j i g
  rw [← R.cartanSubgroup_conjSubalgebra, show R.conjSubalgebra (g : G) (b j) = b i from hk]

theorem exists_weylCartanFamily_of_no_compact (hI : R.IsInnerType) (h₀ : R.zeroGroup = ⊤)
    (hnc : ¬ ∃ t : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan t) :
    ∃ (r : ℕ) (b : Fin r → LieSubalgebra ℝ R.lieAlgebra), R.IsWeylCartanFamily b ∧
      ∀ i, 0 < R.splitRank (b i) := by
  obtain ⟨X, hX⟩ := LieAlgebra.exists_isCartanSubalgebra_engel (K := ℝ) (L := R.lieAlgebra)
  obtain ⟨_, ht⟩ := R.exists_thetaStableCartan_conj hI hX
  obtain ⟨r, b, hb, _⟩ := R.exists_weylCartanFamily ht
  exact ⟨r, b, hb, fun i => Nat.pos_of_ne_zero fun hz =>
    hnc ⟨_, R.isCompactCartan_of_splitRank_zero hI h₀ (hb.1 i) hz⟩⟩

end Langlands.RealReductive.RealReductiveGroup
