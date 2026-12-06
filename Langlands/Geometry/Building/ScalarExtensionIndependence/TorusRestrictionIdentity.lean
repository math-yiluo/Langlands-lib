import Langlands.Geometry.Building.RootValueTorusRestriction
import Langlands.GroupScheme.Rational.RootFiniteness

/-! # Restriction of a root datum valuation along the identity of its torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} [IsAffineHom G.X.hom] [Mono i.hom.hom.left]
  {φ : RootFunctionFamily T G} [Smooth G.X.hom]

omit [Mono i.hom.hom.left] [Smooth G.X.hom] in
/-- The indivisible roots in the positive multiples of a root `α` consist of `α` alone. -/
theorem semigroupIndivisibleRoots_cyclicTail_id (hT : IsSplitTorus T.toGrp)
    {α : characterLattice T} (hα : α ∈ relativeRoots i) :
    RelativeRoot.semigroupIndivisibleRoots i
        (RelativeRoot.characterSemigroupPreimage (𝟙 T) (RelativeRoot.cyclicTail α 1)) =
      {α} := by
  have : HasUniqueDiv (TensorProduct ℤ ℚ (characterLattice T)) := HasUniqueDiv.of_module_rat _
  have : IsAddTorsionFree (characterLattice T) :=
    hT.character_toRat_injective.isAddTorsionFree Langlands.LinearAlgebra.RationalSpan.toRat
  have hα0 : α ≠ 0 := hα.1
  ext b
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨n, _, hn0, hnb⟩, hind⟩
    change n • α = 𝟙 T ≫ b at hnb
    rw [Category.id_comp] at hnb
    by_contra hne
    have hn1 : 1 < n := by
      rcases Nat.lt_or_ge 1 n with h | h
      · exact h
      · exfalso
        have : n = 1 := by omega
        subst this
        exact hne (by rw [← hnb, one_smul])
    exact hind α hα ⟨1, le_rfl, Nat.one_pos, by
      change 1 • α = 𝟙 T ≫ α
      rw [one_smul, Category.id_comp]⟩ n hn1 hnb
  · intro hb
    rw [hb]
    refine ⟨hα, ⟨1, le_rfl, Nat.one_pos, by
      change 1 • α = 𝟙 T ≫ α
      rw [one_smul, Category.id_comp]⟩, ?_⟩
    rintro c _ ⟨n, _, hn0, hnc⟩ m hm hmc
    change n • α = 𝟙 T ≫ c at hnc
    rw [Category.id_comp] at hnc
    subst hnc
    rw [smul_smul] at hmc
    have hk : m * n - 1 ≠ 0 := by
      have : 1 < m * n := one_lt_mul_of_lt_of_le hm hn0
      omega
    have h0 : (m * n - 1) • α = 0 := by
      have h2 : (m * n - 1) • α + α = α := by
        rw [← succ_nsmul, Nat.sub_add_cancel (by
          have : 1 < m * n := one_lt_mul_of_lt_of_le hm hn0
          omega), hmc]
      exact add_eq_right.mp h2
    exact hα0 (eq_of_nsmul_eq_nsmul_of_addCommute hk (AddCommute.zero_right α) (h0.trans (smul_zero _).symm))

/-- **Restriction along the identity.** The canonical lower root function family of a root
datum valuation, for the identity of its torus, is the valuation itself. -/
theorem torusRestrictedRootFunctionFamily_id
    (hT : IsSplitTorus T.toGrp) (hE : RelativeRoot.HasOppositeFactorPairs i)
    (hφ : IsRootDatumValuation i φ) :
    torusRestrictedRootFunctionFamily hT hT hE hφ (𝟙 T) = φ := by
  have hid : CommGroupScheme.groupHom (𝟙 T) ≫ i = i := by
    change 𝟙 T.toGrp ≫ i = i
    exact Category.id_comp i
  apply RootFunctionFamily.ext
  intro α g
  by_cases hα : α ∈ relativeRoots i
  · have hα' : α ∈ relativeRoots (CommGroupScheme.groupHom (𝟙 T) ≫ i) := by rw [hid]; exact hα
    by_cases hg : g ∈ rootGroupPoints i α
    · have hg' : g ∈ rootGroupPoints (CommGroupScheme.groupHom (𝟙 T) ≫ i) α := by
        rw [hid]; exact hg
      by_cases hg1 : g = 1
      · subst hg1
        rw [torusRestrictedRootFunctionFamily_one, (hφ.eq_top_iff α hα 1 hg).mpr rfl]
      · have hfin : φ α g ≠ ⊤ := fun h => hg1 ((hφ.eq_top_iff α hα g hg).mp h)
        obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.mp hfin
        have hiff : ∀ r : ℝ, (r : WithTop ℝ) ≤ torusRestrictedRootFunctionFamily hT hT hE hφ (𝟙 T) α g ↔
            (r : WithTop ℝ) ≤ φ α g := by
          intro r
          rw [le_torusRestrictedRootFunctionFamily_iff hT hT hE hφ (𝟙 T) α hα' g hg' r]
          have hcoord := mem_torusRestrictedRootDepthSubgroup_iff_coordinate_bounds
            hT hT hE hφ (𝟙 T) α hα.1 r (n := 1) (fun _ => α) (fun _ => 1)
            (fun a b _ => Subsingleton.elim a b)
            (by
              rw [semigroupIndivisibleRoots_cyclicTail_id hT hα]
              ext b
              simp only [Set.mem_range, Set.mem_singleton_iff, exists_const]
              exact eq_comm)
            (fun _ => by
              change 𝟙 T ≫ α = 1 • α
              rw [one_smul, Category.id_comp])
            (fun _ => ⟨g, hg⟩) g
            (by
              simp [RelativeRoot.rootPointsProduct, List.ofFn_succ])
          rw [hcoord]
          simp only [Nat.cast_one, one_mul, forall_const]
        have hT' : torusRestrictedRootFunctionFamily hT hT hE hφ (𝟙 T) α g ≠ ⊤ := by
          intro h
          exact hg1 ((torusRestrictedRootFunctionFamily_eq_top_iff hT hT hE hφ (𝟙 T) α hα' g
            hg').mp h)
        obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp hT'
        rw [← hv, ← hw] at hiff ⊢
        have h1 := (hiff w).mp le_rfl
        have h2 := (hiff v).mpr le_rfl
        rw [WithTop.coe_le_coe] at h1 h2
        rw [le_antisymm h1 h2]
    · have hg' : g ∉ rootGroupPoints (CommGroupScheme.groupHom (𝟙 T) ≫ i) α := by
        rw [hid]; exact hg
      rw [torusRestrictedRootFunctionFamily_eq_top_of_not_mem hT hT hE hφ (𝟙 T) α g hg',
        hφ.eq_top_of_not_mem α hα g hg]
  · have hα' : α ∉ relativeRoots (CommGroupScheme.groupHom (𝟙 T) ≫ i) := by rw [hid]; exact hα
    rw [torusRestrictedRootFunctionFamily_eq_top_of_not_mem_roots hT hT hE hφ (𝟙 T) α hα' g,
      hφ.eq_top_of_not_mem_roots α hα g]

end Langlands.Geometry.Building
