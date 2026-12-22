import Langlands.Ngo.Counting.FullRankRefinement
import Langlands.GroupTheory.ComponentLatticeProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponentsProof
import Langlands.GroupScheme.FiniteFieldTorsorPoint.NeutralPointsProof
import Langlands.Ngo.Counting.LatticeGroupProof
import Langlands.Ngo.Counting.DiscreteLatticeProof
import Langlands.Ngo.Counting.LatticeGroupExistenceProof
import Langlands.Ngo.Counting.LatticeRefinementProof
import Langlands.Ngo.Counting.LatticeActionProof
import Langlands.Ngo.Counting.LatticeTransitionProof

/-! # Realizing a full-rank subgroup together with both refined quotients -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.GroupTheory

universe u

/-- In a finitely generated commutative group, a subgroup containing a
positive power of every element has finite index, since the quotient is a
finitely generated torsion group. -/
private theorem finiteIndex_of_pow_mem {P : Type*} [CommGroup P] [Group.FG P]
    (H : Subgroup P) (h : ∀ x : P, ∃ n : ℕ, 0 < n ∧ x ^ n ∈ H) : H.FiniteIndex := by
  apply Subgroup.finiteIndex_iff_finite_quotient.mpr
  apply CommGroup.finite_of_fg_isMulTorsion
  intro y
  obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective H y
  obtain ⟨n, hn, hx⟩ := h x
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr hx

/-- A stable subgroup of a finitely generated component lattice containing a
positive power of each lattice element is a component lattice of finite index. -/
private theorem componentLattice_of_pow_mem {P B : Type*} [CommGroup P] [CommGroup B]
    [Group.FG B] {c : P →* B} {σ : P ≃* P} {L A : Subgroup P} [Group.FG L]
    (hL : IsComponentLattice c σ L) (hAL : A ≤ L) (hσ : A.map σ.toMonoidHom = A)
    (hpow : ∀ g ∈ L, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ A) :
    IsComponentLattice c σ A ∧ (A.subgroupOf L).FiniteIndex := by
  refine ⟨⟨?_, hσ, ?_⟩, ?_⟩
  · have : IsMulTorsionFree L := hL.1
    exact (Subgroup.inclusion_injective hAL).isMulTorsionFree _
  · -- A power of each component lifts to `L`, and a further power of the lift lies in `A`.
    apply finiteIndex_of_pow_mem
    intro b
    obtain ⟨x, hx, he⟩ := (L.map c).pow_index_mem b
    obtain ⟨n, hn, hxn⟩ := hpow x hx
    refine ⟨(L.map c).index * n, Nat.mul_pos (Nat.pos_of_ne_zero hL.2.2.index_ne_zero) hn,
      x ^ n, hxn, ?_⟩
    rw [map_pow, he, pow_mul]
  · apply finiteIndex_of_pow_mem
    intro x
    obtain ⟨n, hn, hx⟩ := hpow x x.property
    exact ⟨n, hn, Subgroup.mem_subgroupOf.mpr hx⟩

/-- Realize a full-rank Frobenius-stable subgroup of the geometric lattice by
a discrete subgroup, represent both refined quotients and descend the action. -/
theorem fullRankRefinement : FullRankRefinementStatement.{u} := by
  intro k _ _ G Q _ _ _ _ L q hq X Y _ _ _ a π hstab hπ A hAL hAσ hpow
  -- The geometric lattice is a finitely generated component lattice.
  obtain ⟨hc, -, _, ρ, -, hρ, -⟩ := pointComponents k G
  obtain ⟨-, -, ht, -⟩ := neutralPoint k G
  let φ := FiniteField.geometricFrobenius k (AlgebraicClosure k)
  have heq : ∀ x, componentProjection k G (geometricFrobeniusOnPoints k G.toGrp x) =
      ρ φ (componentProjection k G x) := hρ φ
  obtain ⟨-, -, -, -, -, -, hQ⟩ := latticeGroup k G L Q q hq
  have hL : IsComponentLattice (componentProjection k G)
      (geometricFrobeniusOnPoints k G.toGrp) L.points := hQ.mp inferInstance
  obtain ⟨hfg, -⟩ := (componentLattice.{_, _, 0} (geometricPoints k G) (componentGroup k G)
    (geometricFrobeniusOnPoints k G.toGrp) (ρ φ) (componentProjection k G) hc heq ht).2
    L.points hL
  have : Group.FG L.points := hfg
  -- The subgroup `A` is a component lattice of finite index, realized by `L'`.
  obtain ⟨hA, hidx⟩ := componentLattice_of_pow_mem hL hAL hAσ hpow
  obtain ⟨L', hpoints⟩ := (discreteLattice k G).1 A hA
  rw [← hpoints] at hA hidx hAL
  -- Represent the group quotient and the orbit quotient by `L'`.
  obtain ⟨Q', q', hQ'type, hQ'compact, hq'⟩ := latticeGroupExistence k G L' hA
  have := hQ'type
  obtain ⟨⟨Y', π', hπ'⟩, compare⟩ := latticeRefinement k G L' L hAL hidx X Y a π hstab hπ
  obtain ⟨⟨r, hr, -⟩, props⟩ := compare Y' π' hπ'
  obtain ⟨hrf, -, -, hYcompact, hYtype, hsep⟩ := props r hr
  -- Descend the action to both quotients and compare them through `f`.
  obtain ⟨b', hb', -⟩ := latticeAction.{u, 0} k G Q' L' q' hq' X Y' a π' hstab hπ'
  obtain ⟨b₀, hb₀, -⟩ := latticeAction.{u, 0} k G Q L q hq X Y a π hstab hπ
  obtain ⟨⟨f, hf, -⟩, transition⟩ := latticeTransition k G Q' Q L' L hAL hidx q' q hq' hq
  obtain ⟨hff, hfe, hfs, -, hact⟩ := transition f hf
  have compat : ∀ b : SchemeAction Q.toGrp Y, IsActionMap a b q π →
      IsActionMap b' b f r ∧ IsKernelTorsor b' f r := fun b hb =>
    hact X Y' Y a b' b π' π r hstab hπ' hπ hb' hb hr
  exact ⟨L', hpoints, hidx, Q', q', f, Y', π', r, b', hQ'type, hQ'compact, hq', hf, hff, hfe,
    hfs, hYtype inferInstance, hYcompact inferInstance, hπ', hr, hrf, hsep, hb',
    (compat b₀ hb₀).2, fun b hb => (compat b hb).1⟩

end Langlands.Ngo.Counting
