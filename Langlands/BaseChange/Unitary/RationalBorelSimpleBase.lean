import Langlands.BaseChange.Unitary.RationalBorelRootCoordinates
import Langlands.GroupScheme.Rational.MaximalSplitNonmultipliableBase

/-! # The nonmultipliable base in Borel coordinates -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.MaximalSplitSubgroup
open Langlands.LinearAlgebra Langlands.LinearAlgebra.RationalSpan
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Mono D.splitInclusion.hom.hom.left := D.isMaximalSplitTorus_splitInclusion.1.mono

variable (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
  (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
    M.borelMap)

include hν hP in
theorem indexed_positive (j : Fin R.count) : D.positiveRoots j ∈
    positiveRelativeRoots D.splitInclusion ν := by
  apply (D.mem_borelSplitRoots_iff ν hν hP _).mp
  exact (D.positiveRoots_complete _).mpr (.inl ⟨j, rfl⟩)

include hν hP in
theorem indexed_nonmultipliable (j : Fin R.count) :
    (2 : ℤ) • D.positiveRoots j ∉ relativeRoots D.splitInclusion := by
  intro h
  apply D.nonmultipliable j
  rw [two_nsmul, ← two_zsmul]
  apply (D.mem_borelSplitRoots_iff ν hν hP _).mpr
  refine ⟨h, ?_⟩
  have hj := (D.indexed_positive ν hν hP j).2
  rw [map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  exact mul_pos (by decide) hj

include hν hP in
private theorem index_of_positive {α : characterLattice D.split}
    (ha : α ∈ positiveRelativeRoots D.splitInclusion ν)
    (hn : (2 : ℤ) • α ∉ relativeRoots D.splitInclusion) : ∃ j, α = D.positiveRoots j := by
  rcases (D.positiveRoots_complete _).mp ((D.mem_borelSplitRoots_iff ν hν hP α).mpr ha)
    with h | ⟨j, _, _, hj⟩
  · exact h
  · apply False.elim ∘ hn
    rw [two_zsmul, ← two_nsmul, hj]
    exact (D.indexed_positive ν hν hP j).1

include hν hP in
private theorem indexed_mem_simpleChars {J : Type u} [Finite J]
    (P : RootPairing J ℚ (relativeRootSpan D.splitInclusion)
      (Module.Dual ℚ (relativeRootSpan D.splitInclusion)))
    [P.IsCrystallographic] [P.IsRootSystem]
    (hr : Subtype.val '' Set.range P.root = toRat '' relativeRoots D.splitInclusion)
    {i : Fin R.count} (hi : i ∈ R.simple) :
    D.positiveRoots i ∈ simpleChars P D.isSplitTorus_split hr ν hν := by
  let t := D.isSplitTorus_split
  obtain ⟨r, hr'⟩ := exists_rootChar_eq P t hr (D.indexed_positive ν hν hP i).1
  have hn : r ∈ nonmultipliableIndices P := by
    rw [mem_nonmultipliableIndices_iff_rootChar P t hr, hr']
    exact D.indexed_nonmultipliable ν hν hP i
  refine (mem_simpleChars P t hr ν hν).mpr ⟨⟨r, hn⟩, ?_, hr'⟩
  unfold simpleBase
  rw [mem_nonmultipliableBase_support_iff]
  constructor
  · change 0 < RelativeRootSystem.corootFunctional D.splitInclusion ν (P.root r)
    rw [corootFunctional_root P t hr, hr']
    exact_mod_cast (D.indexed_positive ν hν hP i).2
  have hind (x : nonmultipliableIndices P)
      (hx : 0 < RelativeRootSystem.corootFunctional D.splitInclusion ν (P.root x.val)) :
      ∃ j, rootChar P t hr x.val = D.positiveRoots j := by
    rw [corootFunctional_root P t hr] at hx
    exact D.index_of_positive ν hν hP ⟨rootChar_mem P t hr _, by exact_mod_cast hx⟩
      ((mem_nonmultipliableIndices_iff_rootChar P t hr _).mp x.property)
  intro x hx y hy he
  obtain ⟨j, hj⟩ := hind x hx
  obtain ⟨l, hl⟩ := hind y hy
  exfalso
  apply (R.simple_iff i).mp hi
  refine ⟨j, l, ?_⟩
  have ha : D.positiveRoots i = D.positiveRoots j + D.positiveRoots l := by
    apply t.character_toRat_injective
    rw [← hr', ← hj, ← hl, map_add, toRat_rootChar, toRat_rootChar, toRat_rootChar]
    exact congrArg Subtype.val (show P.root r = P.root x.val + P.root y.val from he)
  simpa only [map_add, characterCoordinates_positiveRoots] using congrArg D.characterCoordinates ha

include D in
/-- An integral point in the relative interior of the wall indexed by `i`. -/
theorem exists_simple_wall {i : Fin R.count} (hi : i ∈ R.simple) :
    ∃ τ : T.Lattice, R.root i τ = 0 ∧ ∀ j, j ≠ i → 0 < R.root j τ := by
  obtain ⟨ν, hν, hP⟩ := D.exists_borelCocharacter
  obtain ⟨J, hJ, P, hRS, hCr, -, hr, -, -⟩ := relativeRootSystem k M.group M.reductive
    D.split D.splitInclusion D.isMaximalSplitTorus_splitInclusion
  let t := D.isSplitTorus_split
  obtain ⟨ξ, hξ, hpos⟩ := exists_separating_cocharacter P t hr ν hν
    (D.indexed_mem_simpleChars ν hν hP P hr hi)
  have hcl : ∀ x ∈ AddSubmonoid.closure (simpleChars P t hr ν hν : Set _),
      0 ≤ latticePairing D.split x ν ∧ 0 ≤ latticePairing D.split x ξ ∧
      (latticePairing D.split x ξ = 0 → ∃ m : ℤ, x = m • D.positiveRoots i) := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      refine ⟨(simpleChars_pos P t hr ν hν hx).le, ?_⟩
      by_cases he : x = D.positiveRoots i
      · subst x
        exact ⟨hξ.ge, fun _ => ⟨1, (one_smul ℤ _).symm⟩⟩
      · exact ⟨(hpos _ hx he).le, fun h => ((hpos _ hx he).ne' h).elim⟩
    | zero =>
      simp only [map_zero, LinearMap.zero_apply, le_refl, true_and]
      exact fun _ => ⟨0, (zero_smul ℤ _).symm⟩
    | add x y _ _ hx hy =>
      rw [map_add, LinearMap.add_apply, LinearMap.add_apply]
      refine ⟨add_nonneg hx.1 hy.1, add_nonneg hx.2.1 hy.2.1, fun h => ?_⟩
      obtain ⟨a, ha⟩ := hx.2.2 (by omega)
      obtain ⟨b, hb⟩ := hy.2.2 (by omega)
      exact ⟨a+b, by rw [add_smul, ← ha, ← hb]⟩
  refine ⟨D.lattice ξ, (D.pairing i ξ).trans hξ, fun j hji => ?_⟩
  rw [D.pairing]
  have hj := D.indexed_positive ν hν hP j
  have hi' := D.indexed_positive ν hν hP i
  have hn := D.indexed_nonmultipliable ν hν hP
  rcases mem_closure_or_neg_mem_closure P t hr ν hν hj.1 (hn j) with hj' | hj'
  · obtain ⟨-, hge, hmul⟩ := hcl _ hj'
    refine hge.lt_of_ne (fun he => ?_)
    obtain ⟨m, hm⟩ := hmul he.symm
    rcases eq_or_eq_neg_of_nonmultipliable P t hr hi'.1 (hn i) hj.1 (hn j)
      (one_ne_zero : (1 : ℤ) ≠ 0) ((one_smul ℤ _).trans hm) with heq | heq
    · apply hji
      apply R.root_injective
      simpa only [characterCoordinates_positiveRoots] using congrArg D.characterCoordinates heq
    · have hp := hj.2
      rw [heq, map_neg, LinearMap.neg_apply] at hp
      exact (not_lt_of_ge hi'.2.le) (neg_pos.mp hp)
  · have h := (hcl _ hj').1
    rw [map_neg, LinearMap.neg_apply] at h
    exact (hj.2.not_ge (neg_nonneg.mp h)).elim

/-- Precomposing a root by the inverse reflection acts by the same reflection formula. -/
theorem root_reflection_inv (R : RootData T) (i j : Fin R.count) (τ : T.Lattice) :
    R.root j ((R.action (R.reflection i)⁻¹ (Multiplicative.ofAdd τ)).toAdd) =
      R.root j τ - R.root i τ * R.root j (R.coroot i) := by
  let σ := (R.action (R.reflection i)⁻¹ (Multiplicative.ofAdd τ)).toAdd
  have h : τ = σ - R.root i σ • R.coroot i := by
    rw [← R.reflection_action]
    change τ = (R.action (R.reflection i) (R.action (R.reflection i)⁻¹
      (Multiplicative.ofAdd τ))).toAdd
    rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  change R.root j σ = _
  rw [h, map_sub, map_sub, map_zsmul, map_zsmul, R.coroot_pairing,
    smul_eq_mul, smul_eq_mul]
  ring

include D in
/-- Exactly the reflected simple root is inverted, also on a multipliable ray. -/
theorem inversions_simple {i : Fin R.count} (hi : i ∈ R.simple) :
    R.inversions (R.reflection i) = {i} := by
  obtain ⟨τ, hτ, hp⟩ := D.exists_simple_wall hi
  ext j
  simp only [RootData.inversions, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, root_reflection_inv]
  constructor
  · rintro ⟨l, hl⟩
    have ge : 0 ≤ R.root l τ := by
      by_cases h : l = i
      · exact h ▸ hτ.ge
      exact (hp l h).le
    by_contra hji
    have he := hl τ
    rw [hτ, zero_mul, sub_zero] at he
    exact (hp j hji).not_ge (he.trans_le (neg_nonpos.mpr ge))
  · rintro rfl
    exact ⟨j, fun x => by rw [R.coroot_pairing]; ring⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
