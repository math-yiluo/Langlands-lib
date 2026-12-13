import Langlands.GroupScheme.Rational.RootSubgroupPositive
import Langlands.GroupScheme.Rational.StandardLeviRootTransport
import Langlands.BaseChange.Unitary.RationalBorelOppositeDynamics
import Langlands.BaseChange.Unitary.UnramifiedSimpleReflectionsProof
import Langlands.GroupScheme.Rational.SemigroupIntersection
import Langlands.GroupScheme.Rational.DynamicPositiveSemigroup
import Langlands.GroupScheme.Rational.CyclicRootFunctorComparisonProof

/-! # The simple root ray as a common contracting group -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 150000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.group.X.hom := M.reductive.smooth
private local instance : ConnectedSpace M.group.X.left := M.reductive.connectedSpace
private local instance : Mono D.splitInclusion.hom.hom.left :=
  D.isMaximalSplitTorus_splitInclusion.1.mono

/-- The indivisible positive root along the indexed ray. -/
def IsBase (i : Fin R.count) (b : characterLattice D.split) : Prop :=
  (∃ f, R.kind i = .reduced f ∧ b = D.positiveRoots i) ∨
    ∃ f, R.kind i = .multipliable f ∧ 2 • b = D.positiveRoots i

theorem exists_base (i : Fin R.count) : ∃ b, IsBase D i b := by
  cases h : R.kind i with
  | reduced f => exact ⟨_, .inl ⟨f, h, rfl⟩⟩
  | multipliable f =>
    obtain ⟨b, hb⟩ := D.halfRoot_exists i f h
    exact ⟨b, .inr ⟨f, h, hb⟩⟩

theorem positive_pairing {ν : cocharacterLattice D.split}
    (hν : R.IsRegularPositive (D.lattice ν)) {α : characterLattice D.split}
    (hα : α ∈ relativeRoots D.borelSplitInclusion) : 0 < latticePairing D.split α ν := by
  rcases (D.positiveRoots_complete _).mp hα with ⟨i, rfl⟩ | ⟨i, f, _, hi⟩
  · rw [← D.pairing]; exact hν i
  · have h := hν i
    rw [D.pairing, ← hi, two_nsmul, map_add, LinearMap.add_apply] at h
    omega

/-- A large translate of the coroot along its simple wall presents the given
Borel and still pairs to two with the nonmultipliable root. -/
theorem exists_step {i : Fin R.count} (hi : i ∈ R.simple) :
    ∃ ν : cocharacterLattice D.split, IsGenericCocharacter D.splitInclusion ν ∧
      (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
        M.borelMap ∧ R.root i (D.lattice ν) = 2 := by
  obtain ⟨τ, hτ, hτ'⟩ := D.exists_simple_wall hi
  let N := (∑ j, (R.root j (R.coroot i)).natAbs) + 1
  let ν := D.lattice.symm (R.coroot i + N • τ)
  have he : D.lattice ν = R.coroot i + N • τ := D.lattice.apply_symm_apply _
  have hiν : R.root i (D.lattice ν) = 2 := by
    rw [he, map_add, map_nsmul, hτ, smul_zero, add_zero, R.coroot_pairing]
  have hp : R.IsRegularPositive (D.lattice ν) := by
    intro j
    by_cases hj : j = i
    · rw [hj, hiν]; decide
    have hb : (R.root j (R.coroot i)).natAbs < N := Nat.lt_succ_of_le
      (Finset.single_le_sum (f := fun a => (R.root a (R.coroot i)).natAbs)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))
    have hl := hτ' j hj
    rw [he, map_add, map_nsmul, nsmul_eq_mul]
    have hm : (N : ℤ) ≤ N * R.root j τ := le_mul_of_one_le_right (by omega) hl
    omega
  obtain ⟨ν₀, hν₀, hP⟩ := D.exists_borelCocharacter
  have signs (α) (hα : α ∈ relativeRoots D.splitInclusion) :
      (0 < latticePairing D.split α ν ∧ 0 < latticePairing D.split α ν₀) ∨
      (latticePairing D.split α ν < 0 ∧ latticePairing D.split α ν₀ < 0) := by
    rcases D.mem_borelSplitRoots_or_neg hα with h | h
    · exact .inl ⟨positive_pairing D hp h, ((D.mem_borelSplitRoots_iff ν₀ hν₀ hP _).mp h).2⟩
    · have h1 := positive_pairing D hp h
      have h2 := ((D.mem_borelSplitRoots_iff ν₀ hν₀ hP _).mp h).2
      rw [map_neg, LinearMap.neg_apply, neg_pos] at h1 h2
      exact .inr ⟨h1, h2⟩
  refine ⟨ν, fun α hα => by have := signs α hα; omega, ⟨hP.1, ?_⟩, hiν⟩
  rw [hP.2]
  apply le_antisymm <;> apply (parabolic_le_iff_nonnegative_rootSupport dynamicConnected
    D.isSplitTorus_split D.splitInclusion _ _).mpr <;> intro α hα h <;>
      have := signs α hα <;> omega

variable {i : Fin R.count} {b : characterLattice D.split} (hb : IsBase D i b)
    (ν : cocharacterLattice D.split) (hν : IsGenericCocharacter D.splitInclusion ν)
    (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap)
    (w : relativeWeylGroup D.splitInclusion) (hw : D.relativeWeylEquiv w = R.reflection i)

include hw hν hP in
theorem reflected_positive (hi : i ∈ R.simple) (j : Fin R.count) :
    0 < latticePairing D.split (D.positiveRoots j)
      (relativeWeylCocharacterAction D.splitInclusion w (-ν)) ↔ j = i := by
  rw [← D.pairing, map_neg, map_neg, map_neg, neg_pos, ← D.lattice_action, hw,
    R.reflection_action, map_sub, map_zsmul, smul_eq_mul,
    ← RationalRootModel.root_reflection_inv]
  exact ((R.inversion_sign (D.regularPositive_of_borel ν hν hP) (R.reflection i) j).1.symm).trans
    (by rw [D.inversions_simple hi, Finset.mem_singleton])

include hb in
theorem mem_base : b ∈ relativeRoots D.borelSplitInclusion := by
  apply (D.positiveRoots_complete _).mpr
  rcases hb with ⟨f, _, h⟩ | ⟨f, hf, h⟩
  · exact .inl ⟨i, h⟩
  · exact .inr ⟨i, f, hf, h⟩

include hb in
theorem long_mem_tail : D.positiveRoots i ∈ cyclicTail b 1 := by
  rcases hb with ⟨f, _, h⟩ | ⟨f, _, h⟩
  · exact ⟨1, le_rfl, Nat.one_pos, (one_smul _ _).trans h⟩
  · exact ⟨2, by decide, by decide, h⟩

include hw hν hP hb in
theorem common_positive_iff (hi : i ∈ R.simple) {α : characterLattice D.split}
    (hα : α ∈ relativeRoots D.splitInclusion) :
    (0 < latticePairing D.split α ν ∧ 0 < latticePairing D.split α
      (relativeWeylCocharacterAction D.splitInclusion w (-ν))) ↔ α ∈ cyclicTail b 1 := by
  let ξ := relativeWeylCocharacterAction D.splitInclusion w (-ν)
  have hr := reflected_positive D ν hν hP w hw hi
  constructor
  · rintro ⟨hp, hq⟩
    have h := (D.mem_borelSplitRoots_iff ν hν hP _).mpr ⟨hα, hp⟩
    rcases (D.positiveRoots_complete _).mp h with ⟨j, rfl⟩ | ⟨j, f, hf, he⟩
    · rw [(hr j).mp hq]
      exact long_mem_tail D hb
    · have hj : j = i := (hr j).mp (by
        rw [← he, two_nsmul, map_add, LinearMap.add_apply]; omega)
      subst j
      rcases hb with ⟨g, hg, _⟩ | ⟨g, _, hg⟩
      · rw [hg] at hf; contradiction
      have e : b = α := by
        apply D.characterCoordinates.injective
        apply AddMonoidHom.ext
        intro x
        have hh := DFunLike.congr_fun (congrArg D.characterCoordinates (hg.trans he.symm)) x
        simp only [two_nsmul, map_add, AddMonoidHom.add_apply] at hh
        omega
      exact ⟨1, le_rfl, Nat.one_pos, (one_smul _ _).trans e⟩
  · rintro ⟨m, _, hm, rfl⟩
    have hp := ((D.mem_borelSplitRoots_iff ν hν hP _).mp (mem_base D hb)).2
    have hq : 0 < latticePairing D.split b ξ := by
      have h := (hr i).mpr rfl
      rcases hb with ⟨_, _, he⟩ | ⟨_, _, he⟩
      · rw [he]; exact h
      · rw [← he, two_nsmul, map_add, LinearMap.add_apply] at h
        dsimp [ξ]; omega
    simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    exact ⟨mul_pos (by omega) hp, mul_pos (by omega) hq⟩

include hw hν hP hb in
/-- The two contracting radicals meet in the full root group, including the
double root when the base root is multipliable. -/
theorem common_unipotent (hi : i ∈ R.simple) :
    Dynamic.unipotent (CommGroupScheme.groupHom ν ≫ D.splitInclusion) ⊓
      Dynamic.unipotent (CommGroupScheme.groupHom
        (relativeWeylCocharacterAction D.splitInclusion w (-ν)) ≫ D.splitInclusion) =
      subgroup D.splitInclusion b := by
  have h0 : 0 ∉ positiveSemigroup ν := by
    change ¬0 < latticePairing D.split 0 ν
    simp
  have hb0 := ((D.mem_borelSplitRoots_iff ν hν hP _).mp (mem_base D hb)).1.1
  have hu := dynamicUnipotentSemigroupComparison_of_semigroupRealization semigroupRealization
    M.group D.split D.isSplitTorus_split D.splitInclusion
  rw [hu, hu, semigroupSubgroup_inf_eq D.isSplitTorus_split _ _ _ h0,
    ← weightFiltration_one_eq_subgroup D.isSplitTorus_split D.splitInclusion b hb0]
  apply semigroupSubgroup_eq_of_weightSupport
  intro α hα
  rw [actionWeightSupport_top] at hα
  simp only [Set.mem_ofPred_eq, actionWeightSpace_conjugation] at hα
  by_cases ha : α = 0
  · subst α
    constructor
    · exact fun h => (h0 h.1).elim
    · rintro ⟨m, _, hm, h⟩
      have hp := ((D.mem_borelSplitRoots_iff ν hν hP _).mp (mem_base D hb)).2
      have hh := congrArg (fun x => latticePairing D.split x ν) h
      simp only [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul, map_zero,
        LinearMap.zero_apply] at hh
      exact ((mul_pos (by omega : (0 : ℤ) < m) hp).ne' hh).elim
  exact common_positive_iff D hb ν hν hP w hw hi ⟨ha, hα⟩

/-- The actual subgroup of rational points on a ray. -/
abbrev rootPts (α : characterLattice D.split) : Subgroup (rationalPoints M.group) :=
  (subgroup D.splitInclusion α).carrier (Over.mk (𝟙 _))

abbrev contracting (ζ : cocharacterLattice D.split) : Subgroup (rationalPoints M.group) :=
  (Dynamic.unipotent (CommGroupScheme.groupHom ζ ≫ D.splitInclusion)).carrier (Over.mk (𝟙 _))

include hP in
theorem positive_map : (contracting D ν).map M.points.toMonoidHom = B.borel.U := by
  unfold contracting
  rw [← (D.represents_unipotent ν hP).2]
  exact M.radical_eq

include hν hP in
theorem negative_map : (contracting D (-ν)).map M.points.toMonoidHom = B.opposite := by
  unfold contracting
  rw [groupHom_neg_comp_eq_oppositeCocharacter, ← (D.represents_opposite_unipotent ν hν hP).2]
  exact D.opposite_eq

variable (n : B.WeylRepresentative) (hn : n.classOf = R.reflection i)

theorem exists_lift : ∃ r : normalizerPoints D.splitInclusion,
    M.points r = n.element ∧ QuotientGroup.mk r = D.relativeWeylEquiv.symm n.classOf := by
  rw [BorelData.WeylRepresentative.classOf, RationalRootModel.relativeWeylEquiv,
    QuotientGroup.congr_symm, QuotientGroup.congr_mk]
  exact ⟨_, M.points.apply_symm_apply _, rfl⟩

abbrev lift : normalizerPoints D.splitInclusion := (exists_lift D n).choose

theorem points_lift : M.points (lift D n) = n.element := (exists_lift D n).choose_spec.1

include hn in
theorem class_lift : D.relativeWeylEquiv (QuotientGroup.mk (lift D n)) = R.reflection i := by
  unfold lift
  rw [(exists_lift D n).choose_spec.2, D.relativeWeylEquiv.apply_symm_apply, hn]

/-- Conjugate contraction, in the coordinates of the point group. -/
theorem mem_conjugate (x : rationalPoints M.group) :
    x ∈ contracting D (relativeWeylCocharacterAction D.splitInclusion
      (QuotientGroup.mk (lift D n)) ν) ↔
    (n.element : G)⁻¹ * M.points x * n.element ∈ (contracting D ν).map M.points.toMonoidHom := by
  let r := lift D n
  let e := M.group.innerIso r.val
  let χ := CommGroupScheme.groupHom ν ≫ D.splitInclusion
  have h : contracting D ν =
      ((Dynamic.unipotent (χ ≫ e.hom)).comap e.hom).carrier (Over.mk (𝟙 _)) := by
    exact congrArg (fun F : SubgroupFunctor M.group => F.carrier (Over.mk (𝟙 _)))
      (Dynamic.unipotent_eq_comap_of_iso χ e)
  have he : M.points r = n.element := points_lift D n
  rw [← he, ← M.points.map_inv, ← M.points.map_mul, ← M.points.map_mul,
    Subgroup.mem_map_equiv, M.points.symm_apply_apply, h, SubgroupFunctor.mem_comap]
  change x ∈ contracting D (cocharacterAut (normalizingAut D.splitInclusion r) ν) ↔
    ((r.val⁻¹ * x * r.val) ≫ (M.group.innerIso r.val).hom.hom.hom) ∈ _
  rw [M.group.comp_innerIso_hom, constantPoint_self, ← mul_assoc r.val, mul_inv_cancel_left, mul_inv_cancel_right]
  unfold contracting
  rw [groupHom_cocharacterAut_comp]

include hn hb hν hP in
theorem rootPts_map [IsTopologicalGroup G] (hi : i ∈ R.simple) :
    (rootPts D b).map M.points.toMonoidHom = B.intertwiningRadical n := by
  ext y
  obtain ⟨x, rfl⟩ := M.points.surjective y
  rw [Subgroup.mem_map_equiv, M.points.symm_apply_apply]
  unfold rootPts
  rw [← common_unipotent D hb ν hν hP _ (class_lift D n hn) hi]
  change x ∈ contracting D ν ∧ x ∈ contracting D _ ↔
    M.points x ∈ B.borel.U ∧ (n.element : G)⁻¹ * M.points x * ((n.element : G)⁻¹)⁻¹ ∈ B.opposite
  rw [mem_conjugate, negative_map D ν hν hP, ← positive_map D ν hP, inv_inv,
    Subgroup.mem_map_equiv, M.points.symm_apply_apply]

include hn hν hP in
theorem negative_mem (hi : i ∈ R.simple) {α : characterLattice D.split}
    (hα : α ∈ relativeRoots D.borelSplitInclusion)
    (hbase : α = D.positiveRoots i ∨ 2 • α = D.positiveRoots i)
    {x : rationalPoints M.group} (hx : x ∈ rootPts D (-α)) :
    M.points x ∈ B.opposite ∧ (n.element : G)⁻¹ * M.points x * n.element ∈ B.borel.U := by
  have hpos := ((D.mem_borelSplitRoots_iff ν hν hP _).mp hα).2
  have href := (reflected_positive D ν hν hP _ (class_lift D n hn) hi i).mpr rfl
  have hneg : 0 < latticePairing D.split (-α) (relativeWeylCocharacterAction D.splitInclusion
      (QuotientGroup.mk (lift D n)) ν) := by
    rw [map_neg, LinearMap.neg_apply]
    rw [map_neg, map_neg] at href
    rcases hbase with h | h
    · rw [h]; exact href
    · rw [← h, two_nsmul, map_add, LinearMap.add_apply] at href
      omega
  rw [← negative_map D ν hν hP, ← positive_map D ν hP, ← mem_conjugate,
    Subgroup.mem_map_equiv, M.points.symm_apply_apply]
  exact ⟨subgroup_le_dynamicUnipotent D.splitInclusion (-ν)
    (a := -α) (by rwa [map_neg, map_neg, LinearMap.neg_apply, neg_neg]) _ hx,
    subgroup_le_dynamicUnipotent D.splitInclusion _ hneg _ hx⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall
