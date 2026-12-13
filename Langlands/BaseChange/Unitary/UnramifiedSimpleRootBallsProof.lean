import Langlands.BaseChange.Unitary.UnramifiedSimpleRootBalls
import Langlands.BaseChange.Unitary.SimpleRootBallHaar
import Langlands.BaseChange.Unitary.SimpleRootBallIndex
import Langlands.GroupScheme.Rational.RootPointLieEquiv
import Langlands.GroupScheme.Rational.RootQuotientLieEquiv

/-! # The heights and volumes of integral balls in simple relative root groups -/
noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

open RelativeRoot

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.group.X.hom := M.reductive.smooth
private local instance : Mono D.splitInclusion.hom.hom.left :=
  D.isMaximalSplitTorus_splitInclusion.1.mono

variable {i : Fin R.count} (ν : cocharacterLattice D.split)
    (hν : IsGenericCocharacter D.splitInclusion ν)
    (hP : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (h2 : R.root i (D.lattice ν) = 2)

include hν hP h2 in
private theorem bound_multiple (hi : i ∈ R.simple) (a : characterLattice D.split)
    (ha : a = D.positiveRoots i ∨ 2 • a = D.positiveRoots i)
    (m : ℕ) (hm : 0 < m) (hr : m • a ∈ relativeRoots D.splitInclusion) :
    m * latticePairing D.split a ν ≤ (2 : ℤ) := by
  let w := D.relativeWeylEquiv.symm (R.reflection i)
  let ξ := relativeWeylCocharacterAction D.splitInclusion w (-ν)
  have href := reflected_positive D ν hν hP w (D.relativeWeylEquiv.apply_symm_apply _) hi
  rw [D.pairing] at h2
  have hpos : 0 < latticePairing D.split a ν ∧ 0 < latticePairing D.split a ξ := by
    have h : 0 < latticePairing D.split (D.positiveRoots i) ξ := (href i).mpr rfl
    rcases ha with rfl | he
    · exact ⟨by omega, h⟩
    · rw [← he, two_nsmul, map_add, LinearMap.add_apply] at h2 h
      omega
  have hp : 0 < latticePairing D.split (m • a) ν := by
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    exact mul_pos (by omega) hpos.1
  have hq : 0 < latticePairing D.split (m • a) ξ := by
    rw [map_nsmul, LinearMap.smul_apply, nsmul_eq_mul]
    exact mul_pos (by omega) hpos.2
  have h := (D.mem_borelSplitRoots_iff ν hν hP _).mpr ⟨hr, hp⟩
  rw [← nsmul_eq_mul, ← LinearMap.smul_apply, ← map_nsmul]
  rcases (D.positiveRoots_complete _).mp h with ⟨j, hj⟩ | ⟨j, _, _, hj⟩
  · rw [hj] at hq ⊢
    rw [(href j).mp hq, h2]
  · have hji : j = i := (href j).mp (by
      rw [← hj, two_nsmul, map_add, LinearMap.add_apply]; dsimp [ξ] at hq; omega)
    subst j
    rw [← hj, two_nsmul, map_add, LinearMap.add_apply] at h2
    omega

include hν hP h2 in
private theorem powers (hi : i ∈ R.simple) {b : characterLattice D.split} (hb : IsBase D i b) :
    T.q ^ Module.finrank k (tangentSubmodule (subgroup D.splitInclusion (D.positiveRoots i))) =
      (R.kind i).qRoot T.q ∧
    T.q ^ Module.finrank k (tangentSubmodule (subgroup D.splitInclusion b)) =
      (R.kind i).qRoot T.q * (R.kind i).qHalf T.q := by
  have ha := (D.mem_borelSplitRoots_iff ν hν hP _).mp (long_positive D i)
  have hf := (D.finrank_weightSpace_borel ν hP _ ha.2.le).symm.trans (D.rootMultiplicity i)
  have h := bound_multiple D ν hν hP h2 hi
  rw [D.pairing] at h2
  have hn : HasNoHigherRoots D.splitInclusion (D.positiveRoots i) := by
    intro m hm hr
    have h' := h _ (.inl rfl) m (by omega) hr
    rw [h2] at h'
    omega
  rw [tangentSubmodule_eq_weightSpace_of_noHigherRoots D.isSplitTorus_split _ ha.1.1 hn, hf]
  refine ⟨rfl, ?_⟩
  have hp := (D.mem_borelSplitRoots_iff ν hν hP _).mp (mem_base D hb)
  rcases hb with ⟨f, hk, rfl⟩ | ⟨f, hk, he⟩
  · rw [tangentSubmodule_eq_weightSpace_of_noHigherRoots D.isSplitTorus_split _ ha.1.1 hn, hf,
      hk, RankOneKind.qHalf, mul_one]
    rfl
  have hb' := (D.finrank_weightSpace_borel ν hP _ hp.2.le).symm.trans
    (D.halfRootMultiplicity i f b hk he)
  have hh : ∀ m : ℕ, 3 ≤ m → m • b ∉ relativeRoots D.splitInclusion := by
    intro m hm hr
    have h' := h _ (.inr he) m (by omega) hr
    rw [← he, two_nsmul, map_add, LinearMap.add_apply] at h2
    rw [show latticePairing D.split b ν = 1 by omega, mul_one] at h'
    omega
  have hd := Submodule.finrank_sup_add_finrank_inf_eq (weightSpace D.splitInclusion b)
    (weightSpace D.splitInclusion (2 • b))
  rw [(disjoint_weightSpace_two_nsmul D.isSplitTorus_split _ hp.1.1).eq_bot,
    finrank_bot, add_zero, he, hf, hb'] at hd
  rw [tangentSubmodule_eq_weightSpace_sup_of_noHigherRoots D.isSplitTorus_split _ hp.1.1 hh,
    he, hd, add_comm, pow_add, hk]
  rfl

end Langlands.BaseChange.Unitary.PrincipalSeries.SimpleRootBall

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open SimpleRootBall

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- The nonnegative simple-root height and the two-parameter volume formula. -/
theorem unramifiedSimpleRootBalls {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
    [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} (R : RootData T)
    [IsTopologicalGroup G] [LocallyCompactSpace G]
    (M : RationalBorelModel k B) (D : RationalRootModel M R) : UnramifiedSimpleRootBalls R M D := by
  intro i hi n hn
  obtain ⟨ν, hν, hP, h2⟩ := exists_step D hi
  obtain ⟨b, hb⟩ := exists_base D i
  obtain ⟨E⟩ := extension_nonempty D
  obtain ⟨C, hC, hc⟩ := exists_haar_step D n hn ν hν hP h2 hi
  have hp := E.integralPairs ν hν hP
  obtain ⟨s, hs, hl⟩ := exists_long_map D n hn ν hν hP h2 hp E.integralScaling hi C hC
  obtain ⟨hroot, hrad⟩ := powers D ν hν hP h2 hi hb
  have ha := ((D.mem_borelSplitRoots_iff ν hν hP _).mp (long_positive D i)).1.1
  refine of_geometry R i n hn (torusAt D ν) ?_ C hC hc (levelOne M) (levelOne_le M)
    (open_one M) ((E.index_radical hb ν hν hP n hn hi).trans hrad)
    (E.contract_step ν hP n C hC) (eventually_integral ν hP n C hC)
    (E.contract_opposite ν hν hP) (normal_one M) (E.cell ν hν hP)
    (primitive_factor D n hn ν hν hP hp hb hi) _ ((E.index_ray ha).trans hroot) s hs hl
  rw [torusAt, D.valuation_uniformizer]
  exact h2

end Langlands.BaseChange.Unitary.PrincipalSeries
