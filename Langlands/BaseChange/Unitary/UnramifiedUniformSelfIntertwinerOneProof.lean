import Langlands.BaseChange.Unitary.UnramifiedUniformSelfIntertwinerOne
import Langlands.BaseChange.Unitary.UnramifiedNormalizedIntertwinerReduction
import Langlands.BaseChange.Unitary.UnramifiedBorelIwasawaProof
import Langlands.BaseChange.Unitary.RationalBorelWeylWeights
import Langlands.GroupScheme.Dynamic.LocalContainment
import Langlands.GroupScheme.Rational.GenericCentralizerProof
import Langlands.GroupScheme.Rational.RankOneParabolicMinimality
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Reductive.SteinbergBigCellGeometry

/-! # Evaluation of the uniformly normalized intertwiner at the identity -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Topology
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary.PrincipalSeries

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B}

namespace RationalRootModel

variable {R : RootData T} {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom

include D

/-- The identity inverts no root, by strict positivity on a common cocharacter. -/
theorem inversions_one : R.inversions 1 = ∅ := by
  classical
  obtain ⟨ν, hν, hB⟩ := D.exists_borelCocharacter
  have hpos (i : Fin R.count) : 0 < R.root i (D.lattice ν) := by
    rw [D.pairing]
    exact ((D.mem_borelSplitRoots_iff ν hν hB _).mp (D.positiveRoots_mem i)).2
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  obtain ⟨-, j, hj⟩ := Finset.mem_filter.mp hi
  have he : R.root i (D.lattice ν) = -R.root j (D.lattice ν) := by
    simpa using hj (D.lattice ν)
  exact (not_lt_of_ge (neg_nonpos.mpr (hpos j).le)) (he ▸ hpos i)

/-- The prescribed opposite roots force the intersection of the two Borels into the torus. -/
private theorem borel_inf_opposite_le_torus :
    SubgroupFunctor.range M.borelMap ⊓ SubgroupFunctor.range D.oppositeMap ≤
      SubgroupFunctor.range (M.torusToBorel ≫ M.borelMap) := by
  obtain ⟨ν, hν, hB⟩ := D.exists_borelCocharacter
  let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  let : IsAffineHom D.oppositeBorel.X.hom := D.opposite_affine
  let : Smooth D.oppositeBorel.X.hom := D.isOppositePair.1.1.smooth
  let : ConnectedSpace D.oppositeBorel.X.left := D.isOppositePair.1.1.connectedSpace
  have hfull := Dynamic.parabolic_eq_top_of_nonnegative_relativeRoots D.isSplitTorus_split
    (D.splitToTorus ≫ D.torusToOpposite) (-ν) (by
      intro α hα
      have hp := ((D.mem_borelSplitRoots_iff ν hν hB _).mp ((D.oppositeRoots α).mp hα)).2
      simpa only [map_neg, LinearMap.neg_apply] using hp.le)
  have hopp := Dynamic.range_le_parabolic_comp_of_top D.oppositeMap _ hfull
  have he : (D.splitToTorus ≫ D.torusToOpposite) ≫ D.oppositeMap = D.splitInclusion := by
    rw [Category.assoc, D.torus_eq, splitInclusion, borelSplitInclusion, Category.assoc]
  rw [Category.assoc, he, groupHom_neg_comp_eq_oppositeCocharacter] at hopp
  rw [hB.2, D.torusCentralizer_splitInclusion.2,
    ← genericCentralizer k M.group M.reductive D.split D.splitInclusion
      D.isMaximalSplitTorus_splitInclusion ν hν,
    ← Dynamic.parabolic_inf_opposite_eq_centralizer]
  exact fun U _ hx => ⟨hx.1, hopp U hx.2⟩

/-- On rational points the two unipotent radicals meet only at one. -/
theorem eq_one_of_mem_radicals {x : G} (hx : x ∈ B.borel.U) (hx' : x ∈ B.opposite) : x = 1 := by
  suffices ht : x ∈ B.borel.M by
    have h : x ∈ B.borel.M ⊓ B.borel.U := ⟨ht, hx⟩
    rwa [B.borel.intersection, Subgroup.mem_bot] at h
  rw [← M.radical_eq] at hx
  rw [← D.opposite_eq] at hx'
  obtain ⟨y, ⟨u, rfl⟩, rfl⟩ := hx
  obtain ⟨z, ⟨v, rfl⟩, hz⟩ := hx'
  have hv := M.points.injective hz
  let g := rationalPoints.map (M.radicalMap ≫ M.borelMap) u
  have h : g ∈ (SubgroupFunctor.range (M.torusToBorel ≫ M.borelMap)).carrier (Over.mk (𝟙 _)) := by
    apply D.borel_inf_opposite_le_torus
    constructor
    · exact SubgroupFunctor.mem_range.mpr ⟨rationalPoints.map M.radicalMap u, by
        simp [g, rationalPoints.map, Category.assoc]⟩
    · exact SubgroupFunctor.mem_range.mpr ⟨rationalPoints.map D.oppositeRadicalMap v, by
        simpa [rationalPoints.map, Category.assoc, g] using hv⟩
  obtain ⟨t, ht⟩ := SubgroupFunctor.mem_range.mp h
  rw [← M.torus_eq]
  exact ⟨g, ⟨t, ht⟩, rfl⟩

end RationalRootModel

variable (R : RootData T) [IsTopologicalGroup G] [LocallyCompactSpace G]

/-- On a trivial subgroup the level-normalized integral is evaluation at one. -/
private theorem integral_trivial_radical (H : Subgroup G) (hH : IsClosed (H : Set G))
    (h : ∀ x : H, (x : G) = 1) (f : H → ℂ) :
    letI : MeasurableSpace H := _root_.borel H
    letI : BorelSpace H := ⟨rfl⟩
    haveI : LocallyCompactSpace H := hH.locallyCompactSpace
    let du := BorelData.compactOpenHaar (BorelData.restrictLevel B.level H hH)
    ∫ x, f x ∂du = f 1 := by
  let : MeasurableSpace H := _root_.borel H
  let : BorelSpace H := ⟨rfl⟩
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  intro du
  have hmass : du Set.univ = 1 := by
    have he : Set.univ = ((BorelData.restrictLevel B.level H hH).subgroup : Set H) := by
      refine Set.eq_univ_of_forall (fun x => ?_) |>.symm
      change (x : G) ∈ B.level.subgroup
      rw [h x]
      exact B.level.subgroup.one_mem
    rw [he]
    exact Measure.haarMeasure_self
  have hf : f = fun _ => f 1 := funext fun x => congrArg f (Subtype.ext (h x))
  calc
    _ = ∫ _ : H, f 1 ∂du := congrArg (fun g : H → ℂ => ∫ x, g x ∂du) hf
    _ = f 1 := by simp [integral_const, Measure.real, hmass]

/-- Uniform normalization at the identity forces the identity on the entire principal series. -/
theorem unramifiedUniformSelfIntertwinerOne (M : RationalBorelModel k B)
    (D : RationalRootModel M R) : UnramifiedUniformSelfIntertwinerOne R M D := by
  intro χ A hA
  obtain ⟨_, ν, _, hν, hdef⟩ := hA.1
  let n : B.WeylRepresentative := ⟨1, B.level.subgroup.one_mem⟩
  have hn : n.classOf = 1 := rfl
  have htriv (x : B.intertwiningRadical n) : (x : G) = 1 := by
    apply D.eq_one_of_mem_radicals x.property.1
    have hx := x.property.2
    change (1 : G)⁻¹ * (x : G) * (1⁻¹)⁻¹ ∈ B.opposite at hx
    simpa using hx
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply principalSeries_eq_of_eval_level (unramifiedBorelIwasawaDecomposition M)
  intro κ
  obtain ⟨fs, hflat, -⟩ := hdef f
  have hlim := (hA.2 n ν hn hν f fs hflat).2 κ
  change B.eval χ (A f) κ = B.eval χ f κ
  refine tendsto_nhds_unique hlim ?_
  refine tendsto_const_nhds.congr (fun s => ?_)
  rw [RootData.c, D.inversions_one, Finset.prod_empty, inv_one, one_mul,
    integral_trivial_radical (B := B) _ _ htriv]
  simpa [n] using (hflat s κ).symm

end Langlands.BaseChange.Unitary.PrincipalSeries
