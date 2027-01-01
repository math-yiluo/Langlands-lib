import Langlands.Endoscopy.Weighted.OrdinaryRootPointMap
import Langlands.GroupScheme.Reductive.BasedAffineBorel
import Langlands.GroupScheme.Reductive.SplitIsogenyGraphReductive
import Langlands.GroupScheme.Dynamic.UnipotentFixedConjugate
import Langlands.GroupScheme.Absolute.CartanPointsDecomposition
import Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof
import Langlands.GroupScheme.Rational.SimpleRootFiberProducts

/-! # Rigidity of conjugations preserving the positive coroots -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.LinkedRootParametrization
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 8000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G) (g : rationalPoints G)

/-- A permutation of root indices preserving positivity and realized on
the corresponding coroots by conjugation by a rational point. -/
structure CorootPermutation where
  e : Equiv.Perm p.rootIndex
  pos : ∀ i, p.base.IsPos i ↔ p.base.IsPos (e i)
  conj : ∀ i t, g * cocharacterPoint p.inclusion (p.rootDatum.coroot i) t * g⁻¹ =
    cocharacterPoint p.inclusion (p.rootDatum.coroot (e i)) t

namespace CorootPermutation
variable {p g} (A : CorootPermutation p g)

open Langlands.Group.RootBase in
private theorem pos_flip (p : SplitPinning G) (i : p.rootIndex) :
    p.base.flip.IsPos i ↔ p.base.IsPos i := by
  have : p.rootDatum.IsReduced := p.isReduced
  have : Module.IsTorsionFree ℤ (characterLattice p.torus) :=
    (LinearMap.IsPerfPair.bijective_left p.rootDatum.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul p.rootDatum.toLinearMap r x)
  have : Module.IsTorsionFree ℤ (cocharacterLattice p.torus) :=
    (LinearMap.IsPerfPair.bijective_left p.rootDatum.flip.toLinearMap).injective.moduleIsTorsionFree
      _ (fun r x => map_smul p.rootDatum.flip.toLinearMap r x)
  have : p.rootDatum.flip.IsReduced := inferInstance
  apply p.base.induction_reflect i (p := fun j => p.base.flip.IsPos j ↔ p.base.IsPos j)
  · intro j hj
    exact (isPos_reflectionPerm_self_iff p.base.flip j).trans
      ((not_congr hj).trans (isPos_reflectionPerm_self_iff p.base j).symm)
  · intro j hj
    exact iff_of_true (p.base.flip.isPos_of_mem_support hj) (p.base.isPos_of_mem_support hj)
  · intro j l h hl
    by_cases hne : j = l
    · subst l
      exact (isPos_reflectionPerm_self_iff p.base.flip j).trans
        ((not_congr h).trans (isPos_reflectionPerm_self_iff p.base j).symm)
    by_cases he : p.rootDatum.reflectionPerm l j = l
    · rw [he]
      exact iff_of_true (p.base.flip.isPos_of_mem_support hl) (p.base.isPos_of_mem_support hl)
    exact (isPos_reflectionPerm_iff p.base.flip hl hne he).trans
      (h.trans (isPos_reflectionPerm_iff p.base hl hne he).symm)

private theorem conj_sum (s : Finset p.rootIndex) (t : kˣ) :
    g * cocharacterPoint p.inclusion (∑ i ∈ s, p.rootDatum.coroot i) t * g⁻¹ =
      cocharacterPoint p.inclusion (∑ i ∈ s, p.rootDatum.coroot (A.e i)) t := by
  classical
  have hadd (x y : cocharacterLattice p.torus) :
      cocharacterPoint p.inclusion (x + y) t =
        cocharacterPoint p.inclusion x t * cocharacterPoint p.inclusion y t := by
    simp only [cocharacterPoint, MonoidHom.coe_mk, OneHom.coe_mk, ← Category.assoc,
      comp_groupHom_add, MonObj.mul_comp]
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, cocharacterPoint, MonoidHom.coe_mk, OneHom.coe_mk,
      ← Category.assoc, comp_groupHom_zero, MonObj.one_comp, mul_one, mul_inv_cancel]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, hadd, hadd, ← ih, ← A.conj]
    group

include A in
private theorem conj_regular [Fintype p.rootIndex] (t : kˣ) :
    let ν := BasedBorelExponent.positiveCorootSum p.rootDatum p.base
    g * cocharacterPoint p.inclusion ν t * g⁻¹ = cocharacterPoint p.inclusion ν t := by
  classical
  let s := Finset.univ.filter p.base.flip.IsPos
  have hs : (∑ i ∈ s, p.rootDatum.coroot (A.e i)) = ∑ i ∈ s, p.rootDatum.coroot i := by
    apply Finset.sum_equiv A.e
    · intro i
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, pos_flip, A.pos i]
    · intros; rfl
  exact (A.conj_sum s t).trans (congrArg (fun ν => cocharacterPoint p.inclusion ν t) hs)

variable [IsAlgClosed k]

local notation "S" => Spec (CommRingCat.of k)
local instance gmSmooth : Smooth (Gm S).X.hom := smooth_gm _
local instance gmReduced : IsReduced (Gm S).X.left :=
  Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ (Gm S).X.hom

include A in
/-- The conjugating point lies in the pinned torus. -/
theorem toral : ∃ t : rationalPoints p.torus.toGrp, rationalPoints.map p.inclusion t = g := by
  let : Fintype p.rootIndex := Fintype.ofFinite _
  let ν := BasedBorelExponent.positiveCorootSum p.rootDatum p.base
  let χ := CommGroupScheme.groupHom ν ≫ p.inclusion
  have hg : IsGenericCocharacter p.inclusion ν := by
    intro β hβ
    rw [relativeRoots_eq_roots, ← p.isRootDatum.2.1] at hβ
    obtain ⟨i, rfl⟩ := hβ
    have := p.isReduced
    rw [← LinearMap.congr_fun₂ p.isRootDatum.1]
    exact BasedBorelExponent.pairing_root_positiveCorootSum_ne_zero p.rootDatum p.base i
  have he : χ ≫ (G.innerIso g).hom = χ := by
    apply hom_ext_points
    suffices H : (χ ≫ (G.innerIso g).hom).hom.hom = χ.hom.hom by
      intros; rw [H]
    apply hom_ext_rationalPoints
    intro x
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    obtain ⟨t, rfl⟩ := (Gm.affinePointsEquiv (𝟙 S)).symm.surjective x
    exact A.conj_regular t
  have hc := Dynamic.mem_centralizer_of_comp_innerIso_hom_eq χ he
  unfold χ at hc
  rw [RootDatumIsogenyRealization.LocalIsogenyGraphEnvelope.chamber_centralizer_eq_range
    p.isConnectedReductive p.isSplitTorus p.isMaximalTorus ν hg] at hc
  exact hc

include A in
/-- In particular conjugation fixes every individual coroot. -/
theorem fixed (i : p.rootIndex) : A.e i = i := by
  obtain ⟨t, rfl⟩ := A.toral
  have hi : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  have : Mono p.inclusion.hom.hom := Over.mono_of_mono_left _
  have := p.isSplitTorus.isAffineHom
  apply p.rootDatum.coroot.injective
  apply CommGroupScheme.hom_ext_points
  suffices H : (CommGroupScheme.groupHom (p.rootDatum.coroot (A.e i))).hom.hom =
      (CommGroupScheme.groupHom (p.rootDatum.coroot i)).hom.hom by
    intros; rw [H]
  apply hom_ext_rationalPoints
  intro x
  obtain ⟨u, rfl⟩ := (Gm.affinePointsEquiv (𝟙 S)).symm.surjective x
  apply (cancel_mono p.inclusion.hom.hom).mp
  change rationalPoints.map p.inclusion (p.torusCocharacterPoint (p.rootDatum.coroot (A.e i)) u) =
    rationalPoints.map p.inclusion (p.torusCocharacterPoint (p.rootDatum.coroot i) u)
  rw [← p.cocharacterPoint_eq_map, ← A.conj, p.cocharacterPoint_eq_map,
    ← map_mul, ← map_inv, ← map_mul, mul_comm t, mul_assoc, mul_inv_cancel, mul_one]

open private SplitPinning.DerivedCoverPinning.mem_center_of_simpleRoots from
  Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof

include A in
/-- Fixing one nonidentity point in each simple root subgroup forces centrality. -/
theorem central (h : ∀ j : p.base.support, ∃ x : rationalPoints G,
    x ∈ (RelativeRoot.subgroup p.inclusion (p.rootDatum.root j)).carrier (Over.mk (𝟙 S)) ∧
    x ≠ 1 ∧ g * x * g⁻¹ = x) : g ∈ Subgroup.center (rationalPoints G) := by
  obtain ⟨t, rfl⟩ := A.toral
  apply center_carrier_le_center
  apply SplitPinning.DerivedCoverPinning.mem_center_of_simpleRoots (p := p)
  intro i hi
  obtain ⟨x, hx, hn, he⟩ := h ⟨i, hi⟩
  let X := p.linkedRootParametrization i
  obtain ⟨c, hc⟩ := X.exists_xpPoint_eq hx
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hn (hc.symm.trans X.pinnedData.xp_zero)
  rw [← hc, X.conj_xpPoint] at he
  have hv := mul_right_cancel₀ hc0 ((X.xpPoint_injective he).trans (one_mul c).symm)
  apply Units.ext
  change VectorGroup.charValue (p.rootDatum.root i) (Over.mk (𝟙 S)) t = 1
  rw [charValue_base, hv, map_one]

end CorootPermutation
end Langlands.Endoscopy.Weighted
