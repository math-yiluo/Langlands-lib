import Langlands.Endoscopy.Weighted.LiePinnedLevi

/-! # The cocharacter face of a pinned Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LiePinnedLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard ConnectedCentreDatum
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {M N : DiagramPinned F K} (V : LiePinnedLevi M N)

/-- A dominant cocharacter cutting out the selected simple roots. -/
def IsFace (ν : N.datum.Y) : Prop :=
  ∀ j : N.datum.base.support, 0 ≤ N.datum.datum.root' j ν ∧
    (N.datum.datum.root' j ν = 0 ↔ j ∈ Set.range V.simple)

theorem exists_face : ∃ ν, V.IsFace ν := by
  classical
  let v : N.datum.base.support → ℤ := fun j => if j ∈ Set.range V.simple then 0 else 1
  let b := N.datum.base.toWeightBasisInt
  let i : N.datum.X →ₗ[ℤ] Q N.datum :=
    LinearMap.id.codRestrict _ (by rw [V.rootSpan_eq_top]; intro; trivial)
  let φ := (b.constr ℤ v).comp i
  let e : N.datum.Y ≃ₗ[ℤ] Module.Dual ℤ N.datum.X := N.datum.datum.toLinearMap.flip.toPerfPair
  refine ⟨e.symm φ, fun j => ?_⟩
  have h : N.datum.datum.root' j (e.symm φ) = v j := by
    change e (e.symm φ) (N.datum.datum.root j) = _
    have hi : i (N.datum.datum.root j) = b j :=
      Subtype.ext (N.datum.base.coe_toWeightBasisInt_apply j).symm
    rw [LinearEquiv.apply_symm_apply]
    unfold φ
    rw [LinearMap.comp_apply, hi,
      Module.Basis.constr_basis]
  rw [h]
  by_cases hj : j ∈ Set.range V.simple
  · simp only [v, ite_eq_left hj, hj, le_refl, and_self]
  · simp only [v, ite_eq_right hj, hj, zero_le_one, one_ne_zero, iff_self, and_self]

/-- Every ambient root on the face is the image of an integral combination of
    the simple roots of the source. -/
theorem IsFace.mem_range {V : LiePinnedLevi M N} {ν : N.datum.Y} (hν : V.IsFace ν)
    (i : N.datum.I) (hi : N.datum.datum.root' i ν = 0) :
    N.datum.datum.root i ∈ LinearMap.range V.inclusion := by
  let f := N.datum.datum.toLinearMap.flip ν
  have aux (x : N.datum.X)
      (hx : x ∈ AddSubmonoid.closure (N.datum.datum.root '' N.datum.base.support)) :
      0 ≤ f x ∧ (f x = 0 → x ∈ LinearMap.range V.inclusion) := by
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨(hν ⟨j, hj⟩).1, fun h => ?_⟩
      obtain ⟨k, hk⟩ := (hν ⟨j, hj⟩).2.mp h
      exact ⟨M.datum.base.toWeightBasisInt k, (V.inclusion_simple k).trans
        (congrArg N.datum.datum.root (congrArg Subtype.val hk))⟩
    | zero =>
      rw [map_zero]
      exact ⟨le_rfl, fun _ => Submodule.zero_mem _⟩
    | add x y _ _ hx hy =>
      rw [map_add]
      refine ⟨add_nonneg hx.1 hy.1, fun h => ?_⟩
      obtain ⟨hx0, hy0⟩ := (add_eq_zero_iff_of_nonneg hx.1 hy.1).mp h
      exact Submodule.add_mem _ (hx.2 hx0) (hy.2 hy0)
  change f (N.datum.datum.root i) = 0 at hi
  rcases N.datum.base.root_mem_or_neg_mem i with hp | hn
  · exact (aux _ hp).2 hi
  · exact (LinearMap.range V.inclusion).neg_mem_iff.mp
      ((aux _ hn).2 (by rw [map_neg, hi, neg_zero]))

theorem IsFace.weight_mem_range {V : LiePinnedLevi M N} {ν : N.datum.Y} (hν : V.IsFace ν)
    (χ : characterLattice N.pin.toSplitPinning.torus)
    (hz : latticePairing N.pin.toSplitPinning.torus χ ν = 0)
    (hw : weightSpace N.pin.toSplitPinning.inclusion χ ≠ ⊥) :
    χ ∈ LinearMap.range V.inclusion := by
  by_cases hχ : χ = 0
  · subst χ
    exact Submodule.zero_mem _
  have hr : χ ∈ roots N.pin.toSplitPinning.inclusion := ⟨hχ, hw⟩
  rw [← N.pin.toSplitPinning.isRootDatum.2.1] at hr
  obtain ⟨i, rfl⟩ := hr
  rw [← N.pin.toSplitPinning.isRootDatum.1] at hz
  exact hν.mem_range i hz

/-- The prescribed torus map pulls the entire included root lattice back identically. -/
theorem restrict_inclusion (α : Q M.datum) :
    (CommGroupScheme.baseChange (algebraBaseMap F K)).map V.torus ≫ V.inclusion α = α.val := by
  let j := (CommGroupScheme.baseChange (algebraBaseMap F K)).map V.torus
  let f : N.datum.X →+ M.datum.X := Preadditive.leftComp (Gm _) j
  have e : f.toIntLinearMap.comp V.inclusion = (Q M.datum).subtype := by
    apply M.datum.base.toWeightBasisInt.ext
    intro i
    rw [LinearMap.comp_apply, V.inclusion_simple, Submodule.subtype_apply,
      M.datum.base.coe_toWeightBasisInt_apply]
    exact V.restrict i
  exact LinearMap.congr_fun e α

end Langlands.Endoscopy.Weighted.LiePinnedLevi
