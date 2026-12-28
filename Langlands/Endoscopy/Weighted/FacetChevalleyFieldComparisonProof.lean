import Langlands.Endoscopy.Weighted.FacetChevalleyFieldComparison
import Langlands.GroupScheme.Reductive.RootTorusGeneration

/-! # Transport of Chevalley points and Lie kernels by matrix entries -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open Langlands.GroupScheme.SplitExistence Matrix GeneralLinear.DualNumber
open scoped CategoryTheory.MonObj

universe u v i x y

namespace Langlands.Endoscopy.Weighted.LeviCoordinates

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace FieldComparison

open ChevalleyData

section Points

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} {D : ChevalleyData P b} {k : Type u} [Field k] (H : D.ChevGroup k)

private def mat (B : Type u) [CommRing B] [Algebra k B] :
    Lie.AffinePoints H.H B →* GL (Fin D.n) B :=
  (GeneralLinear.affinePointsEquiv (Fin D.n) (CommRingCat.of k) (CommAlgCat.of k B)).toMonoidHom.comp
    (postComp H.i _)

private theorem mat_apply {B : Type u} [CommRing B] [Algebra k B] (x : Lie.AffinePoints H.H B) :
    mat H B x = GeneralLinear.affinePointsEquiv (Fin D.n) (CommRingCat.of k) (CommAlgCat.of k B)
      (x ≫ H.i.hom.hom) := rfl

private theorem mat_injective (B : Type u) [CommRing B] [Algebra k B] :
    Function.Injective (mat H B) := by
  have := H.mono_i
  intro g h he
  exact (cancel_mono H.i.hom.hom).mp
    ((GeneralLinear.affinePointsEquiv (Fin D.n) (CommRingCat.of k) (CommAlgCat.of k B)).injective he)

private theorem chevSub_le (B : Type u) [CommRing B] [Algebra k B] :
    D.chevSub B ≤ (mat H B).range := by
  refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
  · rintro _ ⟨χ, rfl⟩
    refine ⟨(torusAffineEquiv (k := k) B).symm χ ≫ H.t.hom.hom, ?_⟩
    rw [mat_apply, Category.assoc, ← Grp.comp_hom_hom, H.t_comp,
      affinePointsEquiv_torusToGL, MulEquiv.apply_symm_apply]
  · intro g hg
    obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.1 hg
    obtain ⟨s, rfl⟩ := mem_rootSub.1 hj
    refine ⟨(gaAffineEquiv (k := k) B).symm (Multiplicative.ofAdd fun _ => s) ≫
      (H.u j).hom.hom, ?_⟩
    rw [mat_apply, Category.assoc, ← Grp.comp_hom_hom, H.u_comp,
      affinePointsEquiv_rootToGL, MulEquiv.apply_symm_apply]
    rfl

private theorem mat_mem [IsAlgClosed k] (g : Lie.AffinePoints H.H k) :
    mat H k g ∈ D.chevSub k := by
  exact (D.mem_chevPoints_iff_affine k (CommAlgCat.of k k) _).mp (H.points k g)

private def pointEquiv [IsAlgClosed k] : Lie.AffinePoints H.H k ≃* D.chevSub k :=
  MulEquiv.ofBijective ((mat H k).codRestrict (D.chevSub k) (mat_mem H)) (by
    constructor
    · exact fun _ _ h => mat_injective H k (congrArg Subtype.val h)
    · intro g
      obtain ⟨x, hx⟩ := chevSub_le H k g.property
      exact ⟨x, Subtype.ext hx⟩)

private theorem pointEquiv_val [IsAlgClosed k] (g : Lie.AffinePoints H.H k) :
    (pointEquiv H g).val = mat H k g := rfl

private theorem reduction_mat (x : Lie.AffinePoints H.H (DualNumber k)) :
    mat H k (Lie.reduction H.H x) = matrixReduction _ k (mat H (DualNumber k) x) :=
  pointReduction_matrix (n := Fin D.n) (R := CommRingCat.of k) (S := k) (x ≫ H.i.hom.hom)

variable [Finite J] [P.IsReduced] [Module.Finite ℤ X] [Module.Free ℤ X]

set_option maxHeartbeats 1800000 in
private theorem weight_mem (χ : characterLattice (Tk (X := X) k))
    (x : Additive (lieKernel H.H k)) (hx : x ∈ weightSpace H.t χ) :
    mat H (DualNumber k) x.toMul.val ∈ D.chevSub (DualNumber k) := by
  have : Smooth H.H.X.hom := H.smooth
  have : IsAffine H.H.X.left := isAffine_of_isAffineHom H.H.X.hom
  have hT := isSplitTorus_Tk k P
  apply (D.mem_chevPoints_iff_affine k (CommAlgCat.of k (DualNumber k))
    (x.toMul.val ≫ H.i.hom.hom)).mp
  by_cases hχ : χ = 0
  · subst χ
    have h := RelativeRoot.weightSpace_zero_le_tangentSubmodule_range_of_selfCentralizing
      H.t H.torusCentralizer_eq hx
    change x.toMul.val ∈ (SubgroupFunctor.range H.t).carrier _ at h
    obtain ⟨a, ha⟩ := h
    change (a : Lie.AffinePoints (Tk (X := X) k).toGrp (DualNumber k)) ≫ H.t.hom.hom = x.toMul.val at ha
    rw [← ha, Category.assoc, ← Grp.comp_hom_hom, H.t_comp]
    exact D.torus_mem_chevPoints k _ a
  by_cases hzero : weightSpace H.t χ = ⊥
  · rw [hzero, Submodule.mem_bot] at hx
    subst x
    change (1 : Lie.AffinePoints H.H (DualNumber k)) ≫ _ ∈ _
    rw [MonObj.one_comp]
    exact one_mem _
  have hr : χ ∈ roots H.t := ⟨hχ, hzero⟩
  rw [H.roots_t] at hr
  obtain ⟨j, rfl⟩ := hr
  have h := RelativeRoot.weightSpace_le_tangentSubmodule_subgroup H.t hT hχ hx
  rw [← (H.represents_root j).2] at h
  change x.toMul.val ∈ (SubgroupFunctor.range (H.u j)).carrier _ at h
  obtain ⟨a, ha⟩ := h
  change (a : Lie.AffinePoints (Gak k) (DualNumber k)) ≫ (H.u j).hom.hom = x.toMul.val at ha
  rw [← ha, Category.assoc, ← Grp.comp_hom_hom, H.u_comp]
  exact D.root_mem_chevPoints k j _ a

private theorem weight_induction {M : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom M.X.hom] [LocallyOfFiniteType M.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (j : T.toGrp ⟶ M)
    (hT : IsSplitTorus T.toGrp) (motive : Additive (lieKernel M k) → Prop)
    (mem : ∀ χ x, x ∈ weightSpace j χ → motive x) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y)) (z : Additive (lieKernel M k)) :
    motive z := by
  have hz : z ∈ ⨆ χ, RelativeRoot.actionWeightSpace (AutomorphicAction.conjugation j) χ := by
    rw [RelativeRoot.iSup_actionWeightSpace_eq_top _ hT]
    exact Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := motive) hz ?_ zero add
  intro χ x hx
  rw [RelativeRoot.actionWeightSpace_conjugation] at hx
  exact mem χ x hx

private theorem tangent_mem (z : Additive (lieKernel H.H k)) :
    mat H (DualNumber k) z.toMul.val ∈ D.chevSub (DualNumber k) := by
  have : Smooth H.H.X.hom := H.smooth
  refine weight_induction H.t (isSplitTorus_Tk k P)
    (fun x => mat H (DualNumber k) x.toMul.val ∈ D.chevSub (DualNumber k))
    (weight_mem H) ?_ ?_ z
  · change mat H (DualNumber k) 1 ∈ _
    rw [map_one]
    exact one_mem _
  · intro x y hx hy
    change mat H (DualNumber k) (x.toMul.val * y.toMul.val) ∈ _
    rw [map_mul]
    exact mul_mem hx hy

private theorem lie_range (m : Matrix (Fin D.n) (Fin D.n) k) :
    (∃ z, H.lieMat k z = m) ↔ matrixUnit m ∈ D.chevSub (DualNumber k) := by
  constructor
  · rintro ⟨z, rfl⟩
    have hz : matrixReduction _ k (mat H (DualNumber k) z.toMul.val) = 1 := by
      rw [← reduction_mat, z.toMul.property, map_one]
    have he : matrixUnit (H.lieMat k z) = mat H (DualNumber k) z.toMul.val :=
      matrixUnit_coefficients ⟨_, hz⟩
    rw [he]
    exact tangent_mem H z
  · intro hm
    obtain ⟨t, ht⟩ := chevSub_le H (DualNumber k) hm
    have ht₁ : Lie.reduction H.H t = 1 := by
      apply mat_injective H k
      rw [reduction_mat, ht, matrixReduction_matrixUnit, map_one]
    refine ⟨Additive.ofMul ⟨t, ht₁⟩, ?_⟩
    change coefficients (mat H (DualNumber k) t) = m
    rw [ht, coefficients_matrixUnit]

end Points

private def dualNumberFieldEquiv {E : Type u} {E' : Type v} [Field E] [Field E'] (e : E ≃+* E') :
    DualNumber E ≃+* DualNumber E' where
  __ := coefficientMap e.toRingHom
  invFun := coefficientMap e.symm.toRingHom
  left_inv _ := TrivSqZeroExt.ext (e.symm_apply_apply _) (e.symm_apply_apply _)
  right_inv _ := TrivSqZeroExt.ext (e.apply_symm_apply _) (e.apply_symm_apply _)

private theorem transport {V W X Y : Type*} [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup X] [AddCommGroup Y] (a : V →+ X) (b : W →+ Y)
    (ha : Function.Injective a) (hb : Function.Injective b) (e : X ≃+ Y)
    (he : ∀ x, (∃ v, a v = x) ↔ ∃ w, b w = e x) :
    ∃ f : V ≃+ W, ∀ v, b (f v) = e (a v) := by
  choose f hf using fun v => (he (a v)).mp ⟨v, rfl⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro x y h
      exact ha (e.injective (by rw [← hf, ← hf, h]))
    · intro w
      obtain ⟨v, hv⟩ := (he (e.symm (b w))).mpr ⟨w, (e.apply_symm_apply _).symm⟩
      exact ⟨v, hb (by rw [hf, hv, e.apply_symm_apply])⟩
  exact ⟨{ Equiv.ofBijective f hbij with
    map_add' := fun x y => hb (by
      change b (f (x + y)) = b (f x + f y)
      rw [hf, map_add a, map_add e, map_add b, hf, hf]) }, hf⟩

private theorem mem_map_iff {G H : Type*} [Group G] [Group H] {A : Subgroup G} {B : Subgroup H}
    (f : G →* H) (hf : Function.Injective f) (h : A.map f = B) (x : G) :
    x ∈ A ↔ f x ∈ B := by
  rw [← h]
  exact ⟨fun hx => ⟨x, hx, rfl⟩, fun ⟨_, hy, he⟩ => hf he ▸ hy⟩

end FieldComparison

open FieldComparison

/-- The point and tangent comparisons induced by the common matrices. -/
theorem chevalleyFieldComparison : ChevalleyFieldComparisonStatement.{u,v,i,x,y} := by
  intro D W K _ G _ p K' _ G' _ q L L' A E E' _ _ _ _ e H H'
  constructor
  · refine ⟨((pointEquiv H).trans (A.groupEquiv e)).trans (pointEquiv H').symm, ?_⟩
    intro g
    change mat H' E' ((pointEquiv H').symm (A.groupEquiv e (pointEquiv H g))) =
      GeneralLinearGroup.map e.toRingHom (mat H E g)
    rw [← pointEquiv_val, MulEquiv.apply_symm_apply, A.groupEquiv_apply, pointEquiv_val]
  · have : p.rootDatum.IsReduced := p.isReduced
    have : q.rootDatum.IsReduced := q.isReduced
    have : Module.Free ℤ (characterLattice p.torus) := Module.Free.of_equiv L.weight
    have : Module.Free ℤ (characterLattice q.torus) := Module.Free.of_equiv L'.weight
    have : Module.Finite ℤ (characterLattice p.torus) := Module.Finite.equiv L.weight
    have : Module.Finite ℤ (characterLattice q.torus) := Module.Finite.equiv L'.weight
    refine transport (H.lieMat E).toAddMonoidHom (H'.lieMat E').toAddMonoidHom
      (H.lieMat_injective E) (H'.lieMat_injective E') e.mapMatrix.toAddEquiv ?_
    intro m
    change (∃ v, H.lieMat E v = m) ↔ ∃ w, H'.lieMat E' w = m.map e
    rw [lie_range, lie_range]
    have hm := mem_map_iff (GeneralLinearGroup.map (dualNumberFieldEquiv e).toRingHom)
      (glMapEquiv (dualNumberFieldEquiv e)).injective (A.map_chevSub (dualNumberFieldEquiv e)) (matrixUnit m)
    change _ ↔ GeneralLinearGroup.map (coefficientMap e.toRingHom) (matrixUnit m) ∈ _ at hm
    rw [matrixUnit_map] at hm
    exact hm

end Langlands.Endoscopy.Weighted.LeviCoordinates
