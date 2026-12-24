import Langlands.GroupScheme.Absolute.MaximalTorusPointsStatement
import Langlands.GroupScheme.Absolute.KernelMaximalTorusIdentityComponent
import Langlands.GroupScheme.Cartan.StructureReduction
import Langlands.GroupScheme.SolvableFiniteOrderStableMaximalTorusProof
import Langlands.GroupScheme.UnipotentClosedSubgroupProof
import Langlands.GroupScheme.Rational.UnipotentPointsNilpotent

/-! # Splitting a Cartan subgroup on rational points -/

universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace CartanPoints
variable {k : Type u} [Field k] [IsAlgClosed k]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of k))} {j : S.toGrp ⟶ H}

/-- Commuting with the rational points of a torus suffices for membership in the
scheme-theoretic centralizer. -/
theorem mem_centralizer (hj : IsMaximalTorus j) (x : rationalPoints H)
    (hx : ∀ t : rationalPoints S.toGrp,
      (t ≫ j.hom.hom) * x = x * (t ≫ j.hom.hom)) :
    x ∈ (torusCentralizer j).carrier (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := by
  have : Smooth S.toGrp.X.hom := hj.1.smooth
  have : IsReduced S.toGrp.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ S.toGrp.X.hom
  rw [torusCentralizer_carrier_base, mem_centralizerPoints]
  have h : (j ≫ (H.innerIso x).hom).hom.hom = j.hom.hom := by
    rw [Grp.comp_hom_hom]
    apply hom_ext_rationalPoints
    intro t
    rw [← Category.assoc, comp_innerIso_hom, constantPoint_self]
    exact mul_inv_eq_iff_eq_mul.mpr (hx t).symm
  exact hom_ext_points fun V y => by rw [h]

/-- In a connected ambient group take the unipotent radical of the Cartan subgroup
containing the given torus. -/
theorem connected [Smooth H.X.hom] [ConnectedSpace H.X.left] (hj : IsMaximalTorus j) :
    ∃ (U : GroupScheme (Spec (CommRingCat.of k))) (u : U ⟶ H),
      IsClosedSubgroup u ∧ Smooth U.X.hom ∧ IsUnipotent U ∧
      (∀ (v : rationalPoints U) (s : rationalPoints S.toGrp),
        (s ≫ j.hom.hom) * (v ≫ u.hom.hom) = (v ≫ u.hom.hom) * (s ≫ j.hom.hom)) ∧
      ∀ x : rationalPoints H, (∀ t : rationalPoints S.toGrp,
          (t ≫ j.hom.hom) * x = x * (t ≫ j.hom.hom)) →
        ∃ (s : rationalPoints S.toGrp) (v : rationalPoints U),
          x = (s ≫ j.hom.hom) * (v ≫ u.hom.hom) := by
  have : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  obtain ⟨C, i, hi, hr⟩ := exists_isCartanSubgroup_of_isMaximalTorus hj
  obtain ⟨hs, hc, hn⟩ := hi.structure_of_isAlgClosed
  have : IsClosedImmersion i.hom.hom.left := hi.1
  have : IsAffineHom C.X.hom := by
    rw [← Over.w i.hom.hom]
    infer_instance
  let b := torusCentralizerFactor j hr
  have hb : IsMaximalTorus b := hj.isMaximalTorus_torusCentralizerFactor hr hi.1
  have hbj : b ≫ i = j := torusCentralizerFactor_comp j hr
  obtain ⟨U, a, ha, hsm, _, hU, _, _, he⟩ :=
    solvableMaximalTorusSemidirect k C hn.isSolvableGroupScheme S b hb
  have hcomm (v : rationalPoints U) (s : rationalPoints S.toGrp) :
      (s ≫ j.hom.hom) * (v ≫ (a ≫ i).hom.hom) = (v ≫ (a ≫ i).hom.hom) * (s ≫ j.hom.hom) := by
    have hm : (v ≫ (a ≫ i).hom.hom) ∈ (torusCentralizer j).carrier _ := by
      rw [← hr.2, SubgroupFunctor.mem_range]
      exact ⟨v ≫ a.hom.hom, by rw [Grp.comp_hom_hom, Category.assoc]⟩
    have h := hm _ (𝟙 _) s
    rw [Category.id_comp] at h
    exact h.symm.eq
  refine ⟨U, a ≫ i, ha.comp hi.1, hsm, hU, hcomm, fun x hx => ?_⟩
  have hm := mem_centralizer hj x hx
  rw [← hr.2, SubgroupFunctor.mem_range] at hm
  obtain ⟨y, rfl⟩ := hm
  obtain ⟨v, s, hy⟩ := exists_factorization_of_isIso_subgroupMultiplication a b y
  refine ⟨s, v, ?_⟩
  rw [hcomm, ← hy, MonObj.mul_comp, ← hbj, Grp.comp_hom_hom, Grp.comp_hom_hom,
    Category.assoc, Category.assoc]

/-- A closed unipotent subgroup in characteristic zero has nilpotent and uniquely
divisible image on rational points. -/
theorem properties [CharZero k] {U : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth U.X.hom] (u : U ⟶ H) (hu : IsClosedSubgroup u) (hU : IsUnipotent U) :
    Group.IsNilpotent (rationalPoints.map u).range ∧
      ∀ n : ℕ, n ≠ 0 → Function.Bijective fun v : (rationalPoints.map u).range => v ^ n := by
  have : IsClosedImmersion u.hom.hom.left := hu
  have : Mono u.hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom U.X.hom := by rw [← Over.w u.hom.hom]; infer_instance
  have hinj : Function.Injective (rationalPoints.map u) := fun _ _ h =>
    (cancel_mono u.hom.hom).mp h
  let e := MonoidHom.ofInjective hinj
  refine ⟨(Group.isNilpotent_congr e).mp (isNilpotent_points_of_isUnipotent hU _), ?_⟩
  intro n hn
  have : NeZero n := ⟨hn⟩
  have h := SolvableFiniteOrderStableMaximalTorus.pow_bijective (m := n) hU
  have he : (fun v : (rationalPoints.map u).range => v ^ n) =
      e ∘ (fun x => x ^ n) ∘ e.symm := by
    funext v
    simp only [Function.comp_apply, map_pow, MulEquiv.apply_symm_apply]
  rw [he]
  exact e.bijective.comp (h.comp e.symm.bijective)

end CartanPoints

/-- The centralizer in the identity component is a direct product on rational points. -/
theorem cartanPointsDecomposition : CartanPointsDecompositionStatement.{u} := by
  intro k _ _ _ G _ _ S j hj
  obtain ⟨j₀, h₀, hj₀⟩ := exists_isMaximalTorus_identityComponent hj
  obtain ⟨U,u,hu,hsm,hU,hcomm,hfac⟩ := CartanPoints.connected hj₀
  let i := identityComponentι G
  have hi : IsClosedSubgroup i := IdentityComponent.isClosedSubgroup_identityComponentι G
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  let f := u ≫ i
  have hf : IsClosedSubgroup f := hu.comp hi
  have : IsClosedImmersion f.hom.hom.left := hf
  have : IsAffineHom U.X.hom := by rw [← Over.w f.hom.hom]; infer_instance
  have hj' (s : rationalPoints S.toGrp) : s ≫ j.hom.hom = (s ≫ j₀.hom.hom) ≫ i.hom.hom := by
    rw [← h₀, Grp.comp_hom_hom, Category.assoc]
  have hf' (v : rationalPoints U) : rationalPoints.map f v = (v ≫ u.hom.hom) ≫ i.hom.hom := by
    rw [rationalPoints.map_apply, Category.assoc]
    rfl
  refine ⟨(rationalPoints.map f).range, ?_, ?_, ?_, CartanPoints.properties f hf hU⟩
  · rintro _ ⟨v, rfl⟩
    rw [hf']
    refine ⟨SubgroupFunctor.mem_range.mpr ⟨v ≫ u.hom.hom, rfl⟩, fun t ht => ?_⟩
    obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp ht
    rw [hj', ← MonObj.mul_comp, hcomm, MonObj.mul_comp]
  · intro x hx hc
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    have h (s : rationalPoints S.toGrp) :
        (s ≫ j₀.hom.hom) * y = y * (s ≫ j₀.hom.hom) := by
      apply (cancel_mono i.hom.hom).mp
      rw [MonObj.mul_comp, MonObj.mul_comp, ← hj']
      exact hc _ (SubgroupFunctor.mem_range.mpr ⟨s,rfl⟩)
    obtain ⟨s,v,hsv⟩ := hfac y h
    refine ⟨s ≫ j.hom.hom, SubgroupFunctor.mem_range.mpr ⟨s,rfl⟩,
      rationalPoints.map f v, ⟨v,rfl⟩, ?_⟩
    rw [hj', hf', hsv, MonObj.mul_comp]
  · intro x ht hv
    have h := range_inf_eq_bot_of_isSplitTorus_of_isUnipotent unipotentClosedSubgroup j hj.2.1
      (hj.1.isSplitTorus_of_finiteGaloisSplitting torusFiniteGaloisSplitting) f hU
    have hx : x ∈ (SubgroupFunctor.range j ⊓ SubgroupFunctor.range f).carrier
        (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := ⟨ht,hv⟩
    rwa [h, SubgroupFunctor.bot_carrier, Subgroup.mem_bot] at hx

end Langlands.GroupScheme
