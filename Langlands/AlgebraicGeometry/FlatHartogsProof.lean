import Langlands.AlgebraicGeometry.FlatHartogs
import Langlands.AlgebraicGeometry.HartogsAffineConstancy
import StacksFrontier.AlgebraicGeometry.NormalExtension.Basic
import StacksFrontier.AlgebraicGeometry.Descent.QuasiAffineFlatBaseChange

/-! # Extending morphisms by flat base change of global sections -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Order

namespace Langlands.AlgebraicGeometry

namespace FlatHartogs

variable {S : Scheme.{u}}

section

variable [IsAffine S] [IsIntegral S] [IsLocallyNoetherian S]
  [IsIntegrallyClosed Γ(S, ⊤)] (U : S.Opens)
  (hc : ∀ x : S, x ∉ U → 2 ≤ ringKrullDim (S.presheaf.stalk x))

include hc

omit [IsAffine S] [IsLocallyNoetherian S] [IsIntegrallyClosed Γ(S, ⊤)] in
theorem generic_mem : genericPoint S ∈ U := by
  by_contra hn
  have h := hc (genericPoint S) hn
  have he : coheight (genericPoint S) = 0 := IsMax.coheight_eq_zero (isMax_top (α := S))
  rw [ringKrullDim_stalk_eq_coheight, he] at h
  norm_num at h

/-- A section over the open has a germ at every point of height one. -/
theorem restriction_bijective :
    Function.Bijective (S.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op) := by
  have hg := generic_mem U hc
  have : Nonempty U := ⟨⟨_, hg⟩⟩
  refine ⟨HartogsAffineConstancy.restrict_injective hg, ?_⟩
  intro s
  have ht : genericPoint S ∈ (⊤ : S.Opens) := trivial
  have hloc (x : S) (_ : x ∈ (⊤ : S.Opens)) (hx : coheight x = 1) :
      ∃ t : S.presheaf.stalk x,
        algebraMap (S.presheaf.stalk x) S.functionField t = S.germToFunctionField U s := by
    have hm : x ∈ U := by
      by_contra hn
      have h := hc x hn
      rw [ringKrullDim_stalk_eq_coheight, hx] at h
      norm_num at h
    exact ⟨S.presheaf.germ U x hm s, S.algebraMap_germ_eq_germToFunctionField hm s⟩
  obtain ⟨t, ht'⟩ := (isAffineOpen_top S).exists_germ_eq_of_forall_coheight_eq_one
    ht inferInstance (S.germToFunctionField U s) hloc
  refine ⟨t, ?_⟩
  apply germ_injective_of_isIntegral S (genericPoint S) hg
  rw [TopCat.Presheaf.germ_res_apply]
  exact ht'

theorem isIso_appTop : IsIso U.ι.appTop := by
  have h : ∀ V : S.Opens, V = U →
      Function.Bijective (S.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op) := by
    rintro V rfl
    exact restriction_bijective V hc
  exact (ConcreteCategory.isIso_iff_bijective _).mpr (h _ U.ι_image_top)

end

variable {T : Scheme.{u}} (j : T ⟶ S)

private theorem cancel_into_affine [IsIso j.appTop] {Z : Scheme.{u}} [IsAffine Z]
    {f g : S ⟶ Z} (h : j ≫ f = j ≫ g) : f = g := by
  apply ext_of_isAffine
  apply (cancel_mono j.appTop).mp
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, h]

private theorem extend_into_affine [IsIso j.appTop] {Z : Scheme.{u}} [IsAffine Z]
    (g : T ⟶ Z) : ∃ f : S ⟶ Z, j ≫ f = g := by
  refine ⟨S.toSpecΓ ≫ Spec.map (g.appTop ≫ inv j.appTop) ≫ Z.isoSpec.inv, ?_⟩
  apply (cancel_mono Z.isoSpec.hom).mp
  rw [Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change j ≫ S.toSpecΓ ≫ Spec.map (g.appTop ≫ inv j.appTop) = g ≫ Z.toSpecΓ
  rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp,
    Category.assoc, IsIso.inv_hom_id, Category.comp_id, Scheme.toSpecΓ_naturality]

/-- Restriction on relative morphisms is bijective whenever flat base change
preserves the isomorphism on functions. -/
theorem bijective_over_pullback [IsAffine S] [CompactSpace T] [QuasiSeparatedSpace T]
    [IsIso j.appTop] (X Y : Over S) [IsAffine X.left] [Flat X.hom] [IsAffine Y.left] :
    Function.Bijective ((Over.pullback j).map : (X ⟶ Y) →
      ((Over.pullback j).obj X ⟶ (Over.pullback j).obj Y)) := by
  let q := pullback.fst X.hom j
  have : IsIso q.appTop :=
    (stacks_isPushout_appTop_of_flat (IsPullback.of_hasPullback X.hom j).flip).isIso_inr_of_isIso
  constructor
  · intro f g h
    apply Over.OverMorphism.ext
    apply cancel_into_affine q
    have he := congrArg (fun k => k.left ≫ pullback.fst Y.hom j) h
    simpa only [Over.pullback_map_left, pullback.lift_fst] using he
  · intro f
    obtain ⟨g, hg⟩ := extend_into_affine q (f.left ≫ pullback.fst Y.hom j)
    have hw : g ≫ Y.hom = X.hom := by
      apply cancel_into_affine q
      rw [← Category.assoc, hg, Category.assoc, pullback.condition, ← Category.assoc]
      change f.left ≫ (Over.pullback j |>.obj Y).hom ≫ j = q ≫ X.hom
      rw [← Category.assoc, f.w]
      exact pullback.condition.symm
    refine ⟨Over.homMk g hw, ?_⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simp only [Over.pullback_map_left, pullback.lift_fst]
      exact hg
    · simp only [Over.pullback_map_left, pullback.lift_snd]
      exact f.w.symm

end FlatHartogs

theorem flatHartogs : FlatHartogsStatement.{u} := by
  intro S _ _ _ _ U hc
  have hg := FlatHartogs.generic_mem U hc
  have hd : IsDominant U.ι := by
    constructor
    rw [DenseRange, Scheme.Opens.range_ι]
    exact U.isOpen.dense ⟨_, hg⟩
  have hi := FlatHartogs.isIso_appTop U hc
  have : CompactSpace U.toScheme := QuasiCompact.compactSpace_of_compactSpace U.ι
  exact ⟨IsSchemeTheoreticallyDominant.of_isDominant _, hi,
    FlatHartogs.bijective_over_pullback U.ι⟩

end Langlands.AlgebraicGeometry
