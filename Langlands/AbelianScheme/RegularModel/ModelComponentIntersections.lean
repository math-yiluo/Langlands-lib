import Langlands.AbelianScheme.RegularModel.IntegralCurveDegree
import Langlands.AbelianScheme.RegularModel.ModelComponentGeometry
import Langlands.AlgebraicGeometry.IrreducibleComponentIncidence
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Intersections of distinct closed-fibre components -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry TopologicalSpace
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme

section Intersections

variable {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}} (x : X ⟶ Spec (.of R))
variable (s t : ModelComponentIndex x)

local notation "f₀" => modelComponentι x s
local notation "g₀" => modelComponentι x t
local notation "p₀" => modelComponentHom x s
local notation "q₀" => modelComponentHom x t
local notation "k" => IsLocalRing.ResidueField R

private theorem not_range_subset_modelComponentι (hst : s ≠ t) :
    ¬Set.range f₀ ⊆ Set.range g₀ := by
  let ι := modelClosedFibreι x
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  rw [range_modelComponentι, range_modelComponentι]
  intro h
  have hle : s.1 ⊆ t.1 := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := h (Set.mem_image_of_mem ι ha)
    exact ι.isEmbedding.injective hab ▸ hb
  exact hst (Subtype.ext (Set.Subset.antisymm hle (s.2.2 t.2.1 hle)))

private theorem componentIntersectionIdeal_ne_bot (hst : s ≠ t) :
    (g₀).ker.comap f₀ ≠ ⊥ := by
  let : IsClosedImmersion (modelClosedFibreι x) := isClosedImmersion_modelClosedFibreι x
  let : IsClosedImmersion g₀ := inferInstanceAs (IsClosedImmersion
    ((modelComponentIdeal x t).subschemeι ≫ modelClosedFibreι x))
  intro hj
  have hsupp := congrArg Scheme.IdealSheafData.support hj
  rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_bot] at hsupp
  apply not_range_subset_modelComponentι x s t hst
  rintro a ⟨b, rfl⟩
  have hb : b ∈ (g₀).ker.support.preimage (f₀).continuous := hsupp.symm ▸ (by trivial)
  change f₀ b ∈ ((g₀).ker.support : Set X) at hb
  rw [Scheme.Hom.support_ker, (g₀).isClosedEmbedding.isClosed_range.closure_eq] at hb
  exact hb

/-- The off-diagonal intersection number is the dimension of the global functions
of the scheme-theoretic intersection over the residue field. -/
theorem modelComponentIntersection_eq_finrankΓ [IsProper x] (hst : s ≠ t)
    (hg : (g₀).ker.IsInvertible) (hdim : topologicalKrullDim (modelComponent x s) ≤ 1) :
    modelComponentIntersection x s t =
      ((pullback.fst f₀ g₀ ≫ p₀).finrankΓ : ℤ) := by
  let : IsIntegral (modelComponent x s) := isIntegral_modelComponent x s
  let : IsClosedImmersion (modelClosedFibreι x) := isClosedImmersion_modelClosedFibreι x
  let : IsClosedImmersion g₀ := inferInstanceAs (IsClosedImmersion
    ((modelComponentIdeal x t).subschemeι ≫ modelClosedFibreι x))
  let J := (g₀).ker.comap f₀
  have hJ : J.IsInvertible :=
    (hg.isLocallyPrincipal.comap f₀).isInvertible (componentIntersectionIdeal_ne_bot x s t hst)
  let : IsFinite (J.subschemeι ≫ p₀) := isFinite_properClosedSubscheme_of_dim_le_one p₀ hdim J
    (componentIntersectionIdeal_ne_bot x s t hst)
  let : (modelComponent x s).Over (Spec (.of k)) := ⟨p₀⟩
  obtain ⟨e⟩ := hg.nonempty_pullback_dual_toModules_iso f₀ hJ
  have hd := (Scheme.Modules.degree_congr k e).trans (degree_dual_toModules_eq_finrankΓ p₀ J hJ)
  let a := pullback.fst f₀ g₀
  let : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst f₀ g₀))
  have heq : a.ker = J := Scheme.IdealSheafData.ker_fst_of_isClosedImmersion g₀ f₀
  have hΓ : (J.subschemeι ≫ p₀).finrankΓ = (a ≫ p₀).finrankΓ := by
    rw [← heq]
    exact ((a ≫ p₀).finrankΓ_eq_of_iso (a.imageι ≫ p₀) (asIso a.toImage) (Iso.refl _)
      (by simp)).symm
  exact hd.trans (congrArg (fun n : ℕ ↦ (n : ℤ)) hΓ)

/-- The off-diagonal entries of the intersection matrix are nonnegative. -/
theorem modelComponentIntersection_nonneg [IsProper x] (hst : s ≠ t)
    (hg : (g₀).ker.IsInvertible) (hdim : topologicalKrullDim (modelComponent x s) ≤ 1) :
    0 ≤ modelComponentIntersection x s t := by
  rw [modelComponentIntersection_eq_finrankΓ x s t hst hg hdim]
  exact Int.natCast_nonneg _

private theorem isFinite_modelComponentIntersection [IsProper x] (hst : s ≠ t)
    (hdim : topologicalKrullDim (modelComponent x s) ≤ 1) :
    IsFinite (pullback.fst f₀ g₀ ≫ p₀) := by
  let : IsIntegral (modelComponent x s) := isIntegral_modelComponent x s
  let : IsClosedImmersion (modelClosedFibreι x) := isClosedImmersion_modelClosedFibreι x
  let : IsClosedImmersion g₀ := inferInstanceAs (IsClosedImmersion
    ((modelComponentIdeal x t).subschemeι ≫ modelClosedFibreι x))
  let a := pullback.fst f₀ g₀
  let : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst f₀ g₀))
  let : IsFinite (a.imageι ≫ p₀) := by
    change IsFinite (a.ker.subschemeι ≫ p₀)
    rw [show a.ker = (g₀).ker.comap f₀ from Scheme.IdealSheafData.ker_fst_of_isClosedImmersion g₀ f₀]
    exact isFinite_properClosedSubscheme_of_dim_le_one p₀ hdim _ (componentIntersectionIdeal_ne_bot x s t hst)
  have ha : IsFinite (a.toImage ≫ (a.imageι ≫ p₀)) := inferInstance
  simpa only [← Category.assoc, Scheme.Hom.toImage_imageι] using ha

private theorem modelComponentIntersection_nonempty_iff :
    Nonempty (pullback f₀ g₀ : Scheme.{u}) ↔ (s.1 ∩ t.1).Nonempty := by
  let ι := modelClosedFibreι x
  let : IsClosedImmersion ι := isClosedImmersion_modelClosedFibreι x
  have hR : (Set.range f₀ ∩ Set.range g₀).Nonempty ↔ (s.1 ∩ t.1).Nonempty := by
    rw [range_modelComponentι, range_modelComponentι, ← Set.image_inter ι.isEmbedding.injective]
    exact Set.image_nonempty
  rw [← hR]
  constructor
  · rintro ⟨z⟩
    have he : f₀ (pullback.fst f₀ g₀ z) = g₀ (pullback.snd f₀ g₀ z) := by
      change (pullback.fst f₀ g₀ ≫ f₀) z = (pullback.snd f₀ g₀ ≫ g₀) z
      rw [pullback.condition]
    exact ⟨_, ⟨_, rfl⟩, ⟨_, he.symm⟩⟩
  · rintro ⟨z, ⟨a, ha⟩, ⟨b, hb⟩⟩
    obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback a b (ha.trans hb.symm)
    exact ⟨w⟩

/-- Distinct components have positive intersection number precisely when they meet. -/
theorem modelComponentIntersection_pos_iff [IsProper x] (hst : s ≠ t)
    (hg : (g₀).ker.IsInvertible) (hdim : topologicalKrullDim (modelComponent x s) ≤ 1) :
    0 < modelComponentIntersection x s t ↔ (s.1 ∩ t.1).Nonempty := by
  rw [modelComponentIntersection_eq_finrankΓ x s t hst hg hdim,
    ← modelComponentIntersection_nonempty_iff x s t]
  let d := pullback.fst f₀ g₀ ≫ p₀
  let : IsFinite d := isFinite_modelComponentIntersection x s t hst hdim
  constructor
  · intro hd
    by_contra hn
    let : IsEmpty (pullback f₀ g₀ : Scheme.{u}) := not_nonempty_iff.mp hn
    let := d.ΓAlgebra
    have hz : d.finrankΓ = 0 := Module.finrank_zero_of_subsingleton
    change 0 < (d.finrankΓ : ℤ) at hd
    rw [hz, Nat.cast_zero] at hd
    exact (lt_irrefl _ hd)
  · intro hn
    let := hn
    exact_mod_cast d.finrankΓ_pos_of_isFinite

/-- The two projections of the scheme-theoretic intersection give the same
residue-field morphism. -/
theorem modelComponentIntersection_maps_to_residueField :
    pullback.fst f₀ g₀ ≫ p₀ = pullback.snd f₀ g₀ ≫ q₀ := by
  have : IsClosedImmersion (Spec.algebraMap R k) := by
    change IsClosedImmersion (Spec.map (CommRingCat.ofHom (algebraMap R k)))
    exact IsClosedImmersion.spec_of_surjective _ IsLocalRing.residue_surjective
  apply (cancel_mono (Spec.algebraMap R k)).mp
  have h₁ := modelComponentHom_comp_residue x s
  have h₂ := modelComponentHom_comp_residue x t
  calc
    (pullback.fst f₀ g₀ ≫ p₀) ≫ Spec.algebraMap R k = pullback.fst f₀ g₀ ≫ (f₀ ≫ x) := by
      rw [← h₁]
      exact Category.assoc _ _ _
    _ = pullback.snd f₀ g₀ ≫ (g₀ ≫ x) :=
      (Category.assoc _ _ _).symm.trans
        ((eq_whisker pullback.condition x).trans (Category.assoc _ _ _))
    _ = (pullback.snd f₀ g₀ ≫ q₀) ≫ Spec.algebraMap R k := by
      rw [← h₂]
      exact (Category.assoc _ _ _).symm

/-- The intersection numbers of distinct components are symmetric. -/
theorem modelComponentIntersection_symm [IsProper x] (hst : s ≠ t)
    (hf : (f₀).ker.IsInvertible) (hg : (g₀).ker.IsInvertible)
    (hs : topologicalKrullDim (modelComponent x s) ≤ 1)
    (ht : topologicalKrullDim (modelComponent x t) ≤ 1) :
    modelComponentIntersection x s t = modelComponentIntersection x t s := by
  rw [modelComponentIntersection_eq_finrankΓ x s t hst hg hs,
    modelComponentIntersection_eq_finrankΓ x t s hst.symm hf ht]
  congr 1
  apply (pullback.fst f₀ g₀ ≫ p₀).finrankΓ_eq_of_iso
    (pullback.fst g₀ f₀ ≫ q₀) (pullbackSymmetry f₀ g₀) (Iso.refl _)
  simpa [Category.assoc] using (modelComponentIntersection_maps_to_residueField x s t).symm

/-- If the intersection degree is the constant-field degree of one component,
the intersection is a rational point of that component over its constants.
The point is regular because the other component cuts out a Cartier ideal.
The other component's constant field embeds into the first one's. -/
theorem modelComponent_regularPoint_and_constants_of_intersection_eq [IsProper x]
    (hst : s ≠ t) (hg : (g₀).ker.IsInvertible)
    (hdim : topologicalKrullDim (modelComponent x s) ≤ 1)
    (heq : modelComponentIntersection x s t = (modelComponentConstantDegree x s : ℤ)) :
    let Cₛ := modelComponent x s
    let Cₜ := modelComponent x t
    let : Algebra k Γ(Cₛ, ⊤) := (p₀).ΓAlgebra
    let : Algebra k Γ(Cₜ, ⊤) := (q₀).ΓAlgebra
    Nonempty (Γ(Cₜ, ⊤) →ₐ[k] Γ(Cₛ, ⊤)) ∧
      ∃ z : Spec Γ(Cₛ, ⊤) ⟶ Cₛ, z ≫ Cₛ.toSpecΓ = 𝟙 _ ∧
        let : Field Γ(Cₛ, ⊤) := (isField_modelComponent_globalSections x s).toField
        IsRegularLocalRing (Cₛ.presheaf.stalk (z (IsLocalRing.closedPoint Γ(Cₛ, ⊤)))) := by
  let Cₛ := modelComponent x s
  let Cₜ := modelComponent x t
  let S : Scheme := pullback f₀ g₀
  let a := pullback.fst f₀ g₀
  let b := pullback.snd f₀ g₀
  let d := a ≫ p₀
  let A := Γ(Cₛ, ⊤)
  let B := Γ(S, ⊤)
  let : Field A := (isField_modelComponent_globalSections x s).toField
  let : IsFinite d := isFinite_modelComponentIntersection x s t hst hdim
  let : IsAffine S := isAffine_of_isAffineHom d
  have hpos : 0 < modelComponentIntersection x s t := by
    rw [heq]
    exact_mod_cast modelComponentConstantDegree_pos x s
  let : Nonempty S := (modelComponentIntersection_nonempty_iff x s t).mpr
    ((modelComponentIntersection_pos_iff x s t hst hg hdim).mp hpos)
  let : Nonempty (⊤ : S.Opens) := ⟨⟨Classical.arbitrary S, trivial⟩⟩
  let : Algebra k A := (p₀).ΓAlgebra
  let : Algebra k Γ(Cₜ, ⊤) := (q₀).ΓAlgebra
  let : Algebra k B := d.ΓAlgebra
  let : Cₛ.Over (Spec (.of k)) := ⟨p₀⟩
  let : S.Over (Spec (.of k)) := ⟨d⟩
  let : IsProper (Cₛ ↘ Spec (.of k)) := inferInstanceAs (IsProper p₀)
  let : IsProper (S ↘ Spec (.of k)) := inferInstanceAs (IsProper d)
  let : Module.Finite k A := Scheme.finite_globalSectionsRingHom_of_isProper
  let : Module.Finite k B := Scheme.finite_globalSectionsRingHom_of_isProper
  let α : A →ₐ[k] B := ⟨a.appTop.hom, fun v ↦ by
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ (p₀).appTop) ≫ a.appTop) v =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ d.appTop) v
    rw [Category.assoc, ← Scheme.Hom.comp_appTop]⟩
  let β : Γ(Cₜ, ⊤) →ₐ[k] B := ⟨b.appTop.hom, fun v ↦ by
    change (((Scheme.ΓSpecIso (.of k)).inv ≫ (q₀).appTop) ≫ b.appTop) v =
      ((Scheme.ΓSpecIso (.of k)).inv ≫ d.appTop) v
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, ← modelComponentIntersection_maps_to_residueField]⟩
  have he : Module.finrank k A = Module.finrank k B := by
    have h := heq.symm.trans (modelComponentIntersection_eq_finrankΓ x s t hst hg hdim)
    change modelComponentConstantDegree x s = (a ≫ p₀).finrankΓ
    exact_mod_cast h
  have hα : Function.Bijective α := ⟨α.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := α.toLinearMap)).mp α.injective⟩
  refine ⟨⟨(AlgEquiv.ofBijective α hα).symm.toAlgHom.comp β⟩, ?_⟩
  let : IsIso a.appTop := (ConcreteCategory.isIso_iff_bijective _).mpr hα
  let e : S ≅ Spec A := S.isoSpec ≪≫ Scheme.Spec.mapIso (asIso a.appTop).op
  have heq' : a ≫ Cₛ.toSpecΓ = e.hom := Scheme.toSpecΓ_naturality a
  let z := e.inv (IsLocalRing.closedPoint A)
  refine ⟨e.inv ≫ a, ?_, ?_⟩
  · rw [Category.assoc, heq', Iso.inv_hom_id]
  change IsRegularLocalRing (Cₛ.presheaf.stalk (a z))
  let : IsIso (e.inv.stalkMap (IsLocalRing.closedPoint A)) :=
    ((isIso_iff_isIso_stalkMap e.inv).mp inferInstance).2 _
  let e' := asIso (e.inv.stalkMap (IsLocalRing.closedPoint A)) ≪≫ stalkClosedPointIso A
  let : Field (S.presheaf.stalk z) :=
    (MulEquiv.isField (Field.toIsField A) e'.commRingCatIsoToRingEquiv.toMulEquiv).toField
  let : IsClosedImmersion (modelClosedFibreι x) := isClosedImmersion_modelClosedFibreι x
  let : IsClosedImmersion g₀ := inferInstanceAs (IsClosedImmersion
    ((modelComponentIdeal x t).subschemeι ≫ modelClosedFibreι x))
  let : IsClosedImmersion a := inferInstanceAs (IsClosedImmersion (pullback.fst f₀ g₀))
  let : IsIntegral Cₛ := isIntegral_modelComponent x s
  let : IsLocallyNoetherian Cₛ := LocallyOfFiniteType.isLocallyNoetherian p₀
  let J := (g₀).ker.comap f₀
  have hJ : J.IsInvertible :=
    (hg.isLocallyPrincipal.comap f₀).isInvertible (componentIntersectionIdeal_ne_bot x s t hst)
  obtain ⟨U, hU, u, hu, hUeq⟩ := hJ (a z)
  let v := Cₛ.presheaf.germ U.1 (a z) hU u
  have hker := IsLocalRing.ker_eq_maximalIdeal (a.stalkMap z).hom (a.stalkMap_surjective z)
  have hm : IsLocalRing.maximalIdeal (Cₛ.presheaf.stalk (a z)) = Ideal.span {v} := by
    rw [← hker, a.ker_stalkMap U z hU, Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
      hUeq, Ideal.map_span, Set.image_singleton]
  let : Nonempty U.1 := ⟨⟨a z, hU⟩⟩
  have hv : v ≠ 0 :=
    (map_ne_zero_iff (Cₛ.presheaf.germ U.1 (a z) hU).hom
      (germ_injective_of_isIntegral Cₛ (a z) hU)).mpr (mem_nonZeroDivisors_iff_ne_zero.mp hu)
  have hn : ¬IsField (Cₛ.presheaf.stalk (a z)) := by
    intro h
    exact hv (Ideal.span_singleton_eq_bot.mp (hm.symm.trans (IsLocalRing.isField_iff_maximalIdeal_eq.mp h)))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [hm, Submodule.spanFinrank_singleton hv]
  by_contra! hdim'
  let : Ring.KrullDimLE 0 (Cₛ.presheaf.stalk (a z)) :=
    Ring.krullDimLE_iff.mpr (ENat.WithBot.lt_add_one_iff.mp (by simpa using hdim'))
  exact hn Ring.KrullDimLE.isField_of_isDomain

end Intersections

open Langlands.AlgebraicGeometry.ComponentIncidence in
/-- The graph of positive intersections is connected for a connected closed fibre
with invertible component ideals and one-dimensional components. -/
theorem connected_intersectionGraph_of_modelComponents
    {R : Type u} [CommRing R] [IsLocalRing R] {X : Scheme.{u}}
    (x : X ⟶ Spec (.of R)) [IsProper x] [ConnectedSpace (modelClosedFibre x)]
    {V : Type*} (e : V ≃ ModelComponentIndex x)
    (hI : ∀ s, (modelComponentι x s).ker.IsInvertible)
    (hD : ∀ s, topologicalKrullDim (modelComponent x s) ≤ 1)
    (hS : Matrix.IsSymm (fun i j ↦ modelComponentIntersection x (e i) (e j) : Matrix V V ℤ)) :
    (intersectionGraph (fun i j ↦ modelComponentIntersection x (e i) (e j)) hS).Connected := by
  let Y := modelClosedFibre x
  let k := IsLocalRing.ResidueField R
  let : Y.Over (Spec (.of k)) := ⟨modelClosedFibreHom x⟩
  let : IsProper (Y ↘ Spec (.of k)) := inferInstanceAs (IsProper (modelClosedFibreHom x))
  let : IsNoetherian Y := Scheme.Modules.isNoetherian_of_isProper k (X := Y)
  let G := intersectionGraph (fun i j ↦ modelComponentIntersection x (e i) (e j)) hS
  obtain ⟨hne, hchain⟩ := (connectedSpace_iff_componentChains_of_noetherian (A := Y)).mp inferInstance
  have : Nonempty V := hne.map e.symm
  refine ⟨?_⟩
  intro i j
  have hstep (s t : ModelComponentIndex x) (h : irreducibleComponentIncidence Y s t) :
      Relation.ReflTransGen G.Adj (e.symm s) (e.symm t) := by
    by_cases hst : s = t
    · subst t
      exact Relation.ReflTransGen.refl
    · apply Relation.ReflTransGen.single
      change e.symm s ≠ e.symm t ∧ 0 < modelComponentIntersection x (e (e.symm s)) (e (e.symm t))
      rw [e.apply_symm_apply, e.apply_symm_apply]
      exact ⟨e.symm.injective.ne hst,
        (modelComponentIntersection_pos_iff x s t hst (hI t) (hD s)).mpr h⟩
  apply (G.reachable_iff_reflTransGen i j).mpr
  simpa only [Equiv.symm_apply_apply, Function.onFun] using
    Relation.ReflTransGen.lift' e.symm (fun s t h ↦ hstep s t h) (e i) (e j) (hchain (e i) (e j))

end Langlands.AbelianScheme
