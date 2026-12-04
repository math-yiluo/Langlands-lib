/-
The proofs of `sections_exact_of_left_exact`, `chains_bounded`, `epi_of_shortExact` and
`of_shortExact_of_isFlasque₁₂` in this file are adapted from the proofs of
`TopCat.Sheaf.sections_exact_of_left_exact` in `Mathlib/Topology/Sheaves/AddCommGrpCat.lean` and of
`TopCat.Sheaf.IsFlasque.structured_arrows_elements_sheaf_chains_bounded`,
`TopCat.Sheaf.IsFlasque.epi_of_shortExact` and `TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂`
in `Mathlib/Topology/Sheaves/Flasque.lean` of Mathlib
(https://github.com/leanprover-community/mathlib4), commit
56a005855ea17e0b0958f73ec801ae140b0a1679. The source files carry the following notice.

  Copyright (c) 2026 Brian Nugent. All rights reserved.
  Released under Apache 2.0 license as described in the file LICENSE.

Mathlib's license, the Apache License, Version 2.0, is retained at `licenses/Mathlib/LICENSE`.
Modified in Langlands-lib, 3 December 2026: the results, stated there for sheaves of abelian
groups, are adapted to sheaves of modules over a commutative ring. The vanishing of ordinary
cohomology, `isZero_ordinaryCohomology_succ_of_isFlasque`, is not taken from Mathlib.
-/
import Langlands.Cohomology.CompactSoft.AcyclicityProof
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.LocallySurjective
import Mathlib.CategoryTheory.Sites.EpiMono

/-! # Flasque sheaves of modules have no higher ordinary cohomology -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat TopCat.Presheaf
open scoped AlgebraicGeometry

namespace Langlands.Cohomology.ModuleFlasque

variable {X : TopCat.{u}} {R : Type u} [CommRing R] {U : Opens X}

/-- Sections over an open set of a left exact sequence of module sheaves are left exact. -/
lemma sections_exact_of_left_exact {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (hS : S.Exact) (hf : Mono S.f) (s : S.X₂.obj.obj (op U))
    (h : S.g.hom.app (op U) s = 0) :
    ∃ t : S.X₁.obj.obj (op U), S.f.hom.app (op U) t = s := by
  have hS' := (((Functor.preservesFiniteLimits_tfae
    (TopCat.Sheaf.forget (ModuleCat.{u} R) X)).out 2 4 rfl rfl).mpr inferInstance S ⟨hS, hf⟩).left
  let F := (evaluation (Opens X)ᵒᵖ (ModuleCat.{u} R)).obj (op U)
  exact (ShortComplex.moduleCat_exact_iff _).mp
    (((Functor.exact_tfae F).out 2 4 rfl rfl).mpr ⟨inferInstance, inferInstance⟩ _ hS') _ h

variable {F G : TopCat.Sheaf (ModuleCat.{u} R) X} (g : F ⟶ G) (s : G.obj.obj (op U))

/-- Sections of `F` over open subsets of `U` that `g` sends to the restriction of `s`. -/
abbrev Under := StructuredArrow (Functor.elementsMk _ _ s) (Functor.whiskerRight g.hom
  (CategoryTheory.forget (ModuleCat.{u} R))).mapElements

lemma chains_bounded (c : Set (Under g s))
    (h : IsChain (fun x y ↦ Nonempty (y ⟶ x)) c) : ∃ ub, ∀ a ∈ c, Nonempty (ub ⟶ a) := by
  let f : c → (Opens X) := fun x => x.1.right.1.unop
  obtain ⟨t, ht, _⟩ : ∃! s_1, IsGluing F.obj f (fun x => x.val.right.2) s_1 := by
    refine Sheaf.existsUnique_gluing F _ _ (fun i j ↦ ?_)
    obtain (rfl | h₁ | h₁) : i = j ∨ Nonempty (i.val ⟶ j.val) ∨ Nonempty (j.val ⟶ i.val) := by
      grind [Subtype.ext_iff, h i.property j.property]
    · rfl
    all_goals
      rw [← h₁.some.2.map_val ]
      dsimp
      rw [← Functor.map_comp_apply]
      rfl
  have le₁ : iSup f ≤ U := iSup_le <| fun j => leOfHom j.1.hom.1.unop
  have le₂ : ∀ i, i ∈ c → unop i.right.1 ≤ iSup f := fun i hi ↦ le_iSup f ⟨i, hi⟩
  use StructuredArrow.mk (Functor.Elements.homMk (homOfLE le₁).op (TopCat.Sheaf.eq_app_of_locally_eq ht
      (fun i ↦ leOfHom i.1.hom.1.unop) (fun i ↦ (i.1.hom.map_val).symm)).symm :
      Functor.elementsMk _ _ s ⟶ (Functor.whiskerRight g.hom
      (CategoryTheory.forget (ModuleCat.{u} R))).mapElements.obj (Functor.elementsMk _ _ t))
  exact fun i hi => Nonempty.intro (StructuredArrow.homMk (Functor.Elements.homMk
    (homOfLE (le₂ i hi)).op (ht ⟨i, hi⟩)) (by cat_disch))

set_option backward.isDefEq.respectTransparency false in
/-- In a short exact sequence of module sheaves with flasque first term, sections over every open
set surject. -/
theorem epi_of_shortExact {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (hS : S.ShortExact) [TopCat.Sheaf.IsFlasque S.X₁] : Epi (S.g.1.app (op U)) := by
  refine (ModuleCat.epi_iff_surjective _).mpr (fun s ↦ ?_)
  obtain ⟨t, ht⟩ := exists_maximal_of_chains_bounded
    (chains_bounded S.g s) (fun ⟨f⟩ ⟨g⟩ ↦ ⟨g ≫ f⟩)
  have tle : t.right.1.unop ≤ U := leOfHom t.hom.1.unop
  have tcomp : s |_ t.right.1.unop = S.g.hom.app t.right.1 t.right.2 :=
      t.hom.map_val
  have : U ≤ t.right.1.unop := by
    intro x hx
    have := (Sheaf.isLocallySurjective_iff_epi S.g).mpr hS.epi_g
    obtain ⟨W, Wle, ⟨t₁, ht₁⟩, hW⟩ := (isLocallySurjective_iff S.g.hom).mp this U s x hx
    let t₂ := t.right.2 |_ (t.right.1.unop ⊓ W) - t₁ |_ (t.right.1.unop ⊓ W)
    have : (S.g.hom.app (op (t.right.1.unop ⊓ W))) t₂ = 0 := by
      simp [map_restrict, ← tcomp, restrict_restrict, ht₁, t₂]
    obtain ⟨t₃, ht₃⟩ := sections_exact_of_left_exact hS.1 hS.2 t₂ this
    obtain ⟨t₄, (ht₄ : t₄ |_ (t.right.1.unop ⊓ W) = t₃)⟩ := (ModuleCat.epi_iff_surjective
      (S.X₁.obj.map (homOfLE inf_le_right).op)).mp inferInstance t₃
    let f : Fin 2 → Opens X := ![t.right.1.unop, W]
    let sf : (i : Fin 2) → S.X₂.obj.obj (op (f i))
    | 0 => t.right.2
    | 1 => t₁ + (S.f.hom.app (op W)) t₄
    have : sf 0 |_ (t.right.1.unop ⊓ W) = sf 1 |_ (t.right.1.unop ⊓ W) := by
      dsimp [sf, f]
      have hsum : (t₁ + (S.f.hom.app (op W)) t₄) |_ (t.right.1.unop ⊓ W) =
          t₁ |_ (t.right.1.unop ⊓ W) + (S.f.hom.app (op W) t₄) |_ (t.right.1.unop ⊓ W) :=
        map_add _ _ _
      rw [hsum, ← map_restrict, ht₄, ht₃]
      simp [t₂]
    obtain ⟨t₅, ht₅, _⟩ : ∃! t₅, IsGluing S.X₂.obj f sf t₅ := by
      apply Sheaf.existsUnique_gluing
      simp only [IsCompatible, Fin.forall_fin_two]
      refine ⟨⟨rfl, this⟩, Eq.symm ?_, rfl⟩
      apply_fun (fun s ↦ restrictOpen s (W ⊓ t.right.1.unop) (le_of_eq (inf_comm _ _))) at this
      rw [restrict_restrict, restrict_restrict] at this
      exact this
    have le : iSup f ≤ U := iSup_le_iff.mpr (Fin.forall_fin_two.mpr ⟨tle, Wle⟩)
    let t₆ : Under S.g s :=
      StructuredArrow.mk (S := Functor.elementsMk _ _ s)
        (T := (Functor.whiskerRight S.g.hom (CategoryTheory.forget (ModuleCat.{u} R))).mapElements)
        (Y := Functor.elementsMk _ _ t₅) <| Functor.Elements.homMk (homOfLE le).op (by
          refine (TopCat.Sheaf.eq_app_of_locally_eq ht₅ (by rw [Fin.forall_fin_two]; exact ⟨tle, Wle⟩) ?_).symm
          rw [Fin.forall_fin_two]
          refine ⟨tcomp.symm, ?_⟩
          simp only [Fin.isValue, map_add, homOfLE_leOfHom, sf, f]
          have : (S.f.hom.app (op W) ≫ S.g.hom.app (op W)) = 0 := by
            rw [← NatTrans.comp_app, ← ObjectProperty.FullSubcategory.comp_hom, S.zero]
            rfl
          simp [← CategoryTheory.comp_apply, this, ht₁]
          rfl)
    have : Nonempty (t₆ ⟶ t) := Nonempty.intro (StructuredArrow.homMk (Functor.Elements.homMk
      (homOfLE (le_iSup f 0)).op (ht₅ 0)) (by cat_disch))
    exact leOfHom ((ht t₆) this).some.right.1.unop ((le_iSup f 1) hW)
  exact ⟨t.right.2 |_ U, by simp [map_restrict, ← tcomp, restrict_restrict]⟩

/-- In a short exact sequence of module sheaves whose first two terms are flasque, the third term
is flasque. -/
theorem of_shortExact_of_isFlasque₁₂ {S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)}
    (hS : S.ShortExact) [TopCat.Sheaf.IsFlasque S.X₁] [TopCat.Sheaf.IsFlasque S.X₂] :
    TopCat.Sheaf.IsFlasque S.X₃ where
  epi {U V} i := by
    have : Epi (S.g.1.app U ≫ S.X₃.obj.map i) := by
      rw [← S.g.hom.naturality i]
      exact CategoryTheory.epi_comp' inferInstance (epi_of_shortExact hS)
    exact CategoryTheory.epi_of_epi (S.g.1.app U) (S.X₃.obj.map i)

/-- Flasque sheaves of modules on a topological space have no higher ordinary cohomology. -/
theorem isZero_ordinaryCohomology_succ_of_isFlasque (n : ℕ)
    (F : TopCat.Sheaf (ModuleCat.{u} R) X) [TopCat.Sheaf.IsFlasque F] :
    IsZero ((TopologicalDerivedSections.ordinaryCohomology X R (n + 1)).obj F) := by
  let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{u} R) X)
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  let T := Sheaf.CompactSupport.globalSections (X := X) (R := R)
  change IsZero ((T.rightDerived (n + 1)).obj F)
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition _)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
        inferInstance inferInstance
    have : Epi (T.map S.g) := epi_of_shortExact hS (U := ⊤)
    have he : (T.rightDerived 0).map S.g =
        T.rightDerivedZeroIsoSelf.hom.app S.X₂ ≫ T.map S.g ≫
          T.rightDerivedZeroIsoSelf.inv.app S.X₃ := by
      rw [← Category.assoc, ← T.rightDerivedZeroIsoSelf.hom.naturality,
        Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    have : Epi ((T.rightDerived 0).map S.g) := by
      rw [he]
      infer_instance
    have : Epi (DerivedPlus.rightDerivedδ T hS 0 1 rfl) :=
      DerivedPlus.epi_rightDerivedδ_of_isZero T hS 0 1 rfl
        (T.isZero_rightDerived_obj_injective_succ 0 (Injective.under F))
    exact IsZero.of_epi_eq_zero _ (zero_of_epi_comp _
      (DerivedPlus.rightDerived_map_comp_δ T hS 0 1 rfl))
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition _)
    have hS : S.ShortExact :=
      ShortComplex.ShortExact.mk'
        (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
        inferInstance inferInstance
    have : TopCat.Sheaf.IsFlasque S.X₂ :=
      CompactSoft.isFlasque_of_injective (Injective.under F)
    have hQ : TopCat.Sheaf.IsFlasque S.X₃ := of_shortExact_of_isFlasque₁₂ hS
    have : Epi (DerivedPlus.rightDerivedδ T hS (n + 1) (n + 1 + 1) rfl) :=
      DerivedPlus.epi_rightDerivedδ_of_isZero T hS _ _ rfl
        (T.isZero_rightDerived_obj_injective_succ (n + 1) (Injective.under F))
    exact IsZero.of_epi (DerivedPlus.rightDerivedδ T hS (n + 1) (n + 1 + 1) rfl)
      (ih S.X₃)

end Langlands.Cohomology.ModuleFlasque
