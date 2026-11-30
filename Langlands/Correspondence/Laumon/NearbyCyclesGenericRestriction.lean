import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence
import WeilConjectures.SixFunctors.NearbyCycles.ExchangeGenericUnit
import WeilConjectures.TraceFormula.Specialization.NearbyCyclesTateTwist

/-!
# Specialization and the restriction of the generic fibre

Let `N` be a nearby-cycles model, `g : G ⟶ N.generic`, and `M` the model with the total space,
special fibre and `i` of `N`, generic fibre `G`, `j_M = g ≫ j_N` and `ε_M = g ≫ ε_N`. Let
`φ : M ⟶ N` be a morphism of models over the identities with `φ.total = 𝟙` and
`φ.generic = g`. The module proves that the specialization map of `N` followed by the comparison
`L(𝟙)^* ≅ 𝟭`, pullback exchange `α_φ`, `Ψ_M(L(𝟙)^* ≅ 𝟭)` is the specialization map of `M`
(`twistSpecializationMap_comp_pullbackExchange_of_total_eq_id`). The specialization maps are
the weil-conjectures `NearbyCyclesModel.twistSpecializationMap` of identifications
`Lε^* A ≅ Lj^* W` that correspond to each other under `g`. The variant
`twistSpecializationMap_comp_pullbackExchange_of_total_eq_id_of_comp` treats the identifications
`Lε^* A ≅ Lj^* Lp^* A ≅ Lj^* W` given by factorizations `ε = j ≫ p`. The model `M` is passed
with an equation `hM`, and `φ`, `W` with heterogeneous equalities, so that the theorems apply to
models that are equal to this form without being syntactically of it.

The proof uses the weil-conjectures description of `α_φ` by the unit of `Lg^* ⊣ Rg_*`
(`NearbyCyclesModel.Hom.pullbackExchange_app_of_total_eq_id`) and the diagram chase
`twistSpecialization_restriction_aux` in arbitrary categories.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

section Abstract

/-- The abstract form of the compatibility of specialization maps with the restriction of the
generic fibre. -/
theorem twistSpecialization_restriction_aux {CX CT CN CG CS : Type*} [Category CX]
    [Category CT] [Category CN] [Category CG] [Category CS]
    {Lε : CX ⥤ CN} {Lj : CT ⥤ CN} {Rj : CN ⥤ CT} (adjj : Lj ⊣ Rj)
    {Lg : CN ⥤ CG} {Rg : CG ⥤ CN} (adjg : Lg ⊣ Rg)
    {Ljg : CT ⥤ CG} {Rjg : CG ⥤ CT} (adjjg : Ljg ⊣ Rjg)
    {Lεg : CX ⥤ CG} (Li : CT ⥤ CS) {L1S : CS ⥤ CS} {L1T : CX ⥤ CX}
    (IS : L1S ≅ 𝟭 CS) (IT : L1T ≅ 𝟭 CX) (cj : Ljg ≅ Lj ⋙ Lg) (cε : Lεg ≅ Lε ⋙ Lg)
    {A : CX} {W : CT} (eN : Lε.obj A ≅ Lj.obj W) (eM : Lεg.obj A ≅ Ljg.obj W)
    (heM : eM.hom = cε.hom.app A ≫ Lg.map eN.hom ≫ cj.inv.app W)
    (t : Lεg.obj A ⟶ Lεg.obj A) (ht : t = 𝟙 _)
    (α : L1S.obj (Li.obj (Rj.obj (Lε.obj A))) ⟶ Li.obj (Rjg.obj (Lεg.obj (L1T.obj A))))
    (hα : α = IS.hom.app (Li.obj (Rj.obj (Lε.obj A))) ≫ Li.map (Rj.map (adjg.unit.app (Lε.obj A)) ≫
        (conjugateIsoEquiv (adjj.comp adjg) adjjg cj).hom.app (Lg.obj (Lε.obj A)) ≫
        Rjg.map (cε.inv.app A ≫ t ≫ Lεg.map (IT.inv.app A)))) :
    Li.map (adjj.unit.app W ≫ Rj.map eN.inv) ≫ IS.inv.app _ ≫ α ≫
        Li.map (Rjg.map (Lεg.map (IT.hom.app A))) =
      Li.map (adjjg.unit.app W ≫ Rjg.map eM.inv) := by
  subst hα ht
  have hinv : eM.inv = cj.hom.app W ≫ Lg.map eN.inv ≫ cε.inv.app A := by
    rw [← cancel_epi eM.hom, Iso.hom_inv_id, heM]
    simp
  have hu : adjjg.unit.app W ≫ Rjg.map (cj.hom.app W) = adjj.unit.app W ≫
      Rj.map (adjg.unit.app (Lj.obj W)) ≫
        (conjugateIsoEquiv (adjj.comp adjg) adjjg cj).hom.app (Lg.obj (Lj.obj W)) := by
    have h := unit_conjugateEquiv (adjj.comp adjg) adjjg cj.hom W
    simp only [Adjunction.comp_unit_app, Functor.comp_obj, Category.assoc] at h
    exact h.symm
  have hc : Rj.map (Rg.map (Lg.map eN.inv)) ≫
      (conjugateIsoEquiv (adjj.comp adjg) adjjg cj).hom.app (Lg.obj (Lε.obj A)) =
      (conjugateIsoEquiv (adjj.comp adjg) adjjg cj).hom.app (Lg.obj (Lj.obj W)) ≫
        Rjg.map (Lg.map eN.inv) :=
    (conjugateIsoEquiv (adjj.comp adjg) adjjg cj).hom.naturality (Lg.map eN.inv)
  have hg : adjg.unit.app (Lj.obj W) ≫ Rg.map (Lg.map eN.inv) =
      eN.inv ≫ adjg.unit.app (Lε.obj A) :=
    (adjg.unit.naturality eN.inv).symm
  have hT : Rjg.map (cε.inv.app A ≫ 𝟙 _ ≫ Lεg.map (IT.inv.app A)) ≫
      Rjg.map (Lεg.map (IT.hom.app A)) = Rjg.map (cε.inv.app A) := by
    rw [← Rjg.map_comp, Category.id_comp, Category.assoc, ← Lεg.map_comp, Iso.inv_hom_id_app]
    simp
  have key : adjjg.unit.app W ≫ Rjg.map eM.inv = adjj.unit.app W ≫ Rj.map eN.inv ≫
      Rj.map (adjg.unit.app (Lε.obj A)) ≫
        (conjugateIsoEquiv (adjj.comp adjg) adjjg cj).hom.app (Lg.obj (Lε.obj A)) ≫
          Rjg.map (cε.inv.app A) := by
    calc adjjg.unit.app W ≫ Rjg.map eM.inv
        = (adjjg.unit.app W ≫ Rjg.map (cj.hom.app W)) ≫ Rjg.map (Lg.map eN.inv) ≫
            Rjg.map (cε.inv.app A) := by
          rw [hinv]
          simp only [Functor.map_comp, Category.assoc]
      _ = adjj.unit.app W ≫ Rj.map (adjg.unit.app (Lj.obj W) ≫ Rg.map (Lg.map eN.inv)) ≫
            (conjugateIsoEquiv (adjj.comp adjg) adjjg cj).hom.app (Lg.obj (Lε.obj A)) ≫
              Rjg.map (cε.inv.app A) := by
          rw [hu, Functor.map_comp]
          simp only [Category.assoc]
          rw [reassoc_of% hc]
      _ = _ := by
          rw [hg, Functor.map_comp]
          simp only [Category.assoc]
  rw [key]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_app_assoc, ← Li.map_comp, ← Li.map_comp]
  congr 1
  simp only [Category.assoc, hT]

/-- Moving an isomorphism `F ≅ G₁ ⋙ G₂` past the image of a morphism `v`. -/
theorem comp_isoMap_aux {C E D : Type*} [Category C] [Category E] [Category D]
    {F : C ⥤ D} {G₁ : C ⥤ E} {G₂ : E ⥤ D} (c : F ≅ G₁ ⋙ G₂) {P Q : C} (v : P ≅ Q)
    {S : D} {T : E} (x : S ⟶ F.obj P) (y : S ⟶ G₂.obj T) (z : T ⟶ G₁.obj P)
    (h : x ≫ c.hom.app P = y ≫ G₂.map z) :
    x ≫ F.map v.hom = y ≫ G₂.map (z ≫ G₁.map v.hom) ≫ c.inv.app Q := by
  rw [← cancel_mono (c.hom.app Q)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [c.hom.naturality, reassoc_of% h]
  simp

end Abstract

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X X' G : Scheme.{u}}

/-- **Specialization commutes with the restriction of the generic fibre.** -/
theorem twistSpecializationMap_comp_pullbackExchange_of_total_eq_id
    (N : NearbyCyclesModel X X') (g : G ⟶ N.generic) {j : G ⟶ N.total} {e : G ⟶ X}
    (hj : g ≫ N.j = j) (he : g ≫ N.ε = e) (M : NearbyCyclesModel X X')
    (hM : M = ⟨N.total, G, j, N.i, e⟩) (φ : M.Hom N (𝟙 X) (𝟙 X'))
    (ht : HEq φ.total (𝟙 N.total)) (hg : HEq φ.generic g)
    {A : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X))}
    {W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology N.total) Ab.{u + 1})
      (condensedRingObj Λ N.total))}
    {W' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology M.total) Ab.{u + 1})
      (condensedRingObj Λ M.total))} (hW : HEq W W')
    (eN : L((N.ε)^*⟦Λ⟧).obj A ≅ L((N.j)^*⟦Λ⟧).obj W)
    (eM : L((M.ε)^*⟦Λ⟧).obj A ≅ L((M.j)^*⟦Λ⟧).obj W')
    (heM : HEq eM.hom ((leftDerivedUpperStarCompOfEq Λ he).hom.app A ≫
      L((g)^*⟦Λ⟧).map eN.hom ≫ (leftDerivedUpperStarCompOfEq Λ hj).inv.app W)) :
    HEq (N.twistSpecializationMap Λ eN ≫ (leftDerivedUpperStarId Λ X').inv.app _ ≫
        (φ.pullbackExchange Λ).app A ≫
          (M.nearbyCycles Λ).map ((leftDerivedUpperStarId Λ X).hom.app A))
      (M.twistSpecializationMap Λ eM) := by
  subst hM hj he
  obtain rfl := eq_of_heq hW
  apply heq_of_eq
  exact twistSpecialization_restriction_aux (derivedUpperStarLowerStarAdjunction Λ N.j)
    (derivedUpperStarLowerStarAdjunction Λ g) (derivedUpperStarLowerStarAdjunction Λ (g ≫ N.j))
    L((N.i)^*⟦Λ⟧) (leftDerivedUpperStarId Λ X') (leftDerivedUpperStarId Λ X)
    (leftDerivedUpperStarComp Λ g N.j) (leftDerivedUpperStarComp Λ g N.ε) eN eM
    (eq_of_heq heM) _ (eqToHom_refl _ _) _
    (NearbyCyclesModel.Hom.pullbackExchange_app_of_total_eq_id Λ N g _ rfl φ (eq_of_heq ht)
      (eq_of_heq hg) A)

/-- `twistSpecializationMap_comp_pullbackExchange_of_total_eq_id` for the specialization maps of
the isomorphisms `Lε^* A ≅ Lj^* Lp^* A ≅ Lj^* W` given by factorizations `ε = j ≫ p`. -/
theorem twistSpecializationMap_comp_pullbackExchange_of_total_eq_id_of_comp
    (N : NearbyCyclesModel X X') (g : G ⟶ N.generic) {j : G ⟶ N.total} {e : G ⟶ X}
    (hj : g ≫ N.j = j) (he : g ≫ N.ε = e) (M : NearbyCyclesModel X X')
    (hM : M = ⟨N.total, G, j, N.i, e⟩) (φ : M.Hom N (𝟙 X) (𝟙 X'))
    (ht : HEq φ.total (𝟙 N.total)) (hg : HEq φ.generic g)
    {p : N.total ⟶ X} {p' : M.total ⟶ X} (hp : HEq p p') (hN : N.j ≫ p = N.ε)
    (hM' : M.j ≫ p' = M.ε)
    (A : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    {W : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology N.total) Ab.{u + 1})
      (condensedRingObj Λ N.total))}
    {W' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology M.total) Ab.{u + 1})
      (condensedRingObj Λ M.total))} (hW : HEq W W')
    (v : L((p)^*⟦Λ⟧).obj A ≅ W) (v' : L((p')^*⟦Λ⟧).obj A ≅ W') (hv : HEq v v') :
    HEq (N.twistSpecializationMap Λ
        ((leftDerivedUpperStarCompOfEq Λ hN).app A ≪≫ L((N.j)^*⟦Λ⟧).mapIso v) ≫
          (leftDerivedUpperStarId Λ X').inv.app _ ≫ (φ.pullbackExchange Λ).app A ≫
            (M.nearbyCycles Λ).map ((leftDerivedUpperStarId Λ X).hom.app A))
      (M.twistSpecializationMap Λ
        ((leftDerivedUpperStarCompOfEq Λ hM').app A ≪≫ L((M.j)^*⟦Λ⟧).mapIso v')) := by
  refine twistSpecializationMap_comp_pullbackExchange_of_total_eq_id Λ N g hj he M hM φ ht hg hW
    _ _ ?_
  subst hM hj he
  have hp' := eq_of_heq hp
  subst hp'
  have hW' := eq_of_heq hW
  subst hW'
  have hv' := eq_of_heq hv
  subst hv'
  exact heq_of_eq (comp_isoMap_aux (leftDerivedUpperStarCompOfEq Λ (rfl : g ≫ N.j = g ≫ N.j)) v
    _ _ _ (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ (a := g) (b := N.j) (c := p)
      (ab := g ≫ N.j) (bc := N.ε) (abc := g ≫ N.ε) rfl hN hM' rfl A))

end Langlands.Henniart.Laumon
