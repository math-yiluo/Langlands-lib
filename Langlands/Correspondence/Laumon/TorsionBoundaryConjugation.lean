import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import WeilConjectures.AlgebraicGeometry.Sites.GaloisModule
import WeilConjectures.AlgebraicGeometry.GaloisPointGeometricComparison
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.DescentStalk
import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.CospecializationSections

/-!
# Conjugating the local Galois modules of an étale sheaf on a curve

Let `C` be an integral scheme, `U ⊆ C` a nonempty open, `Ω = K(C)^sep` and `F` an étale sheaf of
`Λ`-modules on `U`. At a place `Q` (a prime of the integral closure of `Γ(C, W)` in `Ω`), the
local Galois module `torsionBoundaryModule Λ F Q` is the fibre of the pullback of `F` to the
punctured henselian neighbourhood `Spec K_Q → U` at the Galois point `Spec Ω → Spec K_Q`, with
its action of `Gal(Ω / K_Q)`. This module identifies the local Galois modules at two places `Q`
and `Q'` along any `τ ∈ Gal(Ω / K(C))`, compatibly with the Galois actions conjugated by `τ`,
and deduces that the torsion Swan conductor is invariant under this conjugation.

* `AlgebraicGeometry.Scheme.pointSmallEtalePrecompHom`: an endomorphism `a` of `Spec Ω` with
  `a ≫ s = s'` gives a morphism of geometric points `pointSmallEtale s' ⟶ pointSmallEtale s`, and
  hence maps of stalks; `presheafFiber_pointSmallEtalePrecompHom_comp_apply` and
  `presheafFiber_pointSmallEtalePrecompHom_id_apply` give their functoriality.
* `galoisFiberUpperStarIso`: for `h : Spec L → X`, the fibre of `h^* F` at the Galois point
  `Spec Ω → Spec L` is the stalk of `F` at `Spec Ω → Spec L → X`;
  `galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom` shows that the action of
  `σ ∈ Gal(Ω / L)` on the fibre is the map of stalks given by `Spec σ`.
* `galoisFiberConj` and `galoisFiberConj_presheafFiberAct`: an automorphism `a` of `Spec Ω`
  carrying one geometric point of `X` to another identifies the two Galois fibres, and carries
  the action of `σ` to that of `σ'` when `a ≫ Spec σ = Spec σ' ≫ a`.
* `specAlgebraMap_henselianPoint`: the geometric point `Spec Ω → Spec K_Q → U` is the geometric
  generic point `curveGeometricGenericPoint U` for every place `Q`.
* `torsionBoundaryConj` and `torsionBoundaryConj_ρ`: for `τ ∈ Gal(Ω / K(C))`, `Spec τ` fixes the
  geometric generic point, which gives an additive isomorphism of the local Galois modules at
  `Q` and `Q'` carrying the action of `σ` to that of `σ'` whenever `σ' ∘ τ = τ ∘ σ`.
* `torsionBoundarySwan` is the integral defining `torsionCompletionSwan`, for an arbitrary finite
  field `κ` and map `φ` to the decomposition group (`torsionCompletionSwan_eq_torsionBoundarySwan`),
  and `torsionBoundarySwan_conj` shows that it does not change when `φ` is conjugated by `τ`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Scheme

section PointHom

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] {s s' : Spec (.of Ω) ⟶ S}

/-- The morphism of geometric points `pointSmallEtale s' ⟶ pointSmallEtale s` given by an
endomorphism `a` of `Spec Ω` with `a ≫ s = s'`: on fibre functors it sends a lift `x` of `s` to
the lift `a ≫ x` of `s'`. -/
def pointSmallEtalePrecompHom (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : a ≫ s = s') :
    pointSmallEtale s' ⟶ pointSmallEtale s where
  hom :=
    { app U := ↾fun x ↦ Over.homMk (a ≫ x.left) (by
        rw [Category.assoc]
        exact (congrArg (fun z ↦ a ≫ z) x.w).trans h)
      naturality U V f := by
        apply ConcreteCategory.hom_ext
        intro x
        apply Over.OverMorphism.ext
        exact (Category.assoc _ _ _).symm }

@[simp]
lemma pointSmallEtalePrecompHom_hom_app_left (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : a ≫ s = s')
    (U : S.Etale) (x : (pointSmallEtale s).fiber.obj U) :
    ((pointSmallEtalePrecompHom a h).hom.app U x).left = a ≫ x.left :=
  rfl

variable {A : Type*} [Category* A] [HasColimitsOfSize.{u, u} A]

@[reassoc (attr := simp)]
lemma toPresheafFiber_pointSmallEtalePrecompHom (a : Spec (.of Ω) ⟶ Spec (.of Ω)) (h : a ≫ s = s')
    (U : S.Etale) (x : (pointSmallEtale s).fiber.obj U) (P : S.Etaleᵒᵖ ⥤ A) :
    (pointSmallEtale s).toPresheafFiber U x P ≫
        (GrothendieckTopology.Point.Hom.presheafFiber (pointSmallEtalePrecompHom a h)).app P =
      (pointSmallEtale s').toPresheafFiber U ((pointSmallEtalePrecompHom a h).hom.app U x) P := by
  simp [GrothendieckTopology.Point.Hom.presheafFiber]

section Elementwise

variable (Λ : Type (u + 1)) [Ring Λ]

/-- `toPresheafFiber_pointSmallEtalePrecompHom` on elements, for presheaves of modules. -/
lemma presheafFiber_pointSmallEtalePrecompHom_apply (a : Spec (.of Ω) ⟶ Spec (.of Ω))
    (h : a ≫ s = s')
    (U : S.Etale) (x : (pointSmallEtale s).fiber.obj U) (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ)
    (t : P.obj (op U)) :
    (GrothendieckTopology.Point.Hom.presheafFiber (pointSmallEtalePrecompHom a h)).app P
        ((pointSmallEtale s).toPresheafFiber U x P t) =
      (pointSmallEtale s').toPresheafFiber U ((pointSmallEtalePrecompHom a h).hom.app U x) P t :=
  ConcreteCategory.congr_hom (toPresheafFiber_pointSmallEtalePrecompHom a h U x P) t

/-- The maps of stalks given by `pointSmallEtalePrecompHom` compose: following the map given by `a`
with the map given by `b` is the map given by `b ≫ a`. -/
lemma presheafFiber_pointSmallEtalePrecompHom_comp_apply {s'' : Spec (.of Ω) ⟶ S}
    (a b c : Spec (.of Ω) ⟶ Spec (.of Ω)) (ha : a ≫ s = s') (hb : b ≫ s' = s'')
    (hc : b ≫ a = c) (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ)
    (p : ToType ((pointSmallEtale s).presheafFiber.obj P)) :
    (GrothendieckTopology.Point.Hom.presheafFiber (pointSmallEtalePrecompHom b hb)).app P
        ((GrothendieckTopology.Point.Hom.presheafFiber (pointSmallEtalePrecompHom a ha)).app P p) =
      (GrothendieckTopology.Point.Hom.presheafFiber
        (pointSmallEtalePrecompHom c (by rw [← hc, Category.assoc, ha, hb]))).app P p := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨V, x, t, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective p
  rw [presheafFiber_pointSmallEtalePrecompHom_apply, presheafFiber_pointSmallEtalePrecompHom_apply,
    presheafFiber_pointSmallEtalePrecompHom_apply]
  have hx : (pointSmallEtalePrecompHom b hb).hom.app V
      ((pointSmallEtalePrecompHom a ha).hom.app V x) =
      (pointSmallEtalePrecompHom c (by rw [← hc, Category.assoc, ha, hb])).hom.app V x :=
    Over.OverMorphism.ext (by
      simp only [pointSmallEtalePrecompHom_hom_app_left, ← hc, Category.assoc])
  rw [hx]

/-- The map of stalks given by the identity of `Spec Ω` is the identity. -/
lemma presheafFiber_pointSmallEtalePrecompHom_id_apply (P : S.Etaleᵒᵖ ⥤ ModuleCat.{u + 1} Λ)
    (p : ToType ((pointSmallEtale s).presheafFiber.obj P)) :
    (GrothendieckTopology.Point.Hom.presheafFiber
      (pointSmallEtalePrecompHom (𝟙 (Spec (.of Ω))) (Category.id_comp s))).app P p = p := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨V, x, t, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective p
  rw [presheafFiber_pointSmallEtalePrecompHom_apply]
  congr 1

end Elementwise

end PointHom

end AlgebraicGeometry.Scheme

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry Scheme

section GaloisFiber

variable (Λ : Type (u + 1)) [Field Λ] {X : Scheme.{u}} {L : Type u} [Field L] (Ω : Type u)
  [Field Ω] [Algebra L Ω] [IsSepClosed Ω] (h : Spec (.of L) ⟶ X)

/-- The fibre at the Galois point `Spec Ω → Spec L` of the pullback of an étale sheaf `F` of
`Λ`-modules along `h : Spec L → X`, as an abelian group, is the stalk of `F` at the geometric
point `Spec Ω → Spec L → X`. -/
def galoisFiberUpperStarIso (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (galoisPoint L Ω).sheafFiber.obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F)) ≅
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj
        ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).sheafFiber.obj F) :=
  ((galoisPoint L Ω).sheafFiberCompIso _).app _ ≪≫
    (forget₂ _ _).mapIso
      (((pointSmallEtale (specAlgebraMap L Ω)).uliftSheafFiberIso _).app _ ≪≫
        (Etale.upperStarCompSheafFiberIso _ h (specAlgebraMap L Ω)).app F)

/-- **Germs under `galoisFiberUpperStarIso`.** The germ of a section `t ∈ F(V)` at a point `v`
of `V` over `Spec Ω → Spec L → X` corresponds to the germ of its image under the unit of
`h^* ⊣ h_*` at the point `(v, Spec Ω → Spec L)` of `V ×_X Spec L`. -/
lemma toPresheafFiber_galoisFiberUpperStarIso_inv
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (V : X.Etale)
    (v : (pointSmallEtale (specAlgebraMap L Ω ≫ h)).fiber.obj V) :
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
        ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber V v F.obj) ≫
        (galoisFiberUpperStarIso Λ Ω h F).inv =
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
          (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app F).hom.app
            (op V)) ≫
        (galoisPoint L Ω).toPresheafFiber (h.Etale.obj V)
          (ULift.up ((pointSmallEtaleFiberEtaleIso h (specAlgebraMap L Ω)).inv.app V v))
          (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
            forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) := by
  rw [Iso.comp_inv_eq]
  simp only [galoisFiberUpperStarIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    GrothendieckTopology.Point.sheafFiberCompIso_hom_app, Category.assoc]
  erw [GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app_assoc]
  simp only [← Functor.map_comp, Category.id_comp]
  congr 1
  rw [← Etale.unit_app_toPresheafFiber_upperStarCompSheafFiberIso_hom _ h F _ V v]
  congr 1
  rw [← Category.assoc]
  congr 1
  exact ((pointSmallEtale (specAlgebraMap L Ω)).toPresheafFiber_uliftSheafFiberIso_hom_app
    (ModuleCat.{u + 1} Λ) ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F) _ _).symm

/-- `toPresheafFiber_galoisFiberUpperStarIso_inv` on elements. -/
lemma galoisFiberUpperStarIso_inv_toPresheafFiber
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (V : X.Etale)
    (v : (pointSmallEtale (specAlgebraMap L Ω ≫ h)).fiber.obj V) (t : F.obj.obj (op V)) :
    (galoisFiberUpperStarIso Λ Ω h F).inv
        ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber V v F.obj t) =
      (galoisPoint L Ω).toPresheafFiber (h.Etale.obj V)
          (ULift.up ((pointSmallEtaleFiberEtaleIso h (specAlgebraMap L Ω)).inv.app V v))
          (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
            forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})
        (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app F).hom.app
          (op V) t) := by
  have h1 := ConcreteCategory.congr_hom (toPresheafFiber_galoisFiberUpperStarIso_inv Λ Ω h F V v) t
  simp only [ConcreteCategory.comp_apply] at h1
  exact h1

omit [IsSepClosed Ω] in
variable {Ω} in
/-- For `σ ∈ Gal(Ω/L)`, `Spec σ` is an automorphism of the geometric point
`Spec Ω → Spec L → X`. -/
lemma galoisOverHom_left_comp (σ : Gal(Ω/L)) :
    (galoisOverHom σ).left ≫ (specAlgebraMap L Ω ≫ h) = specAlgebraMap L Ω ≫ h := by
  rw [← Category.assoc]
  congr 1
  exact Over.w (galoisOverHom σ)

/-- The lift `Spec Ω → V ×_X Spec L` of the point `Spec σ ≫ v` of `V` is the lift of `v`
precomposed with `Spec σ`. -/
lemma pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom (σ : Gal(Ω/L)) (V : X.Etale)
    (v : (pointSmallEtale (specAlgebraMap L Ω ≫ h)).fiber.obj V) :
    (pointSmallEtaleFiberEtaleIso h (specAlgebraMap L Ω)).inv.app V
        ((pointSmallEtalePrecompHom _ (galoisOverHom_left_comp h σ)).hom.app V v) =
      galoisOverHom σ ≫ (pointSmallEtaleFiberEtaleIso h (specAlgebraMap L Ω)).inv.app V v := by
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext (f := V.hom) (g := h)
  · rw [pointSmallEtaleFiberEtaleIso_inv_app_left_fst, pointSmallEtalePrecompHom_hom_app_left,
      Over.comp_left, Category.assoc, pointSmallEtaleFiberEtaleIso_inv_app_left_fst]
  · rw [pointSmallEtaleFiberEtaleIso_inv_app_left_snd, Over.comp_left, Category.assoc,
      pointSmallEtaleFiberEtaleIso_inv_app_left_snd]
    exact (Over.w (galoisOverHom σ)).symm

/-- **The Galois action through `galoisFiberUpperStarIso`.** Under the identification of the
fibre of `h^* F` at the Galois point with the stalk of `F` at `Spec Ω → Spec L → X`, the action
of `σ ∈ Gal(Ω/L)` on the fibre is the map of stalks given by the automorphism `Spec σ` of the
geometric point. -/
lemma galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (σ : Gal(Ω/L))
    (p : ToType ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).presheafFiber.obj F.obj)) :
    (galoisFiberUpperStarIso Λ Ω h F).inv
        ((GrothendieckTopology.Point.Hom.presheafFiber
          (pointSmallEtalePrecompHom _ (galoisOverHom_left_comp h σ))).app F.obj p) =
      (galoisPoint L Ω).presheafFiberAct (galoisPointAct L Ω)
        (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
          forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ
        ((galoisFiberUpperStarIso Λ Ω h F).inv p) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨V, v, t, rfl⟩ :=
    (pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber_jointly_surjective p
  rw [presheafFiber_pointSmallEtalePrecompHom_apply, galoisFiberUpperStarIso_inv_toPresheafFiber,
    galoisFiberUpperStarIso_inv_toPresheafFiber,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberAct_apply,
    pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom]
  rfl

end GaloisFiber

section GaloisConj

variable (Λ : Type (u + 1)) [Field Λ] {X : Scheme.{u}} {L L' : Type u} [Field L] [Field L']
  {Ω : Type u} [Field Ω] [Algebra L Ω] [Algebra L' Ω] [IsSepClosed Ω]
  {h : Spec (.of L) ⟶ X} {h' : Spec (.of L') ⟶ X}

/-- **Conjugating Galois fibres.** An automorphism `a` of `Spec Ω` carrying the geometric point
`Spec Ω → Spec L' → X` to `Spec Ω → Spec L → X` identifies the fibres of `h^* F` and `h'^* F` at
the Galois points: both are stalks of `F`, and `a` gives an isomorphism of these stalks. -/
def galoisFiberConj (a : Spec (.of Ω) ≅ Spec (.of Ω))
    (ha : a.hom ≫ (specAlgebraMap L Ω ≫ h) = specAlgebraMap L' Ω ≫ h')
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    ToType ((galoisPoint L Ω).sheafFiber.obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F))) ≃+
      ToType ((galoisPoint L' Ω).sheafFiber.obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h').obj F))) where
  toFun m := (galoisFiberUpperStarIso Λ Ω h' F).inv
    ((GrothendieckTopology.Point.Hom.presheafFiber (pointSmallEtalePrecompHom a.hom ha)).app F.obj
      ((galoisFiberUpperStarIso Λ Ω h F).hom m))
  invFun m := (galoisFiberUpperStarIso Λ Ω h F).inv
    ((GrothendieckTopology.Point.Hom.presheafFiber
      (pointSmallEtalePrecompHom a.inv (by rw [← ha, Iso.inv_hom_id_assoc]))).app F.obj
      ((galoisFiberUpperStarIso Λ Ω h' F).hom m))
  left_inv m := by
    dsimp only
    rw [Iso.inv_hom_id_apply, presheafFiber_pointSmallEtalePrecompHom_comp_apply Λ _ _ (𝟙 _) _ _
      a.inv_hom_id, presheafFiber_pointSmallEtalePrecompHom_id_apply, Iso.hom_inv_id_apply]
  right_inv m := by
    dsimp only
    rw [Iso.inv_hom_id_apply, presheafFiber_pointSmallEtalePrecompHom_comp_apply Λ _ _ (𝟙 _) _ _
      a.hom_inv_id, presheafFiber_pointSmallEtalePrecompHom_id_apply, Iso.hom_inv_id_apply]
  map_add' m₁ m₂ := by
    dsimp only
    rw [map_add, map_add, map_add]

/-- **`galoisFiberConj` intertwines the Galois actions.** If `σ ∈ Gal(Ω/L)` and
`σ' ∈ Gal(Ω/L')` satisfy `a ≫ Spec σ = Spec σ' ≫ a`, then `galoisFiberConj a` carries the
action of `σ` to the action of `σ'`. -/
lemma galoisFiberConj_presheafFiberAct (a : Spec (.of Ω) ≅ Spec (.of Ω))
    (ha : a.hom ≫ (specAlgebraMap L Ω ≫ h) = specAlgebraMap L' Ω ≫ h')
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (σ : Gal(Ω/L)) (σ' : Gal(Ω/L'))
    (hσ : a.hom ≫ (galoisOverHom σ).left = (galoisOverHom σ').left ≫ a.hom)
    (m : ToType ((galoisPoint L Ω).sheafFiber.obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F)))) :
    galoisFiberConj Λ a ha F
        ((galoisPoint L Ω).presheafFiberAct (galoisPointAct L Ω)
          (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
            forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ m) =
      (galoisPoint L' Ω).presheafFiberAct (galoisPointAct L' Ω)
        (((Etale.upperStar (ModuleCat.{u + 1} Λ) h').obj F).obj ⋙
          forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ'
        (galoisFiberConj Λ a ha F m) := by
  obtain ⟨p, rfl⟩ : ∃ p, (galoisFiberUpperStarIso Λ Ω h F).inv p = m :=
    ⟨(galoisFiberUpperStarIso Λ Ω h F).hom m, Iso.hom_inv_id_apply _ _⟩
  simp only [galoisFiberConj, AddEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [← galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom, Iso.inv_hom_id_apply,
    Iso.inv_hom_id_apply, ← galoisFiberUpperStarIso_inv_presheafFiber_galoisOverHom,
    presheafFiber_pointSmallEtalePrecompHom_comp_apply Λ _ _ _ _ _ rfl,
    presheafFiber_pointSmallEtalePrecompHom_comp_apply Λ _ _ _ _ _ hσ.symm]

end GaloisConj

section TorsionBoundary

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] {U : C.Opens} [Nonempty U]
  {W W' : C.Opens} [Nonempty W] [Nonempty W']
  {Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))}
  {Q' : Ideal (integralClosure Γ(C, W') (SeparableClosure C.functionField))}

variable (U W Q) in
/-- The geometric point `Spec K(C)^sep → Spec K_Q → U` over the punctured henselian
neighbourhood at `Q` is the geometric generic point of `U`. -/
lemma specAlgebraMap_henselianPoint :
    specAlgebraMap (placeDecompositionField C W Q) (SeparableClosure C.functionField) ≫
      henselianPoint C U W Q = curveGeometricGenericPoint U := by
  rw [specAlgebraMap, henselianPoint, curveGeometricGenericPoint, ← Category.assoc,
    ← Spec.map_comp]
  rfl

variable (C) in
/-- The automorphism `Spec τ` of `Spec K(C)^sep` given by `τ ∈ Gal(K(C)^sep / K(C))`. -/
def specGaloisIso (τ : Gal(SeparableClosure C.functionField/C.functionField)) :
    Spec (.of (SeparableClosure C.functionField)) ≅
      Spec (.of (SeparableClosure C.functionField)) where
  hom := Spec.map (CommRingCat.ofHom (τ : SeparableClosure C.functionField →+*
    SeparableClosure C.functionField))
  inv := Spec.map (CommRingCat.ofHom (τ.symm : SeparableClosure C.functionField →+*
    SeparableClosure C.functionField))
  hom_inv_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp
  inv_hom_id := by
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext x
    simp

/-- `Spec τ` fixes the geometric generic point of `U`, as `τ` fixes `K(C)`. -/
lemma specGaloisIso_hom_curveGeometricGenericPoint
    (τ : Gal(SeparableClosure C.functionField/C.functionField)) :
    (specGaloisIso C τ).hom ≫ curveGeometricGenericPoint U = curveGeometricGenericPoint U := by
  rw [curveGeometricGenericPoint, ← Category.assoc, specGaloisIso, ← Spec.map_comp]
  congr 2
  ext x
  simp

/-- `Spec τ` carries the geometric point over the henselian neighbourhood at `Q'` to the one
at `Q`: both are the geometric generic point of `U`. -/
lemma specGaloisIso_hom_henselianPoint
    (τ : Gal(SeparableClosure C.functionField/C.functionField)) :
    (specGaloisIso C τ).hom ≫
        (specAlgebraMap (placeDecompositionField C W Q) (SeparableClosure C.functionField) ≫
          henselianPoint C U W Q) =
      specAlgebraMap (placeDecompositionField C W' Q') (SeparableClosure C.functionField) ≫
        henselianPoint C U W' Q' := by
  rw [specAlgebraMap_henselianPoint, specAlgebraMap_henselianPoint,
    specGaloisIso_hom_curveGeometricGenericPoint]

variable {Λ} in
variable (Q Q') in
/-- **Conjugating local Galois modules.** For `τ ∈ Gal(K(C)^sep / K(C))`, the additive
isomorphism between the local Galois modules of `F` at two places `Q` and `Q'`: both are the
stalk of `F` at the geometric generic point of `U`, and `τ` acts on that stalk through the
automorphism `Spec τ` of the geometric point. -/
def torsionBoundaryConj (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    ToType (torsionBoundaryModule Λ F Q).V ≃+ ToType (torsionBoundaryModule Λ F Q').V :=
  galoisFiberConj Λ (specGaloisIso C τ) (specGaloisIso_hom_henselianPoint τ) F

/-- **`torsionBoundaryConj` intertwines the Galois actions.** If `σ ∈ Gal(K(C)^sep / K_Q)` and
`σ' ∈ Gal(K(C)^sep / K_Q')` satisfy `σ' ∘ τ = τ ∘ σ`, the isomorphism `torsionBoundaryConj τ`
carries the action of `σ` on the local Galois module at `Q` to the action of `σ'` on the one
at `Q'`. -/
lemma torsionBoundaryConj_ρ (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q))
    (σ' : Gal(SeparableClosure C.functionField/placeDecompositionField C W' Q'))
    (hσ : ∀ x, σ' (τ x) = τ (σ x)) (m : ToType (torsionBoundaryModule Λ F Q).V) :
    torsionBoundaryConj Q Q' τ F (((torsionBoundaryModule Λ F Q).ρ σ).asHom.hom m) =
      ((torsionBoundaryModule Λ F Q').ρ σ').asHom.hom (torsionBoundaryConj Q Q' τ F m) :=
  galoisFiberConj_presheafFiberAct Λ (specGaloisIso C τ) (specGaloisIso_hom_henselianPoint τ) F
    σ σ' (by
      rw [galoisOverHom_left, galoisOverHom_left, specGaloisIso, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 1
      ext x
      simp [hσ]) m

variable (Q) in
/-- The expression of the torsion Swan conductor of the local Galois module `M` at `Q` of `F`,
computed with a finite field `κ` and any map `φ` from the absolute Galois group of `κ((t))` to
the decomposition group at `Q`: the Bochner integral over `v ∈ (0, ∞)` of
`Real.logb (Nat.card Λ) (Nat.card M / Nat.card M^{φ(G^v)})`. As for `torsionCompletionSwan`, the
integrand is `0` when `Λ` or `M` is infinite (`Nat.card` of an infinite type is `0`, `Real.logb`
is `0` at `0`), and the integral is `0` when the integrand is not integrable. For a completion
datum `D` at `Q`, this is `torsionCompletionSwan Λ F D` with `κ = D.κ` and `φ = D.φ`; for an
arbitrary `φ` it need not be a Swan conductor. -/
def torsionBoundarySwan (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (κ : Type u) [Field κ] [Finite κ]
    (φ : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) →
      Gal(SeparableClosure C.functionField/placeDecompositionField C W Q)) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), Real.logb (Nat.card Λ)
    ((Nat.card (torsionBoundaryModule Λ F Q).V : ℝ) /
      Nat.card {m : (torsionBoundaryModule Λ F Q).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) v,
          ((torsionBoundaryModule Λ F Q).ρ (φ g)).asHom.hom m = m})

/-- `torsionCompletionSwan` is `torsionBoundarySwan` for the residue field and the Galois
isomorphism of the completion datum. -/
lemma torsionCompletionSwan_eq_torsionBoundarySwan
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (D : PlaceCompletionDatum C W Q) :
    torsionCompletionSwan Λ F D = torsionBoundarySwan Λ Q F D.κ D.φ :=
  rfl

/-- **Conjugation invariance of the torsion Swan conductor.** If `τ ∈ Gal(K(C)^sep / K(C))`
and the maps `φ`, `φ'` to the decomposition groups at `Q` and `Q'` satisfy
`φ'(g) ∘ τ = τ ∘ φ(g)` for all `g`, the torsion Swan conductors at `Q` and `Q'` computed with
`φ` and `φ'` agree: `torsionBoundaryConj τ` is an additive bijection of the local Galois modules
that carries the fixed vectors of `φ(G^v)` onto those of `φ'(G^v)`. -/
theorem torsionBoundarySwan_conj (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (κ : Type u) [Field κ] [Finite κ]
    (φ : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) →
      Gal(SeparableClosure C.functionField/placeDecompositionField C W Q))
    (φ' : Gal(SeparableClosure (LaurentSeries κ)/LaurentSeries κ) →
      Gal(SeparableClosure C.functionField/placeDecompositionField C W' Q'))
    (τ : Gal(SeparableClosure C.functionField/C.functionField))
    (hφ : ∀ g x, φ' g (τ x) = τ (φ g x)) :
    torsionBoundarySwan Λ Q' F κ φ' = torsionBoundarySwan Λ Q F κ φ := by
  have hV : Nat.card (torsionBoundaryModule Λ F Q').V =
      Nat.card (torsionBoundaryModule Λ F Q).V :=
    (Nat.card_congr (torsionBoundaryConj Q Q' τ F).toEquiv).symm
  have hfix : ∀ v : ℝ,
      Nat.card {m : (torsionBoundaryModule Λ F Q').V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) v,
          ((torsionBoundaryModule Λ F Q').ρ (φ' g)).asHom.hom m = m} =
      Nat.card {m : (torsionBoundaryModule Λ F Q).V //
        ∀ g ∈ Langlands.Ramification.Local.localAbsoluteUpperRamificationGroup
          (LaurentSeries κ) (SeparableClosure (LaurentSeries κ)) v,
          ((torsionBoundaryModule Λ F Q).ρ (φ g)).asHom.hom m = m} := fun v ↦
    (Nat.card_congr ((torsionBoundaryConj Q Q' τ F).toEquiv.subtypeEquiv fun m ↦
      forall₂_congr fun g _ ↦ by
        change _ ↔ ((torsionBoundaryModule Λ F Q').ρ (φ' g)).asHom.hom
          (torsionBoundaryConj Q Q' τ F m) = torsionBoundaryConj Q Q' τ F m
        rw [← torsionBoundaryConj_ρ Λ τ F (φ g) (φ' g) (hφ g),
          (torsionBoundaryConj Q Q' τ F).injective.eq_iff])).symm
  unfold torsionBoundarySwan
  congr 1
  funext v
  rw [hV, hfix v]

end TorsionBoundary

end Langlands.Henniart.Laumon
