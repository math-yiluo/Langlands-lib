import Langlands.Correspondence.Laumon.FieldMonodromy.GaloisAut
import Langlands.Correspondence.Laumon.LisseTorsionModelInputs
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.Limits.DescentStalk
import WeilConjectures.ConstructibleSheaf.LowerStarSpecialization
import WeilConjectures.AlgebraicGeometry.GaloisPointGeometricComparison

/-!
# The local Galois module of an étale sheaf is a restriction of the generic one

Let `F` be an étale sheaf of `Λ`-modules on a nonempty open `U` of an integral scheme `C`, and
`Q` an ideal of the integral closure of `Γ(C, W)` in `K(C)^sep`. The local Galois module
`torsionBoundaryModule Λ F Q` is the fibre of the pullback of `F` along the punctured henselian
neighbourhood `Spec K_Q → U` at the Galois point `Spec K(C)^sep → Spec K_Q`; the generic Galois
module `torsionGenericMonodromy Λ U F` is the fibre of the pullback of `F` along the generic point
`Spec K(C) → U` at the Galois point `Spec K(C)^sep → Spec K(C)`. Both are the fibre of `F` at
the geometric point `Spec K(C)^sep → U`. The module constructs the resulting isomorphism of
abelian groups `torsionBoundaryModuleAddEquiv` and proves that it intertwines the action of
`σ ∈ Gal(K(C)^sep/K_Q)` with the action of `σ`, viewed in `Gal(K(C)^sep/K(C))`
(`torsionBoundaryModuleAddEquiv_ρ`).

For a morphism `f : Spec k → X` and a separably closed extension `Ω` of `k`,
`galoisFiberUpperStarIsoOfCompEq` identifies the fibre of `f^* G` at the Galois point
`Spec Ω → Spec k` with the fibre of `G` at `Spec Ω → X`, through weil-conjectures's
`Etale.upperStarCompSheafFiberIso`; `galoisFiberRestrictionIso` compares two fields
`K ⊆ L ⊆ Ω` in this way.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry
open Langlands.Sheaf.PointActionModules

/- Coercions of linear equivalences to functions are elaborated with `LinearEquiv.instEquivLike`,
the instance of Mathlib's lemmas such as `LinearEquiv.trans_apply`: the kernel then compares
syntactically equal terms. -/
attribute [-instance] DFinsupp.instEquivLikeLinearEquiv

namespace Langlands.Henniart.Laumon

section FieldPoint

variable (Λ : Type (u + 1)) [Field Λ] {k : Type u} [Field k] {Ω : Type u} [Field Ω]
  [Algebra k Ω] [IsSepClosed Ω] {X : Scheme.{u}} (f : Spec (.of k) ⟶ X)

/-- The fibre at the Galois point `Spec Ω → Spec k` of the pullback of a sheaf `G` along a
morphism `f : Spec k → X` is the fibre of `G` at the geometric point `s = (Spec Ω → Spec k → X)`
of `X`. -/
def galoisFiberUpperStarIsoOfCompEq (s : Spec (.of Ω) ⟶ X) (hs : Scheme.specAlgebraMap k Ω ≫ f = s)
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    ((Scheme.galoisPoint k Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) f).obj G).obj ≅
      ((Scheme.pointSmallEtale s).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj G.obj :=
  ((Scheme.pointSmallEtale (Scheme.specAlgebraMap k Ω)).uliftSheafFiberIso
      (ModuleCat.{u + 1} Λ)).app _ ≪≫
    (Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} Λ) f _).app G ≪≫
    eqToIso (by subst hs; rfl)

set_option backward.isDefEq.respectTransparency false in
/-- **Germs.** The inverse of `galoisFiberUpperStarIsoOfCompEq` sends the germ of a section `a ∈ G(V)`
at a point `v` of `V` over `Spec Ω → X` to the germ at the induced point `(v, Spec Ω → Spec k)`
of `V ×_X Spec k` of the pulled-back section. -/
theorem toPresheafFiber_galoisFiberUpperStarIsoOfCompEq_inv
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (V : X.Etale)
    (v : (Scheme.pointSmallEtale (Scheme.specAlgebraMap k Ω ≫ f)).fiber.obj V) :
    (Scheme.pointSmallEtale (Scheme.specAlgebraMap k Ω ≫ f)).toPresheafFiber V v G.obj ≫
        (galoisFiberUpperStarIsoOfCompEq Λ f _ rfl G).inv =
      ((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f).unit.app G).hom.app
          (op V) ≫
        (Scheme.galoisPoint k Ω).toPresheafFiber (f.Etale.obj V)
          (ULift.up ((Scheme.pointSmallEtaleFiberEtaleIso f _).inv.app V v))
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) f).obj G).obj := by
  have h := Etale.toPresheafFiber_upperStarCompSheafFiberIso_inv
    (ModuleCat.{u + 1} Λ) f (Scheme.specAlgebraMap k Ω) G V v
  rw [Iso.app_inv] at h
  simp only [galoisFiberUpperStarIsoOfCompEq, Iso.trans_inv, eqToIso_refl, Iso.refl_inv, Iso.app_inv]
  erw [Category.id_comp, reassoc_of% h]
  congr 1
  rw [← GrothendieckTopology.Point.toPresheafFiber_uliftSheafFiberIso_hom_app, Category.assoc,
    Iso.hom_inv_id_app]
  exact Category.comp_id _

set_option backward.isDefEq.respectTransparency false in
/-- Precomposition with `Spec σ`, for `σ ∈ Gal(Ω/k)`, commutes with the passage from a point
`v` of `V` over `Spec Ω → Spec k → X` to the point `(v, Spec Ω → Spec k)` of `V ×_X Spec k`. -/
theorem galoisOverHom_comp_pointSmallEtaleFiberEtaleIso_inv (σ : Gal(Ω/k)) (V : X.Etale)
    (v : (Scheme.pointSmallEtale (Scheme.specAlgebraMap k Ω ≫ f)).fiber.obj V)
    (hσ : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Scheme.specAlgebraMap k Ω ≫ f =
      Scheme.specAlgebraMap k Ω ≫ f) :
    Scheme.galoisOverHom σ ≫ (Scheme.pointSmallEtaleFiberEtaleIso f _).inv.app V v =
      (Scheme.pointSmallEtaleFiberEtaleIso f _).inv.app V
        ((Scheme.pointSmallEtaleHom _ (σ : Ω →+* Ω) hσ).hom.app V v) := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · erw [Over.comp_left, Category.assoc, Scheme.pointSmallEtaleFiberEtaleIso_inv_app_left_fst,
      Scheme.pointSmallEtaleFiberEtaleIso_inv_app_left_fst]
    rfl
  · erw [Over.comp_left, Category.assoc, Scheme.pointSmallEtaleFiberEtaleIso_inv_app_left_snd,
      Scheme.pointSmallEtaleFiberEtaleIso_inv_app_left_snd]
    exact Over.w (Scheme.galoisOverHom σ)

/-- The endomorphism of fibres induced by an endomorphism `φ` of points sends the germ at
`(V, v)` to the germ at `(V, φ v)`. -/
@[reassoc]
theorem toPresheafFiber_hom_presheafFiber_app {𝒞 : Type*} [Category* 𝒞]
    {J : GrothendieckTopology 𝒞} {A : Type*} [Category* A]
    {Φ₁ Φ₂ : GrothendieckTopology.Point.{u} J}
    [HasColimitsOfSize.{u, u} A] (φ : Φ₁ ⟶ Φ₂) (P : 𝒞ᵒᵖ ⥤ A) (V : 𝒞) (v : Φ₂.fiber.obj V) :
    Φ₂.toPresheafFiber V v P ≫ (GrothendieckTopology.Point.Hom.presheafFiber φ).app P =
      Φ₁.toPresheafFiber V (φ.hom.app V v) P := by
  simp only [GrothendieckTopology.Point.Hom.presheafFiber_app]
  exact GrothendieckTopology.Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- **Equivariance.** Under `galoisFiberUpperStarIsoOfCompEq`, the action of `σ ∈ Gal(Ω/k)` on the fibre
at the Galois point of `Spec k` is the action of `Spec σ` on the fibre at `s`. -/
theorem galoisFiberUpperStarIsoOfCompEq_inv_fiberAct (s : Spec (.of Ω) ⟶ X)
    (hs : Scheme.specAlgebraMap k Ω ≫ f = s) (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (σ : Gal(Ω/k)) (hσ : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ s = s) :
    (galoisFiberUpperStarIsoOfCompEq Λ f s hs G).inv ≫
        fiberAct (Scheme.galoisPoint k Ω) (Scheme.galoisPointAct k Ω)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) f).obj G).obj σ =
      (GrothendieckTopology.Point.Hom.presheafFiber
          (Scheme.pointSmallEtaleHom s (σ : Ω →+* Ω) hσ)).app G.obj ≫
        (galoisFiberUpperStarIsoOfCompEq Λ f s hs G).inv := by
  subst hs
  refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun V v ↦ ?_
  rw [reassoc_of% (toPresheafFiber_galoisFiberUpperStarIsoOfCompEq_inv Λ f G V v),
    toPresheafFiber_hom_presheafFiber_app_assoc, toPresheafFiber_galoisFiberUpperStarIsoOfCompEq_inv,
    toPresheafFiber_fiberAct]
  congr 3
  apply ULift.ext
  rw [Scheme.galoisPointAct_app_down]
  exact galoisOverHom_comp_pointSmallEtaleFiberEtaleIso_inv f σ V v hσ

/-- `Scheme.pointSmallEtaleHom` depends only on the ring endomorphism. -/
theorem pointSmallEtaleHom_congr {S : Scheme.{u}} (s : Spec (.of Ω) ⟶ S) {φ ψ : Ω →+* Ω}
    (h : φ = ψ) (hφ : Spec.map (CommRingCat.ofHom φ) ≫ s = s)
    (hψ : Spec.map (CommRingCat.ofHom ψ) ≫ s = s) :
    Scheme.pointSmallEtaleHom s φ hφ = Scheme.pointSmallEtaleHom s ψ hψ := by
  subst h
  rfl

end FieldPoint

section Forget

variable (Λ : Type (u + 1)) [Field Λ] {𝒞 : Type*} [Category* 𝒞] {J : GrothendieckTopology 𝒞}
  [LocallySmall.{u + 1} 𝒞] (Φ : GrothendieckTopology.Point.{u + 1} J) {G : Type*} [Group G]
  (act : G →* End Φ.fiber)

/-- The fibre at a point of the presheaf of abelian groups underlying a presheaf `P` of
`Λ`-modules is the fibre of `P`, as an abelian group. -/
def presheafFiberForgetAddEquiv (P : 𝒞ᵒᵖ ⥤ ModuleCat.{u + 1} Λ) :
    (Φ.presheafFiber (A := AddCommGrpCat.{u + 1})).obj
        (P ⋙ forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) ≃+
      (Φ.presheafFiber (A := ModuleCat.{u + 1} Λ)).obj P :=
  ((Φ.presheafFiberCompIso (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).app
    P).addCommGroupIsoToAddEquiv

/-- `presheafFiberForgetAddEquiv` commutes with the actions of a group acting on the point. -/
theorem presheafFiberForgetAddEquiv_presheafFiberAct (P : 𝒞ᵒᵖ ⥤ ModuleCat.{u + 1} Λ) (σ : G)
    (m : (Φ.presheafFiber (A := AddCommGrpCat.{u + 1})).obj
      (P ⋙ forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})) :
    presheafFiberForgetAddEquiv Λ Φ P ((Φ.presheafFiberAct act _ σ).hom m) =
      (fiberAct Φ act P σ).hom (presheafFiberForgetAddEquiv Λ Φ P m) := by
  have key : Φ.presheafFiberAct act (P ⋙ forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ ≫
        (Φ.presheafFiberCompIso (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).hom.app P =
      (Φ.presheafFiberCompIso (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).hom.app P ≫
        (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map (fiberAct Φ act P σ) := by
    refine GrothendieckTopology.Point.presheafFiber_hom_ext _ fun V v ↦ ?_
    rw [GrothendieckTopology.Point.toPresheafFiber_presheafFiberAct_assoc,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app,
      GrothendieckTopology.Point.toPresheafFiber_presheafFiberCompIso_hom_app_assoc,
      ← Functor.map_comp, toPresheafFiber_fiberAct]
  exact congr($(key).hom m)

end Forget

section FieldRestriction

variable (Λ : Type (u + 1)) [Field Λ] (K L Ω : Type u) [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω] [IsSepClosed Ω]
  {X : Scheme.{u}} (g : Spec (.of K) ⟶ X) (h : Spec (.of L) ⟶ X)

variable {K L Ω} in
omit [IsSepClosed Ω] in
/-- `Spec τ` fixes the geometric point `Spec Ω → Spec K` for `τ ∈ Gal(Ω/K)`. -/
theorem specMap_comp_specAlgebraMap (τ : Gal(Ω/K)) :
    Spec.map (CommRingCat.ofHom (τ : Ω →+* Ω)) ≫ Scheme.specAlgebraMap K Ω =
      Scheme.specAlgebraMap K Ω :=
  Over.w (Scheme.galoisOverHom τ)

variable {g h} in
omit [IsSepClosed Ω] in
/-- If `h = (Spec L → Spec K → X)`, the geometric points `Spec Ω → Spec L → X` and
`Spec Ω → Spec K → X` agree. -/
theorem specAlgebraMap_comp_eq (hgh : Scheme.specAlgebraMap K L ≫ g = h) :
    Scheme.specAlgebraMap L Ω ≫ h = Scheme.specAlgebraMap K Ω ≫ g := by
  rw [← hgh, ← Category.assoc, specAlgebraMap_comp_specAlgebraMap]

/-- **Restriction of Galois fibres.** For fields `K ⊆ L ⊆ Ω`, `Ω` separably closed, and morphisms
`g : Spec K → X` and `h = (Spec L → Spec K → X)`, the fibre at the Galois point `Spec Ω → Spec L`
of the pullback of a sheaf `G` along `h` is the fibre at the Galois point `Spec Ω → Spec K` of
the pullback of `G` along `g`: both are the fibre of `G` at `Spec Ω → X`. -/
def galoisFiberRestrictionIso (hgh : Scheme.specAlgebraMap K L ≫ g = h)
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    ((Scheme.galoisPoint L Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj G).obj ≅
      ((Scheme.galoisPoint K Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj G).obj :=
  galoisFiberUpperStarIsoOfCompEq Λ h _ (specAlgebraMap_comp_eq K L Ω hgh) G ≪≫
    (galoisFiberUpperStarIsoOfCompEq Λ g _ rfl G).symm

set_option backward.isDefEq.respectTransparency false in
/-- `galoisFiberRestrictionIso` intertwines the action of `σ ∈ Gal(Ω/L)` with the action of `σ`
viewed in `Gal(Ω/K)`. -/
theorem galoisFiberRestrictionIso_hom_fiberAct (hgh : Scheme.specAlgebraMap K L ≫ g = h)
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (σ : Gal(Ω/L)) :
    (galoisFiberRestrictionIso Λ K L Ω g h hgh G).hom ≫
        fiberAct (Scheme.galoisPoint K Ω) (Scheme.galoisPointAct K Ω)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj G).obj (AlgEquiv.restrictScalars K σ) =
      fiberAct (Scheme.galoisPoint L Ω) (Scheme.galoisPointAct L Ω)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj G).obj σ ≫
        (galoisFiberRestrictionIso Λ K L Ω g h hgh G).hom := by
  have hring : ((AlgEquiv.restrictScalars K σ : Gal(Ω/K)) : Ω →+* Ω) = (σ : Ω →+* Ω) :=
    RingHom.ext fun _ ↦ rfl
  have hσK : Spec.map (CommRingCat.ofHom ((AlgEquiv.restrictScalars K σ : Gal(Ω/K)) : Ω →+* Ω)) ≫
      Scheme.specAlgebraMap K Ω ≫ g = Scheme.specAlgebraMap K Ω ≫ g := by
    rw [← Category.assoc, specMap_comp_specAlgebraMap]
  have hσ : Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ Scheme.specAlgebraMap K Ω ≫ g =
      Scheme.specAlgebraMap K Ω ≫ g := by
    rw [← hring]
    exact hσK
  have hL := galoisFiberUpperStarIsoOfCompEq_inv_fiberAct Λ h _ (specAlgebraMap_comp_eq K L Ω hgh) G σ hσ
  have hK := galoisFiberUpperStarIsoOfCompEq_inv_fiberAct Λ g (Scheme.specAlgebraMap K Ω ≫ g) rfl G
    (AlgEquiv.restrictScalars K σ) hσK
  rw [pointSmallEtaleHom_congr _ hring hσK hσ] at hK
  rw [← cancel_epi (galoisFiberUpperStarIsoOfCompEq Λ h _ (specAlgebraMap_comp_eq K L Ω hgh) G).inv,
    reassoc_of% hL]
  simp only [galoisFiberRestrictionIso, Iso.trans_hom, Iso.symm_hom, Category.assoc, hK,
    Iso.inv_hom_id_assoc]

/-- `galoisFiberRestrictionIso` as a `Λ`-linear equivalence. -/
def galoisFiberRestrictionLinearEquiv (hgh : Scheme.specAlgebraMap K L ≫ g = h)
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    ((Scheme.galoisPoint L Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj G).obj ≃ₗ[Λ]
      ((Scheme.galoisPoint K Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj G).obj :=
  (galoisFiberRestrictionIso Λ K L Ω g h hgh G).toLinearEquiv

/-- `galoisFiberRestrictionLinearEquiv` intertwines the action of `σ ∈ Gal(Ω/L)` with the action
of `σ` viewed in `Gal(Ω/K)`. -/
theorem galoisFiberRestrictionLinearEquiv_fiberAct (hgh : Scheme.specAlgebraMap K L ≫ g = h)
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (σ : Gal(Ω/L))
    (m : ((Scheme.galoisPoint L Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj G).obj) :
    galoisFiberRestrictionLinearEquiv Λ K L Ω g h hgh G
        ((fiberAct (Scheme.galoisPoint L Ω) (Scheme.galoisPointAct L Ω)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj G).obj σ).hom m) =
      (fiberAct (Scheme.galoisPoint K Ω) (Scheme.galoisPointAct K Ω)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj G).obj
          (AlgEquiv.restrictScalars K σ)).hom
        (galoisFiberRestrictionLinearEquiv Λ K L Ω g h hgh G m) :=
  (congr($(galoisFiberRestrictionIso_hom_fiberAct Λ K L Ω g h hgh G σ).hom m)).symm

/-- Variant of `galoisFiberRestrictionLinearEquiv_fiberAct` for any `τ ∈ Gal(Ω/K)` agreeing
with `σ ∈ Gal(Ω/L)`. -/
theorem galoisFiberRestrictionLinearEquiv_fiberAct' (hgh : Scheme.specAlgebraMap K L ≫ g = h)
    (G : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (m : ((Scheme.galoisPoint L Ω).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj G).obj)
    (σ : Gal(Ω/L)) (τ : Gal(Ω/K)) (hτ : ∀ x, τ x = σ x) :
    galoisFiberRestrictionLinearEquiv Λ K L Ω g h hgh G
        ((fiberAct (Scheme.galoisPoint L Ω) (Scheme.galoisPointAct L Ω)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj G).obj σ).hom m) =
      (fiberAct (Scheme.galoisPoint K Ω) (Scheme.galoisPointAct K Ω)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) g).obj G).obj τ).hom
        (galoisFiberRestrictionLinearEquiv Λ K L Ω g h hgh G m) := by
  obtain rfl : τ = AlgEquiv.restrictScalars K σ := AlgEquiv.ext hτ
  exact galoisFiberRestrictionLinearEquiv_fiberAct Λ K L Ω g h hgh G σ m

end FieldRestriction

section Boundary

variable (Λ : Type (u + 1)) [Field Λ] {C : Scheme.{u}} [IsIntegral C] {U : C.Opens} [Nonempty U]
  {W : C.Opens} [Nonempty W]

/-- The punctured henselian neighbourhood `Spec K_Q → U` factors through the generic point. -/
theorem specAlgebraMap_comp_curveGenericPoint
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    Scheme.specAlgebraMap C.functionField (placeDecompositionField C W Q) ≫
      curveGenericPoint C U = henselianPoint C U W Q :=
  rfl

/-- The underlying abelian group of the local Galois module `torsionBoundaryModule Λ F Q` is the
fibre at the Galois point `Spec K(C)^sep → Spec K_Q` of the pullback of `F`, made into a
presheaf of abelian groups (a definitional identity). -/
def torsionBoundaryModuleFiberEquiv (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    (torsionBoundaryModule Λ F Q).V ≃+
      ((Scheme.galoisPoint (placeDecompositionField C W Q)
        (SeparableClosure C.functionField)).presheafFiber (A := AddCommGrpCat.{u + 1})).obj
        (((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj ⋙
          forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) :=
  AddEquiv.refl _

/-- Under `torsionBoundaryModuleFiberEquiv`, the action of `Gal(K(C)^sep/K_Q)` on the local Galois
module is the action on the fibre at the Galois point. -/
theorem torsionBoundaryModuleFiberEquiv_ρ
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q))
    (m : (torsionBoundaryModule Λ F Q).V) :
    torsionBoundaryModuleFiberEquiv Λ F Q (((torsionBoundaryModule Λ F Q).ρ σ).asHom.hom m) =
      ((Scheme.galoisPoint (placeDecompositionField C W Q)
        (SeparableClosure C.functionField)).presheafFiberAct (Scheme.galoisPointAct _ _)
        (((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj ⋙
          forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ).hom
        (torsionBoundaryModuleFiberEquiv Λ F Q m) :=
  rfl

variable (U) in
/-- The generic Galois module `torsionGenericMonodromy Λ U F` is the fibre at the Galois point
`Spec K(C)^sep → Spec K(C)` of the pullback of `F` to the generic point (a definitional
identity). -/
def torsionGenericMonodromyFiberEquiv
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ)) :
    ((Scheme.galoisPoint C.functionField (SeparableClosure C.functionField)).presheafFiber
        (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (Z := Spec (@CommRingCat.of C.functionField Field.toCommRing))
          (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)).obj F).obj ≃ₗ[Λ]
      torsionGenericMonodromy Λ U F :=
  LinearEquiv.refl _ _

/-- Under `torsionGenericMonodromyFiberEquiv`, the action on the fibre at the Galois point is the
representation `torsionGenericMonodromy Λ U F`. -/
theorem torsionGenericMonodromyFiberEquiv_fiberAct
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (σ : Gal(SeparableClosure C.functionField/C.functionField))
    (x : ((Scheme.galoisPoint C.functionField (SeparableClosure C.functionField)).presheafFiber
        (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (Z := Spec (@CommRingCat.of C.functionField Field.toCommRing))
          (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)).obj F).obj) :
    torsionGenericMonodromyFiberEquiv Λ U F
        ((fiberAct (Scheme.galoisPoint C.functionField (SeparableClosure C.functionField))
          (Scheme.galoisPointAct _ _)
          ((Etale.upperStar (Z := Spec (@CommRingCat.of C.functionField Field.toCommRing))
            (ModuleCat.{u + 1} Λ) (curveGenericPoint C U)).obj F).obj σ).hom x) =
      (torsionGenericMonodromy Λ U F).ρ σ (torsionGenericMonodromyFiberEquiv Λ U F x) :=
  rfl

variable (U) in
/-- The fibre at the Galois point `Spec K(C)^sep → Spec K_Q` of the pullback of `F` to the
punctured henselian neighbourhood, as an abelian group, is its fibre as a `Λ`-module. -/
def torsionBoundaryForgetEquiv (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    ((Scheme.galoisPoint (placeDecompositionField C W Q)
        (SeparableClosure C.functionField)).presheafFiber (A := AddCommGrpCat.{u + 1})).obj
        (((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj ⋙
          forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) ≃+
      ((Scheme.galoisPoint (placeDecompositionField C W Q)
        (SeparableClosure C.functionField)).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj :=
  presheafFiberForgetAddEquiv Λ
    (Scheme.galoisPoint (placeDecompositionField C W Q) (SeparableClosure C.functionField))
    ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj

/-- `torsionBoundaryForgetEquiv` commutes with the actions of `Gal(K(C)^sep/K_Q)`. -/
theorem torsionBoundaryForgetEquiv_presheafFiberAct
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q))
    (m : ((Scheme.galoisPoint (placeDecompositionField C W Q)
        (SeparableClosure C.functionField)).presheafFiber (A := AddCommGrpCat.{u + 1})).obj
      (((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj ⋙
        forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})) :
    torsionBoundaryForgetEquiv Λ U F Q
        (((Scheme.galoisPoint (placeDecompositionField C W Q)
          (SeparableClosure C.functionField)).presheafFiberAct (Scheme.galoisPointAct _ _)
          (((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj ⋙
            forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ).hom m) =
      (fiberAct (Scheme.galoisPoint (placeDecompositionField C W Q)
          (SeparableClosure C.functionField)) (Scheme.galoisPointAct _ _)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj σ).hom
        (torsionBoundaryForgetEquiv Λ U F Q m) :=
  presheafFiberForgetAddEquiv_presheafFiberAct Λ
    (Scheme.galoisPoint (placeDecompositionField C W Q) (SeparableClosure C.functionField))
    (Scheme.galoisPointAct _ _)
    ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj σ m

variable (U) in
/-- The fibre at the Galois point `Spec K(C)^sep → Spec K_Q` of the pullback of `F` to the
punctured henselian neighbourhood is the generic Galois module `torsionGenericMonodromy Λ U F`:
both are the fibre of `F` at the geometric point `Spec K(C)^sep → U`
(`galoisFiberRestrictionLinearEquiv`). -/
def torsionBoundaryRestrictionEquiv
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    ((Scheme.galoisPoint (placeDecompositionField C W Q)
        (SeparableClosure C.functionField)).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj ≃ₗ[Λ]
      torsionGenericMonodromy Λ U F :=
  (galoisFiberRestrictionLinearEquiv Λ C.functionField (placeDecompositionField C W Q)
    (SeparableClosure C.functionField) (curveGenericPoint C U) (henselianPoint C U W Q)
    (specAlgebraMap_comp_curveGenericPoint Q) F).trans (torsionGenericMonodromyFiberEquiv Λ U F)

/-- `torsionBoundaryRestrictionEquiv` unfolded. -/
theorem torsionBoundaryRestrictionEquiv_eq
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    torsionBoundaryRestrictionEquiv Λ U F Q =
      (galoisFiberRestrictionLinearEquiv Λ C.functionField (placeDecompositionField C W Q)
      (SeparableClosure C.functionField) (curveGenericPoint C U) (henselianPoint C U W Q)
      (specAlgebraMap_comp_curveGenericPoint Q) F).trans
        (torsionGenericMonodromyFiberEquiv Λ U F) :=
  rfl

/-- `torsionBoundaryRestrictionEquiv` is `galoisFiberRestrictionLinearEquiv` followed by
`torsionGenericMonodromyFiberEquiv`, elementwise. -/
theorem torsionBoundaryRestrictionEquiv_apply
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (y : ((Scheme.galoisPoint (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj) :
    torsionBoundaryRestrictionEquiv Λ U F Q y =
      (torsionGenericMonodromyFiberEquiv Λ U F)
        ((galoisFiberRestrictionLinearEquiv Λ C.functionField (placeDecompositionField C W Q)
          (SeparableClosure C.functionField) (curveGenericPoint C U) (henselianPoint C U W Q)
          (specAlgebraMap_comp_curveGenericPoint Q) F) y) :=
  -- Rewriting with the equation `torsionBoundaryRestrictionEquiv_eq` keeps the kernel check
  -- short; `LinearEquiv.trans_apply` applied directly to the named definition does not.
  (congrArg (fun e : ((Scheme.galoisPoint (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj ≃ₗ[Λ]
        torsionGenericMonodromy Λ U F ↦ e y)
    (torsionBoundaryRestrictionEquiv_eq Λ F Q)).trans (LinearEquiv.trans_apply y)

/-- `torsionBoundaryRestrictionEquiv` intertwines the action of `σ ∈ Gal(K(C)^sep/K_Q)` with the
action of `σ`, viewed in `Gal(K(C)^sep/K(C))`, on `torsionGenericMonodromy Λ U F`. -/
theorem torsionBoundaryRestrictionEquiv_fiberAct
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q))
    (x : ((Scheme.galoisPoint (placeDecompositionField C W Q)
      (SeparableClosure C.functionField)).presheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj) :
    torsionBoundaryRestrictionEquiv Λ U F Q
        ((fiberAct (Scheme.galoisPoint (placeDecompositionField C W Q)
          (SeparableClosure C.functionField)) (Scheme.galoisPointAct _ _)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj σ).hom x) =
      (torsionGenericMonodromy Λ U F).ρ (AlgEquiv.restrictScalars C.functionField σ)
        (torsionBoundaryRestrictionEquiv Λ U F Q x) :=
  (torsionBoundaryRestrictionEquiv_apply Λ F Q _).trans
    ((congrArg (torsionGenericMonodromyFiberEquiv Λ U F)
      (galoisFiberRestrictionLinearEquiv_fiberAct' Λ C.functionField (placeDecompositionField C W Q)
        (SeparableClosure C.functionField) (curveGenericPoint C U) (henselianPoint C U W Q)
        (specAlgebraMap_comp_curveGenericPoint Q) F x σ (AlgEquiv.restrictScalars C.functionField σ)
        fun _ ↦ rfl)).trans
      ((torsionGenericMonodromyFiberEquiv_fiberAct Λ F _ _).trans
        (congrArg ((torsionGenericMonodromy Λ U F).ρ (AlgEquiv.restrictScalars C.functionField σ))
          (torsionBoundaryRestrictionEquiv_apply Λ F Q x).symm)))

/-- **The local Galois module is a restriction of the generic one.** The local Galois module
`torsionBoundaryModule Λ F Q` at the place `Q` of an étale sheaf `F` of `Λ`-modules on `U` is,
as an abelian group, the generic Galois module `torsionGenericMonodromy Λ U F`; the
isomorphism intertwines the actions (`torsionBoundaryModuleAddEquiv_ρ`). -/
def torsionBoundaryModuleAddEquiv (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) :
    (torsionBoundaryModule Λ F Q).V ≃+ torsionGenericMonodromy Λ U F :=
  ((torsionBoundaryModuleFiberEquiv Λ F Q).trans (torsionBoundaryForgetEquiv Λ U F Q)).trans
    (torsionBoundaryRestrictionEquiv Λ U F Q).toAddEquiv

/-- `torsionBoundaryModuleAddEquiv` is the composite of its three steps, elementwise. -/
theorem torsionBoundaryModuleAddEquiv_apply
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (m : (torsionBoundaryModule Λ F Q).V) :
    torsionBoundaryModuleAddEquiv Λ F Q m = torsionBoundaryRestrictionEquiv Λ U F Q
      (torsionBoundaryForgetEquiv Λ U F Q (torsionBoundaryModuleFiberEquiv Λ F Q m)) := by
  -- The steps are stated separately: the kernel times out on the single `rfl`.
  have h₁ : torsionBoundaryModuleAddEquiv Λ F Q m =
      (((torsionBoundaryModuleFiberEquiv Λ F Q).trans (torsionBoundaryForgetEquiv Λ U F Q)).trans
        (torsionBoundaryRestrictionEquiv Λ U F Q).toAddEquiv) m := rfl
  have h₂ : (((torsionBoundaryModuleFiberEquiv Λ F Q).trans
        (torsionBoundaryForgetEquiv Λ U F Q)).trans
        (torsionBoundaryRestrictionEquiv Λ U F Q).toAddEquiv) m =
      (torsionBoundaryRestrictionEquiv Λ U F Q).toAddEquiv
        (((torsionBoundaryModuleFiberEquiv Λ F Q).trans (torsionBoundaryForgetEquiv Λ U F Q)) m) :=
    AddEquiv.trans_apply _ _ _
  have h₃ : ((torsionBoundaryModuleFiberEquiv Λ F Q).trans (torsionBoundaryForgetEquiv Λ U F Q)) m =
      torsionBoundaryForgetEquiv Λ U F Q (torsionBoundaryModuleFiberEquiv Λ F Q m) := rfl
  have h₄ : (torsionBoundaryRestrictionEquiv Λ U F Q).toAddEquiv
        (torsionBoundaryForgetEquiv Λ U F Q (torsionBoundaryModuleFiberEquiv Λ F Q m)) =
      torsionBoundaryRestrictionEquiv Λ U F Q
        (torsionBoundaryForgetEquiv Λ U F Q (torsionBoundaryModuleFiberEquiv Λ F Q m)) := rfl
  exact h₁.trans (h₂.trans
    ((congrArg (torsionBoundaryRestrictionEquiv Λ U F Q).toAddEquiv h₃).trans h₄))

/-- `torsionBoundaryModuleAddEquiv` intertwines the action of `σ ∈ Gal(K^sep/K_Q)` on the local
Galois module with the action of `σ`, viewed in `Gal(K^sep/K)`, on the generic Galois module. -/
theorem torsionBoundaryModuleAddEquiv_ρ
    (F : Sheaf (Scheme.smallEtaleTopology U) (ModuleCat.{u + 1} Λ))
    (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField)))
    (σ : Gal(SeparableClosure C.functionField/placeDecompositionField C W Q))
    (m : (torsionBoundaryModule Λ F Q).V) :
    torsionBoundaryModuleAddEquiv Λ F Q (((torsionBoundaryModule Λ F Q).ρ σ).asHom.hom m) =
      (torsionGenericMonodromy Λ U F).ρ (AlgEquiv.restrictScalars C.functionField σ)
        (torsionBoundaryModuleAddEquiv Λ F Q m) := by
  have h₀ : torsionBoundaryForgetEquiv Λ U F Q
        (torsionBoundaryModuleFiberEquiv Λ F Q (((torsionBoundaryModule Λ F Q).ρ σ).asHom.hom m)) =
      (fiberAct (Scheme.galoisPoint (placeDecompositionField C W Q)
          (SeparableClosure C.functionField)) (Scheme.galoisPointAct _ _)
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) (henselianPoint C U W Q)).obj F).obj σ).hom
        (torsionBoundaryForgetEquiv Λ U F Q (torsionBoundaryModuleFiberEquiv Λ F Q m)) :=
    (congrArg (torsionBoundaryForgetEquiv Λ U F Q)
      (torsionBoundaryModuleFiberEquiv_ρ Λ F Q σ m)).trans
      (torsionBoundaryForgetEquiv_presheafFiberAct Λ F Q σ _)
  exact (torsionBoundaryModuleAddEquiv_apply Λ F Q _).trans
    ((congrArg (torsionBoundaryRestrictionEquiv Λ U F Q) h₀).trans
      ((torsionBoundaryRestrictionEquiv_fiberAct Λ F Q σ _).trans
        (congrArg ((torsionGenericMonodromy Λ U F).ρ (AlgEquiv.restrictScalars C.functionField σ))
          (torsionBoundaryModuleAddEquiv_apply Λ F Q m).symm)))

end Boundary

end Langlands.Henniart.Laumon
