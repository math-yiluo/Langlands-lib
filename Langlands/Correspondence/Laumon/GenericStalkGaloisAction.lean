import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.TorsionBoundaryConjugation
import Langlands.Sheaf.PointActionModules
import Langlands.CategoryTheory.Galois.FiberEquivariance
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.StalkTransport
import WeilConjectures.AlgebraicGeometry.FundamentalGroup.GaloisAction

/-!
# The Galois action on the stalk at a geometric point over a field point

Let `h : Spec L ⟶ X` be a morphism from the spectrum of a field, `Ω` a separably closed field
over `L` and `F` an étale sheaf of `Λ`-modules on `X`.

* `galoisFiberUpperStarModuleIso`: the fibre of `h^* F` at weil-conjectures's Galois point
  `Spec Ω → Spec L` (`AlgebraicGeometry.Scheme.galoisPoint`) is, as a `Λ`-module, the stalk of
  `F` at the geometric point `Spec Ω → Spec L → X`. This is the `Λ`-linear form of
  `galoisFiberUpperStarIso`.
* `galoisFiberUpperStarModuleIso_inv_presheafFiber_galoisOverHom`: under this identification the
  action of `σ ∈ Gal(Ω/L)` on the fibre (`Langlands.Sheaf.PointActionModules.fiberRepresentation`)
  is the map of stalks given by the automorphism `Spec σ` of the geometric point.

For a finite locally constant sheaf `F` of modules over a finite ring, weil-conjectures defines
the action of a fundamental group `G` of `X` at a geometric point `s` on the stalk `F_s`
(`AlgebraicGeometry.Scheme.IsFiniteLocallyConstantSheaf.galoisAct`) through the geometric fibre at
`s` of the finite étale `X`-scheme representing `F`.

* `IsFiniteLocallyConstantSheaf.fiberEquiv_presheafFiber_precomp`: the map of stalks given by an
  automorphism `a` of `s` corresponds on that geometric fibre to precomposition with `a`.
* `IsFiniteLocallyConstantSheaf.galoisAct_galoisToFundamentalGroup`: for the geometric point
  `s = Spec Ω → Spec K → X` over a point `y : Spec K → X` of a connected scheme, the image of
  `σ ∈ Gal(Ω/K)` in `G` (`AlgebraicGeometry.Scheme.FiniteEtale.galoisToFundamentalGroup`) acts on
  `F_s` by the map of stalks given by `Spec σ`. This describes the action of `G` only after
  restriction along `galoisToFundamentalGroup`: the elements of `G` that are images of Galois
  elements act by the automorphisms `Spec σ` of `s`.
* `galoisFiberUpperStarModuleIso_hom_fiberRepresentation`: combining the two, the identification
  `galoisFiberUpperStarModuleIso` intertwines the Galois action on the fibre of `y^* F` with the
  action of the image of `Gal(Ω/K)` in `G` on `F_s`.
* `IsFiniteLocallyConstantSheaf.galoisAct_comm_of_isPretransitive`: for a connected scheme `X`,
  if a group `H` maps to `G` and acts transitively on the geometric fibres at `s` of connected
  finite étale `X`-schemes, every map of stalks of finite locally constant sheaves that commutes
  with the action of `H` commutes with the action of `G`. Connectedness of `X` is needed: the
  geometric fibre functor at `s` is a fibre functor of a Galois category only on a connected
  scheme.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u

open CategoryTheory Limits Opposite

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry Scheme

section GaloisFiber

variable (Λ : Type (u + 1)) [Field Λ] {X : Scheme.{u}} {L : Type u} [Field L] (Ω : Type u)
  [Field Ω] [Algebra L Ω] [IsSepClosed Ω] (h : Spec (.of L) ⟶ X)

/-- The fibre at the Galois point `Spec Ω → Spec L` of the pullback of an étale sheaf `F` of
`Λ`-modules along `h : Spec L → X` is, as a `Λ`-module, the stalk of `F` at the geometric point
`Spec Ω → Spec L → X`. -/
def galoisFiberUpperStarModuleIso (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (galoisPoint L Ω).sheafFiber.obj ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F) ≅
      (pointSmallEtale (specAlgebraMap L Ω ≫ h)).sheafFiber.obj F :=
  ((pointSmallEtale (specAlgebraMap L Ω)).uliftSheafFiberIso _).app _ ≪≫
    (Etale.upperStarCompSheafFiberIso _ h (specAlgebraMap L Ω)).app F

/-- **Germs under `galoisFiberUpperStarModuleIso`.** The germ of a section `t ∈ F(V)` at a point
`v` of `V` over `Spec Ω → Spec L → X` corresponds to the germ of its image under the unit of
`h^* ⊣ h_*` at the point `(v, Spec Ω → Spec L)` of `V ×_X Spec L`. -/
lemma toPresheafFiber_galoisFiberUpperStarModuleIso_inv
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (V : X.Etale)
    (v : (pointSmallEtale (specAlgebraMap L Ω ≫ h)).fiber.obj V) :
    (pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber V v F.obj ≫
        (galoisFiberUpperStarModuleIso Λ Ω h F).inv =
      ((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app F).hom.app (op V) ≫
        (galoisPoint L Ω).toPresheafFiber (h.Etale.obj V)
          (ULift.up ((pointSmallEtaleFiberEtaleIso h (specAlgebraMap L Ω)).inv.app V v))
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj := by
  rw [Iso.comp_inv_eq]
  simp only [galoisFiberUpperStarModuleIso, Iso.trans_hom, Iso.app_hom, Category.assoc]
  rw [← Etale.unit_app_toPresheafFiber_upperStarCompSheafFiberIso_hom _ h F _ V v]
  congr 1
  rw [← Category.assoc]
  congr 1
  exact ((pointSmallEtale (specAlgebraMap L Ω)).toPresheafFiber_uliftSheafFiberIso_hom_app
    (ModuleCat.{u + 1} Λ) ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F) _ _).symm

/-- `toPresheafFiber_galoisFiberUpperStarModuleIso_inv` on elements. -/
lemma galoisFiberUpperStarModuleIso_inv_toPresheafFiber
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (V : X.Etale)
    (v : (pointSmallEtale (specAlgebraMap L Ω ≫ h)).fiber.obj V) (t : F.obj.obj (op V)) :
    (galoisFiberUpperStarModuleIso Λ Ω h F).inv
        ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber V v F.obj t) =
      (galoisPoint L Ω).toPresheafFiber (h.Etale.obj V)
          (ULift.up ((pointSmallEtaleFiberEtaleIso h (specAlgebraMap L Ω)).inv.app V v))
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj
        (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app F).hom.app
          (op V) t) := by
  have h1 := ConcreteCategory.congr_hom
    (toPresheafFiber_galoisFiberUpperStarModuleIso_inv Λ Ω h F V v) t
  simp only [ConcreteCategory.comp_apply] at h1
  exact h1

/-- **The Galois action through `galoisFiberUpperStarModuleIso`.** Under the identification of
the fibre of `h^* F` at the Galois point with the stalk of `F` at `Spec Ω → Spec L → X`, the
action of `σ ∈ Gal(Ω/L)` on the fibre is the map of stalks given by the automorphism `Spec σ` of
the geometric point. -/
lemma galoisFiberUpperStarModuleIso_inv_presheafFiber_galoisOverHom
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (σ : Gal(Ω/L))
    (p : ToType ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).presheafFiber.obj F.obj)) :
    (galoisFiberUpperStarModuleIso Λ Ω h F).inv
        ((GrothendieckTopology.Point.Hom.presheafFiber
          (pointSmallEtalePrecompHom _ (galoisOverHom_left_comp h σ))).app F.obj p) =
      Sheaf.PointActionModules.fiberRepresentation (galoisPoint L Ω) (galoisPointAct L Ω) Λ
        ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj σ
        ((galoisFiberUpperStarModuleIso Λ Ω h F).inv p) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨V, v, t, rfl⟩ :=
    (pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber_jointly_surjective p
  rw [presheafFiber_pointSmallEtalePrecompHom_apply,
    galoisFiberUpperStarModuleIso_inv_toPresheafFiber,
    galoisFiberUpperStarModuleIso_inv_toPresheafFiber,
    Sheaf.PointActionModules.fiberRepresentation_toPresheafFiber,
    pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom]
  rfl

end GaloisFiber

end Langlands.Henniart.Laumon

namespace AlgebraicGeometry.Scheme

section FiniteLocallyConstant

variable {Y : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Y)
  {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]
  {F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)}

/-- The stalk at `s` of a finite locally constant sheaf of `Λ`-modules, as a set, is the
geometric fibre at `s` of the finite étale `Y`-scheme representing its underlying sheaf of
sets. -/
def IsFiniteLocallyConstantSheaf.fiberEquiv (hF : IsFiniteLocallyConstantSheaf F) :
    (((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj F : Type (u + 1)) ≃
      (FiniteEtale.fiber s).obj
        ((FiniteEtale.equivalenceFiniteLocallyConstant Y).inverse.obj hF.toFLC) :=
  (hF.stalkEquiv s).trans ((FiniteLocallyConstant.stalkEquiv s hF.toFLC).trans Equiv.ulift)

/-- The action of `g ∈ G` on the stalk of a finite locally constant sheaf of `Λ`-modules is its
action on the geometric fibre of the representing finite étale scheme. -/
lemma IsFiniteLocallyConstantSheaf.galoisAct_eq_fiberEquiv (G : Type u) [Group G]
    [∀ P, MulAction G ((FiniteEtale.fiber s).obj P)] (hF : IsFiniteLocallyConstantSheaf F) (g : G)
    (x : ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj F) :
    hF.galoisAct s G g x = (hF.fiberEquiv s).symm (g • hF.fiberEquiv s x) :=
  rfl

/-- `IsFiniteLocallyConstantSheaf.fiberEquiv` on germs: the germ at `v` of a section `t ∈ F(V)`
is sent to the image of `v` under the morphism `V ⟶ P` corresponding to `t`, where `P` is the
finite étale `Y`-scheme representing `F`. -/
lemma IsFiniteLocallyConstantSheaf.fiberEquiv_toPresheafFiber
    (hF : IsFiniteLocallyConstantSheaf F) (V : Y.Etale) (v : (pointSmallEtale s).fiber.obj V)
    (t : F.obj.obj (op V)) :
    hF.fiberEquiv s ((pointSmallEtale s).toPresheafFiber V v F.obj t) =
      (pointSmallEtale s).fiber.map
        (((FiniteEtale.equivalenceFiniteLocallyConstant Y).counitIso.inv.app hF.toFLC).hom.hom.app
          (op V) t).down v := by
  simp only [fiberEquiv, Equiv.trans_apply]
  erw [IsFiniteLocallyConstantSheaf.stalkEquiv_toPresheafFiber,
    FiniteLocallyConstant.stalkEquiv_toPresheafFiber]
  rfl

/-- **Maps of stalks given by automorphisms of the geometric point.** For an endomorphism `a` of
`Spec Ω` with `a ≫ s = s`, the map of stalks of a finite locally constant sheaf of `Λ`-modules
given by `a` is precomposition with `a` on the geometric fibre of the representing finite étale
scheme. -/
lemma IsFiniteLocallyConstantSheaf.fiberEquiv_presheafFiber_precomp
    (hF : IsFiniteLocallyConstantSheaf F) {a : Spec (.of Ω) ⟶ Spec (.of Ω)} (ha : a ≫ s = s)
    (p : ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj F) :
    (hF.fiberEquiv s ((GrothendieckTopology.Point.Hom.presheafFiber
      (pointSmallEtalePrecompHom a ha)).app F.obj p)).left = a ≫ (hF.fiberEquiv s p).left := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨V, v, t, rfl⟩ := (pointSmallEtale s).toPresheafFiber_jointly_surjective p
  have h1 := presheafFiber_pointSmallEtalePrecompHom_apply Λ a ha V v F.obj t
  erw [h1, fiberEquiv_toPresheafFiber, fiberEquiv_toPresheafFiber]
  exact Category.assoc (obj := Scheme.{u}) _ _ _

end FiniteLocallyConstant

section GaloisToFundamentalGroup

variable {Y : Scheme.{u}} [ConnectedSpace Y] {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  [IsSepClosed Ω] (y : Spec (.of K) ⟶ Y)
  (G : Type u) [Group G] [∀ P, MulAction G ((FiniteEtale.fiber (FiniteEtale.pointOfAlgebra Ω y)).obj P)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [PreGaloisCategory.IsFundamentalGroup (FiniteEtale.fiber (FiniteEtale.pointOfAlgebra Ω y)) G]
  {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

omit [ConnectedSpace Y] [IsSepClosed Ω] in
/-- `Spec σ` is an automorphism of the geometric point `Spec Ω → Spec K → Y`. -/
lemma specMap_comp_pointOfAlgebra (σ : Gal(Ω/K)) :
    Spec.map (CommRingCat.ofHom (σ : Ω →+* Ω)) ≫ FiniteEtale.pointOfAlgebra Ω y =
      FiniteEtale.pointOfAlgebra Ω y :=
  FiniteEtale.specMapIso_hom_comp_pointOfAlgebra y σ

/-- **The image of a Galois element in the fundamental group acts on stalks by `Spec σ`.** For a
finite locally constant sheaf `F` of `Λ`-modules on a connected scheme `Y`, a point
`y : Spec K → Y` and the geometric point `s = Spec Ω → Spec K → Y`, the image of `σ ∈ Gal(Ω/K)`
in a fundamental group `G` of `Y` at `s` acts on the stalk `F_s` by the map of stalks given by
the automorphism `Spec σ` of `s`. -/
lemma IsFiniteLocallyConstantSheaf.galoisAct_galoisToFundamentalGroup
    {F : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (hF : IsFiniteLocallyConstantSheaf F)
    (σ : Gal(Ω/K))
    (p : ((pointSmallEtale (FiniteEtale.pointOfAlgebra Ω y)).sheafFiber
      (A := ModuleCat.{u + 1} Λ)).obj F) :
    hF.galoisAct (FiniteEtale.pointOfAlgebra Ω y) G
        (FiniteEtale.galoisToFundamentalGroup y (Iso.refl _) G σ) p =
      (GrothendieckTopology.Point.Hom.presheafFiber
        (pointSmallEtalePrecompHom _ (specMap_comp_pointOfAlgebra y σ))).app F.obj p := by
  rw [galoisAct_eq_fiberEquiv, Equiv.symm_apply_eq]
  refine FiniteEtale.fiber_ext _ ?_
  rw [fiberEquiv_presheafFiber_precomp]
  have := FiniteEtale.galoisToFundamentalGroup_smul y (Iso.refl _) G σ _ (hF.fiberEquiv _ p)
  simp only [Iso.refl_hom, NatTrans.id_app] at this
  erw [this]
  rfl

end GaloisToFundamentalGroup

section Equivariance

variable {Y : Scheme.{u}} [ConnectedSpace Y] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Y) {G : Type u} [Group G] [∀ P, MulAction G ((FiniteEtale.fiber s).obj P)]
  [PreGaloisCategory.IsNaturalSMul (FiniteEtale.fiber s) G] {H : Type*} [Group H] (ρ : H →* G)
  {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

/-- **Equivariance for a group acting transitively on connected fibres.** Let `Y` be a connected
scheme, `s` a geometric point of `Y` and `ρ : H →* G` a homomorphism to a group acting naturally
on the geometric fibres at `s`, such that `H` acts
transitively through `ρ` on the geometric fibre at `s` of every connected finite étale
`Y`-scheme. Then a map between the stalks at `s` of finite locally constant sheaves of
`Λ`-modules that commutes with the action of `ρ(H)` commutes with the action of `G`. -/
lemma IsFiniteLocallyConstantSheaf.galoisAct_comm_of_isPretransitive
    (hρ : ∀ (P : Y.FiniteEtale), PreGaloisCategory.IsConnected P →
      ∀ x y : (FiniteEtale.fiber s).obj P, ∃ k : H, ρ k • x = y)
    {F F' : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (hF : IsFiniteLocallyConstantSheaf F)
    (hF' : IsFiniteLocallyConstantSheaf F')
    (φ : ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj F →
      ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj F')
    (hφ : ∀ (k : H) x, φ (hF.galoisAct s G (ρ k) x) = hF'.galoisAct s G (ρ k) (φ x))
    (g : G) (x : ((pointSmallEtale s).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj F) :
    φ (hF.galoisAct s G g x) = hF'.galoisAct s G g (φ x) := by
  let ψ : (FiniteEtale.fiber s).obj
        ((FiniteEtale.equivalenceFiniteLocallyConstant Y).inverse.obj hF.toFLC) →
      (FiniteEtale.fiber s).obj
        ((FiniteEtale.equivalenceFiniteLocallyConstant Y).inverse.obj hF'.toFLC) :=
    fun a ↦ hF'.fiberEquiv s (φ ((hF.fiberEquiv s).symm a))
  have hψ (k : H) (a) : ψ (ρ k • a) = ρ k • ψ a := by
    have := hφ k ((hF.fiberEquiv s).symm a)
    simp only [galoisAct_eq_fiberEquiv, Equiv.apply_symm_apply] at this
    simp only [ψ, this, Equiv.apply_symm_apply]
  have key := PreGaloisCategory.map_smul_of_map_smul_comp (FiniteEtale.fiber s) ρ hρ ψ hψ g
    (hF.fiberEquiv s x)
  simp only [ψ, Equiv.symm_apply_apply] at key
  rw [galoisAct_eq_fiberEquiv, galoisAct_eq_fiberEquiv, ← key, Equiv.symm_apply_apply]

end Equivariance

end AlgebraicGeometry.Scheme

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry Scheme

section Combined

variable (Λ : Type (u + 1)) [Field Λ] [Finite Λ] {X : Scheme.{u}} [ConnectedSpace X]
  {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosed Ω] (y : Spec (.of K) ⟶ X)
  (G : Type u) [Group G] [∀ P, MulAction G ((FiniteEtale.fiber (FiniteEtale.pointOfAlgebra Ω y)).obj P)]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [PreGaloisCategory.IsFundamentalGroup (FiniteEtale.fiber (FiniteEtale.pointOfAlgebra Ω y)) G]

/-- **The generic Galois action is the action of the fundamental group.** For a finite locally
constant sheaf `F` of `Λ`-modules on a connected scheme `X` and a point `y : Spec K → X`, the
identification `galoisFiberUpperStarModuleIso` of the fibre of `y^* F` at the Galois point
`Spec Ω → Spec K` with the stalk of `F` at `s = Spec Ω → Spec K → X` sends the action of
`σ ∈ Gal(Ω/K)` to the action on `F_s` of its image in a fundamental group `G` of `X` at `s`
(`AlgebraicGeometry.Scheme.FiniteEtale.galoisToFundamentalGroup`). -/
lemma galoisFiberUpperStarModuleIso_hom_fiberRepresentation
    {F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (hF : IsFiniteLocallyConstantSheaf F)
    (σ : Gal(Ω/K))
    (z : ((galoisPoint K Ω).sheafFiber (A := ModuleCat.{u + 1} Λ)).obj
      ((Etale.upperStar (ModuleCat.{u + 1} Λ) y).obj F)) :
    (galoisFiberUpperStarModuleIso Λ Ω y F).hom
        (Sheaf.PointActionModules.fiberRepresentation (galoisPoint K Ω) (galoisPointAct K Ω) Λ
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) y).obj F).obj σ z) =
      hF.galoisAct (FiniteEtale.pointOfAlgebra Ω y) G
        (FiniteEtale.galoisToFundamentalGroup y (Iso.refl _) G σ)
        ((galoisFiberUpperStarModuleIso Λ Ω y F).hom z) := by
  rw [IsFiniteLocallyConstantSheaf.galoisAct_galoisToFundamentalGroup]
  apply (galoisFiberUpperStarModuleIso Λ Ω y F).toLinearEquiv.symm.injective
  change (galoisFiberUpperStarModuleIso Λ Ω y F).inv _ = (galoisFiberUpperStarModuleIso Λ Ω y F).inv _
  rw [Iso.hom_inv_id_apply]
  erw [galoisFiberUpperStarModuleIso_inv_presheafFiber_galoisOverHom Λ Ω y F σ]
  rw [Iso.hom_inv_id_apply]

end Combined

end Langlands.Henniart.Laumon
