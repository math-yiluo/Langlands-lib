import Langlands.MathlibBase
import Langlands.Geometry.SeparableFiniteEtaleStalk
import Langlands.Correspondence.Laumon.TorsionBoundaryConjugation
import Langlands.Correspondence.Laumon.TorsionGenericRankFiniteLowerStar
import Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction

/-!
# The generic Galois module of a finite étale direct image

Let `f : Y ⟶ X` be a finite morphism of integral schemes, `U ⊆ X` a nonempty open with nonempty
preimage `f⁻¹(U)` over which `f` is étale, with `f` mapping the generic point of `Y` to that of
`X`. Write `K = K(X)`, `L = K(Y)` and let `τ : L^sep ≅ K^sep` be a ring isomorphism over `K`.
This file proves `TorsionGenericModuleFiniteLowerStarStatement` (module
`Langlands.Correspondence.Laumon.TorsionFiniteLowerStarSwanReduction`): for every commutative ring
`Λ` and every étale sheaf `G` of `Λ`-modules on `f⁻¹(U)`, the generic Galois module of
`(f|_U)_* G` is isomorphic to the module coinduced from the generic Galois module of `G` along
`galoisTransportHom τ hτ : Gal(L^sep/L) → Gal(K^sep/K)`, `σ ↦ τ σ τ⁻¹`. This identification
gives the generic rank comparison used in Raynaud's proof of Lemme 1 (*Caractéristique
d'Euler-Poincaré d'un faisceau et cohomologie des variétés abéliennes*, Séminaire Bourbaki 286,
1965, §4, printed p. 134). The proof of Lemme 2 on the same page describes the right-translation
model for a constant source sheaf on a finite Galois cover.

## Proof

The general part (namespace `GenericModuleCoinduction`) works with a finite étale `g : T ⟶ S`,
points `ηS : Spec K ⟶ S`, `ηT : Spec L ⟶ T` with `ηT ≫ g = Spec(K → L) ≫ ηS`, separably closed
`K^sep`, `L^sep` and `τ`; write `s = Spec K^sep ⟶ Spec K ⟶ S`, `t₀' = Spec L^sep ⟶ Spec L ⟶ T`
and `t₀ = Spec τ ≫ t₀'` (`basePoint`), a geometric point of `T` over `s`.

1. The fibre of the pullback of a sheaf `F` along `h : Spec L ⟶ X` at the Galois point
   `Spec Ω ⟶ Spec L` is the stalk of `F` at `Spec Ω ⟶ Spec L ⟶ X` (`galoisFiberIso`, for any
   commutative ring `Λ`), and `σ ∈ Gal(Ω/L)` acts on it through the map of stalks along `Spec σ`
   (`galoisFiberIso_inv_precompHom`).
2. A germ `v` of `g_* G` at `s` gives the function `x ↦ T(r_{t₀}(x · v))` on `Gal(K^sep/K)`
   (`coinducedFun`): `x · v` is the image of `v` along `Spec x`, `r_{t₀}` restricts germs of
   `g_* G` at `s` to germs of `G` at `t₀` (`stalkRestrict` of
   `Langlands.Geometry.SeparableFiniteEtaleStalk`) and `T` moves germs at `t₀` to germs at `t₀'`
   along `Spec τ⁻¹`. It is equivariant (`coinducedFun_precompHom`) and satisfies the coinduction
   condition (`coinducedFun_galoisTransportHom_mul`), since `Spec (τ σ τ⁻¹)` fixes `t₀`
   (`specMap_galoisTransportHom_comp`) and restriction of germs commutes with the maps along
   `Spec x` (`stalkRestrict_precompHom_apply`).
3. `coinducedFun` is bijective onto the functions satisfying the coinduction condition
   (`coinducedFun_injective`, `coinducedFun_surjective`) when `Gal(K^sep/K)` acts transitively on
   the geometric points of `T` over `s` and `ηT` is a monomorphism: the stalk of `g_* G` at `s`
   is the product of the stalks of `G` at these points (`bijective_stalkRestrict`), each of them
   is moved to `t₀` by some `Spec x`, and the stabiliser of `t₀` is the image of
   `galoisTransportHom τ hτ` (`exists_galoisTransportHom_eq`).
4. Transported through `galoisFiberIso` on both sides, this is an isomorphism of actions
   (`coinducedHom`, `coinducedHom_bijective`, `nonempty_iso_coinducedAction`).

For the generic points `ηS : Spec K(X) ⟶ U` and `ηT : Spec K(Y) ⟶ f⁻¹(U)` the compatibility is
`curveGenericPoint_comp_morphismRestrict` and `ηT` is a monomorphism (`mono_curveGenericPoint`).
The transitivity (`exists_galoisOverHom_comp_eq_basePoint`) holds because the geometric points of
`f⁻¹(U)` over `s` are the points `Spec ψ ≫ ηT` for the `K`-embeddings `ψ : L → K^sep`
(`algHomToGeometricFiber_bijective`), and any two `K`-embeddings of `L` into the normal extension
`K^sep` of `K` differ by an automorphism of `K^sep` over `K` (`AlgHom.liftNormal`).

## Main results

* `GenericModuleCoinduction.nonempty_iso_coinducedAction`: the general form above.
* `exists_galoisOverHom_comp_eq_basePoint`: `Gal(K(X)^sep / K(X))` acts transitively on the
  geometric points of `f⁻¹(U)` over the geometric generic point of `U`.
* `torsionGenericModuleFiniteLowerStar_of_separableFiniteEtaleStalk`: `TorsionGenericModuleFiniteLowerStarStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme
open Langlands.Geometry.SeparableFiniteEtaleStalk

namespace Langlands.Henniart.Laumon

namespace GenericModuleCoinduction

section GaloisFiber

variable (Λ : Type (u + 1)) [CommRing Λ] {X : Scheme.{u}} {L : Type u} [Field L] (Ω : Type u)
  [Field Ω] [Algebra L Ω] [IsSepClosed Ω] (h : Spec (.of L) ⟶ X)

/-- The fibre at the Galois point `Spec Ω → Spec L` of the pullback of an étale sheaf `F` of
`Λ`-modules along `h : Spec L → X`, as an abelian group, is the stalk of `F` at the geometric
point `Spec Ω → Spec L → X`. This is the construction of `galoisFiberUpperStarIso` of
`Langlands.Correspondence.Laumon.TorsionBoundaryConjugation`, for a commutative ring `Λ` instead
of a field. -/
def galoisFiberIso (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (galoisPoint L Ω).sheafFiber.obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F)) ≅
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj
        ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).sheafFiber.obj F) :=
  ((galoisPoint L Ω).sheafFiberCompIso _).app _ ≪≫
    (forget₂ _ _).mapIso
      (((pointSmallEtale (specAlgebraMap L Ω)).uliftSheafFiberIso _).app _ ≪≫
        (Etale.upperStarCompSheafFiberIso _ h (specAlgebraMap L Ω)).app F)

set_option backward.isDefEq.respectTransparency false in
/-- **Germs under `galoisFiberIso`.** The germ of a section `t ∈ F(V)` at a point `v` of `V` over
`Spec Ω → Spec L → X` corresponds to the germ of its image under the unit of `h^* ⊣ h_*` at the
point `(v, Spec Ω → Spec L)` of `V ×_X Spec L`. -/
lemma toPresheafFiber_galoisFiberIso_inv
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (V : X.Etale)
    (v : (pointSmallEtale (specAlgebraMap L Ω ≫ h)).fiber.obj V) :
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
        ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber V v F.obj) ≫
        (galoisFiberIso Λ Ω h F).inv =
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
          (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app F).hom.app
            (op V)) ≫
        (galoisPoint L Ω).toPresheafFiber (h.Etale.obj V)
          (ULift.up ((pointSmallEtaleFiberEtaleIso h (specAlgebraMap L Ω)).inv.app V v))
          (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
            forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) := by
  rw [Iso.comp_inv_eq]
  simp only [galoisFiberIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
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

/-- `toPresheafFiber_galoisFiberIso_inv` on elements. -/
lemma galoisFiberIso_inv_toPresheafFiber
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (V : X.Etale)
    (v : (pointSmallEtale (specAlgebraMap L Ω ≫ h)).fiber.obj V) (t : F.obj.obj (op V)) :
    (galoisFiberIso Λ Ω h F).inv
        ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber V v F.obj t) =
      (galoisPoint L Ω).toPresheafFiber (h.Etale.obj V)
          (ULift.up ((pointSmallEtaleFiberEtaleIso h (specAlgebraMap L Ω)).inv.app V v))
          (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
            forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})
        (((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) h).unit.app F).hom.app
          (op V) t) := by
  have h1 := ConcreteCategory.congr_hom (toPresheafFiber_galoisFiberIso_inv Λ Ω h F V v) t
  simp only at h1
  exact h1

set_option backward.isDefEq.respectTransparency false in
/-- **The Galois action through `galoisFiberIso`.** Under the identification of the fibre of
`h^* F` at the Galois point with the stalk of `F` at `Spec Ω → Spec L → X`, the action of
`σ ∈ Gal(Ω/L)` on the fibre is the map of stalks given by `Spec σ`. -/
lemma galoisFiberIso_inv_precompHom
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (σ : Gal(Ω/L))
    (p : ToType ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).presheafFiber.obj F.obj)) :
    (galoisFiberIso Λ Ω h F).inv
        ((GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom _ (galoisOverHom_left_comp h σ))).app F.obj p) =
      (galoisPoint L Ω).presheafFiberAct (galoisPointAct L Ω)
        (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
          forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ
        ((galoisFiberIso Λ Ω h F).inv p) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (CategoryTheory.forget (ModuleCat.{u + 1} Λ)) :=
    preservesFilteredColimitsOfSize_shrink.{u, u + 1, u, u + 1} _
  obtain ⟨V, v, t, rfl⟩ :=
    (pointSmallEtale (specAlgebraMap L Ω ≫ h)).toPresheafFiber_jointly_surjective p
  rw [precompHom_apply, galoisFiberIso_inv_toPresheafFiber,
    galoisFiberIso_inv_toPresheafFiber,
    GrothendieckTopology.Point.toPresheafFiber_presheafFiberAct_apply]
  have hv : (precompHom _ (galoisOverHom_left_comp h σ)).hom.app V v =
      (pointSmallEtalePrecompHom _ (galoisOverHom_left_comp h σ)).hom.app V v :=
    Over.OverMorphism.ext (by
      rw [precompHom_hom_app_left, pointSmallEtalePrecompHom_hom_app_left])
  rw [hv]
  have := pointSmallEtaleFiberEtaleIso_inv_app_galoisOverHom Ω h σ V v
  erw [this]
  rfl

/-- `galoisFiberIso_inv_precompHom`, read through the forward map of `galoisFiberIso`. -/
lemma galoisFiberIso_hom_presheafFiberAct
    (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (σ : Gal(Ω/L))
    (m : ToType ((galoisPoint L Ω).presheafFiber.obj
      (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
        forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}))) :
    (galoisFiberIso Λ Ω h F).hom
        ((galoisPoint L Ω).presheafFiberAct (galoisPointAct L Ω)
          (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
            forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ m) =
      (GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom _ (galoisOverHom_left_comp h σ))).app F.obj
        ((galoisFiberIso Λ Ω h F).hom m) := by
  have h1 := congrArg (galoisFiberIso Λ Ω h F).hom
    (galoisFiberIso_inv_precompHom Λ Ω h F σ ((galoisFiberIso Λ Ω h F).hom m))
  exact (congrArg (fun z ↦ (galoisFiberIso Λ Ω h F).hom
      ((galoisPoint L Ω).presheafFiberAct (galoisPointAct L Ω)
        (((Etale.upperStar (ModuleCat.{u + 1} Λ) h).obj F).obj ⋙
          forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}) σ z))
      (Iso.hom_inv_id_apply (galoisFiberIso Λ Ω h F) m).symm).trans
    (h1.symm.trans (Iso.inv_hom_id_apply (galoisFiberIso Λ Ω h F) _))

/-- `galoisFiberIso` composed with its inverse, on stalk elements. -/
lemma galoisFiberIso_hom_inv_apply (F : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (p : ToType ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj
        ((pointSmallEtale (specAlgebraMap L Ω ≫ h)).sheafFiber.obj F))) :
    (galoisFiberIso Λ Ω h F).hom ((galoisFiberIso Λ Ω h F).inv p) = p :=
  Iso.inv_hom_id_apply (galoisFiberIso Λ Ω h F) p

end GaloisFiber

section Points

variable {S T : Scheme.{u}} (g : T ⟶ S)
  {K L Ks Ls : Type u} [Field K] [Field L] [Field Ks] [Field Ls]
  [Algebra K L] [Algebra K Ks] [Algebra L Ls]
  (τ : Ls ≃+* Ks) (hτ : ∀ a : K, τ (algebraMap L Ls (algebraMap K L a)) = algebraMap K Ks a)
  (ηS : Spec (.of K) ⟶ S) (ηT : Spec (.of L) ⟶ T)
  (hη : ηT ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ ηS)

omit [Field K] [Field L] [Field Ks] [Field Ls] in
/-- `Spec` of a composite of ring maps. -/
lemma specMap_ofHom_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C] (φ : B →+* C)
    (ψ : A →+* B) :
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom ψ) =
      Spec.map (CommRingCat.ofHom (φ.comp ψ)) := by
  rw [← Spec.map_comp]
  rfl

include hτ hη in
/-- The geometric point `Spec Ks → Spec Ls → Spec L → T` (through `τ`) lies over the geometric point
`Spec Ks → Spec K → S`. -/
lemma basePoint_comp :
    (Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫ specAlgebraMap L Ls ≫ ηT) ≫ g =
      specAlgebraMap K Ks ≫ ηS := by
  have e : ((τ : Ls →+* Ks).comp (algebraMap L Ls)).comp (algebraMap K L) = algebraMap K Ks :=
    RingHom.ext hτ
  rw [Category.assoc, Category.assoc, hη, specAlgebraMap, specAlgebraMap]
  simp only [← Category.assoc]
  rw [specMap_ofHom_comp, specMap_ofHom_comp, e]

/-- The geometric point `t₀ = Spec τ ≫ (Spec Ls → Spec L → T)` of `T` over the geometric point
`Spec Ks → Spec K → S`. -/
def basePoint : g.GeometricFiber (specAlgebraMap K Ks ≫ ηS) :=
  ⟨Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫ specAlgebraMap L Ls ≫ ηT,
    basePoint_comp g τ hτ ηS ηT hη⟩

omit [Algebra K L] [Algebra K Ks] in
/-- `Spec τ⁻¹` carries the base point `t₀` back to `Spec Ls → Spec L → T`. -/
lemma specMap_symm_comp_basePoint :
    Spec.map (CommRingCat.ofHom (τ.symm : Ks →+* Ls)) ≫
        Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫ specAlgebraMap L Ls ≫ ηT =
      specAlgebraMap L Ls ≫ ηT := by
  rw [← Category.assoc, specMap_ofHom_comp]
  have e : (τ.symm : Ks →+* Ls).comp (τ : Ls →+* Ks) = RingHom.id Ls := by
    ext x
    simp
  rw [e]
  exact (congrArg (· ≫ _) (Spec.map_id (CommRingCat.of Ls))).trans (Category.id_comp _)

include hτ in
/-- `Spec (τ σ τ⁻¹)` fixes the base point `t₀`, for `σ ∈ Gal(Ls/L)`. -/
lemma specMap_galoisTransportHom_comp (σ : Ls ≃ₐ[L] Ls) :
    Spec.map (CommRingCat.ofHom ((galoisTransportHom τ hτ σ : Ks ≃ₐ[K] Ks) : Ks →+* Ks)) ≫
        Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫ specAlgebraMap L Ls ≫ ηT =
      Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫ specAlgebraMap L Ls ≫ ηT := by
  rw [← Category.assoc, specMap_ofHom_comp]
  have e : ((galoisTransportHom τ hτ σ : Ks ≃ₐ[K] Ks) : Ks →+* Ks).comp (τ : Ls →+* Ks) =
      (τ : Ls →+* Ks).comp (σ : Ls →+* Ls) := by
    ext x
    simp
  rw [e, ← specMap_ofHom_comp, Category.assoc]
  congr 1
  exact galoisOverHom_left_comp ηT σ

include hτ in
/-- **The stabiliser of the base point.** An automorphism `k ∈ Gal(Ks/K)` with `Spec k` fixing the
base point `t₀` is `τ σ τ⁻¹` for some `σ ∈ Gal(Ls/L)`, when `Spec L → T` is a monomorphism. -/
lemma exists_galoisTransportHom_eq [Mono ηT] (k : Ks ≃ₐ[K] Ks)
    (hk : Spec.map (CommRingCat.ofHom (k : Ks →+* Ks)) ≫
        Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫ specAlgebraMap L Ls ≫ ηT =
      Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫ specAlgebraMap L Ls ≫ ηT) :
    ∃ σ : Ls ≃ₐ[L] Ls, galoisTransportHom τ hτ σ = k := by
  let m : Ls ≃+* Ls := (τ.trans k.toRingEquiv).trans τ.symm
  have hm : (m : Ls →+* Ls) = (τ.symm : Ks →+* Ls).comp (((k : Ks →+* Ks)).comp (τ : Ls →+* Ks)) := by
    ext x
    rfl
  have h1 : Spec.map (CommRingCat.ofHom (m : Ls →+* Ls)) ≫ specAlgebraMap L Ls ≫ ηT =
      specAlgebraMap L Ls ≫ ηT := by
    rw [hm, ← specMap_ofHom_comp, ← specMap_ofHom_comp, Category.assoc, Category.assoc, hk]
    exact specMap_symm_comp_basePoint τ ηT
  rw [← Category.assoc] at h1
  have h2 := (cancel_mono ηT).1 (h1.trans (Category.id_comp _).symm)
  rw [specAlgebraMap, specMap_ofHom_comp] at h2
  have h3 : (m : Ls →+* Ls).comp (algebraMap L Ls) = algebraMap L Ls :=
    congrArg CommRingCat.Hom.hom (Spec.map_injective h2)
  refine ⟨AlgEquiv.ofRingEquiv (f := m) (fun x ↦ congrArg (· x) h3), ?_⟩
  ext x
  change τ (τ.symm (k (τ (τ.symm x)))) = k x
  simp

end Points

section Core

variable {S T : Scheme.{u}} (g : T ⟶ S)
  {K L Ks Ls : Type u} [Field K] [Field L] [Field Ks] [Field Ls]
  [Algebra K L] [Algebra K Ks] [Algebra L Ls] [IsSepClosed Ks] [IsSepClosed Ls]
  (τ : Ls ≃+* Ks) (hτ : ∀ a : K, τ (algebraMap L Ls (algebraMap K L a)) = algebraMap K Ks a)
  (ηS : Spec (.of K) ⟶ S) (ηT : Spec (.of L) ⟶ T)
  (hη : ηT ≫ g = Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ ηS)
  (Λ : Type (u + 1)) [CommRing Λ] (G : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))

/-- The map from the stalk of `g_* G` at `Spec Ks → Spec K → S` to functions on `Gal(Ks/K)` with
values in the stalk of `G` at `Spec Ls → Spec L → T`: a germ `v` goes to
`x ↦ T (r_{t₀} (x · v))`, where `x · v` is the image of `v` under `Spec x`, `r_{t₀}` restricts
germs of `g_* G` to the base point `t₀` (`stalkRestrict`) and `T` moves germs at `t₀` along
`Spec τ⁻¹`. -/
def coinducedFun
    (v : ToType ((pointSmallEtale (specAlgebraMap K Ks ≫ ηS)).presheafFiber.obj
      ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G).obj))
    (x : Ks ≃ₐ[K] Ks) :
    ToType ((pointSmallEtale (specAlgebraMap L Ls ≫ ηT)).presheafFiber.obj G.obj) :=
  (GrothendieckTopology.Point.Hom.presheafFiber
      (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj
    (stalkRestrict g _ (basePoint g τ hτ ηS ηT hη) (ModuleCat.{u + 1} Λ) G
      ((GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom _ (galoisOverHom_left_comp ηS x))).app
          ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G).obj v))

/-- `Spec (x * y) = Spec x ≫ Spec y` for automorphisms of a field extension. -/
lemma galoisOverHom_mul_left {E F : Type u} [Field E] [Field F] [Algebra E F] (x y : F ≃ₐ[E] F) :
    (galoisOverHom x).left ≫ (galoisOverHom y).left = (galoisOverHom (x * y)).left := by
  rw [galoisOverHom_mul]
  rfl

/-- **Equivariance of `coinducedFun`.** -/
lemma coinducedFun_precompHom
    (v : ToType ((pointSmallEtale (specAlgebraMap K Ks ≫ ηS)).presheafFiber.obj
      ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G).obj))
    (σ x : Ks ≃ₐ[K] Ks) :
    coinducedFun g τ hτ ηS ηT hη Λ G
        ((GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom _ (galoisOverHom_left_comp ηS σ))).app
            ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G).obj v) x =
      coinducedFun g τ hτ ηS ηT hη Λ G v (x * σ) := by
  unfold coinducedFun
  rw [precompHom_comp_apply Λ _ _ _ _ _ (galoisOverHom_mul_left x σ)]

/-- `T` intertwines `Spec (τ σ τ⁻¹)` at the base point with `Spec σ`. -/
lemma precompHom_symm_galoisTransportHom (σ : Ls ≃ₐ[L] Ls)
    (w : ToType ((pointSmallEtale (Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫
      specAlgebraMap L Ls ≫ ηT)).presheafFiber.obj G.obj)) :
    (GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj
      ((GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom _ (specMap_galoisTransportHom_comp τ hτ ηT σ))).app G.obj w) =
    (GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom _ (galoisOverHom_left_comp ηT σ))).app G.obj
      ((GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj w) := by
  have e : Spec.map (CommRingCat.ofHom (τ.symm : Ks →+* Ls)) ≫
      Spec.map (CommRingCat.ofHom
        ((galoisTransportHom τ hτ σ : Ks ≃ₐ[K] Ks) : Ks →+* Ks)) =
      (galoisOverHom σ).left ≫ Spec.map (CommRingCat.ofHom (τ.symm : Ks →+* Ls)) := by
    rw [galoisOverHom_left, specMap_ofHom_comp, specMap_ofHom_comp]
    congr 2
    ext a
    change τ.symm (τ (σ (τ.symm a))) = σ (τ.symm a)
    simp
  rw [precompHom_comp_apply Λ _ _ _ _ _ e, precompHom_comp_apply Λ _ _ _ _ _ rfl]

/-- **The coinduction condition for `coinducedFun`.** -/
lemma coinducedFun_galoisTransportHom_mul
    (v : ToType ((pointSmallEtale (specAlgebraMap K Ks ≫ ηS)).presheafFiber.obj
      ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G).obj))
    (σ : Ls ≃ₐ[L] Ls) (x : Ks ≃ₐ[K] Ks) :
    coinducedFun g τ hτ ηS ηT hη Λ G v (galoisTransportHom τ hτ σ * x) =
      (GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom _ (galoisOverHom_left_comp ηT σ))).app G.obj
        (coinducedFun g τ hτ ηS ηT hη Λ G v x) := by
  unfold coinducedFun
  rw [← precompHom_comp_apply Λ _ _ _ (galoisOverHom_left_comp ηS x)
    (galoisOverHom_left_comp ηS (galoisTransportHom τ hτ σ))
    (galoisOverHom_mul_left _ x)]
  exact (congrArg ((GrothendieckTopology.Point.Hom.presheafFiber
      (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj)
    (stalkRestrict_precompHom_apply g Λ G _ (basePoint g τ hτ ηS ηT hη) _ _
      (basePoint g τ hτ ηS ηT hη) (specMap_galoisTransportHom_comp τ hτ ηT σ) _)).trans
    (precompHom_symm_galoisTransportHom τ hτ ηT Λ G σ _)

/-- `coinducedFun` at `x` through any geometric point `t` of `T` over `Spec Ks → Spec K → S` with
`Spec x ≫ t = t₀`: it is `T` applied to the image of the germ `r_t v` under `Spec x`. -/
lemma coinducedFun_eq_of_comp (t : g.GeometricFiber (specAlgebraMap K Ks ≫ ηS))
    (x : Ks ≃ₐ[K] Ks) (hx : (galoisOverHom x).left ≫ t.1 = (basePoint g τ hτ ηS ηT hη).1)
    (v : ToType ((pointSmallEtale (specAlgebraMap K Ks ≫ ηS)).presheafFiber.obj
      ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G).obj)) :
    coinducedFun g τ hτ ηS ηT hη Λ G v x =
      (GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj
        ((GrothendieckTopology.Point.Hom.presheafFiber (precompHom _ hx)).app G.obj
          (stalkRestrict g _ t (ModuleCat.{u + 1} Λ) G v)) :=
  congrArg ((GrothendieckTopology.Point.Hom.presheafFiber
      (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj)
    (stalkRestrict_precompHom_apply g Λ G _ t _ (galoisOverHom_left_comp ηS x)
      (basePoint g τ hτ ηS ηT hη) hx v)

/-- The value at `x ∈ Gal(Ks/K)` of the map from the Galois module of `g_* G` at
`Spec Ks → Spec K → S` to the Galois module of `G` at `Spec Ls → Spec L → T`: `coinducedFun`
transported through `galoisFiberIso` on both sides. -/
def coinducedFunAt (x : Ks ≃ₐ[K] Ks) :
    (galoisPoint K Ks).sheafFiber.obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) ηS).obj
            ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G))) ⟶
      (galoisPoint L Ls).sheafFiber.obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) ηT).obj G)) :=
  (galoisFiberIso Λ Ks ηS ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G)).hom ≫
    (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
      ((GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom _ (galoisOverHom_left_comp ηS x))).app
          ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G).obj ≫
        stalkRestrict g _ (basePoint g τ hτ ηS ηT hη) (ModuleCat.{u + 1} Λ) G ≫
        (GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj) ≫
    (galoisFiberIso Λ Ls ηT G).inv

/-- The map from the Galois module of `g_* G` to the module coinduced along
`galoisTransportHom τ hτ` from the Galois module of `G`. -/
def coinducedHom :
    (((galoisPoint K Ks).sheafFiberAction (galoisPointAct K Ks)).obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) ηS).obj
            ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G)))).V →+
      coinducedSubgroup (galoisTransportHom τ hτ)
        (((galoisPoint L Ls).sheafFiberAction (galoisPointAct L Ls)).obj
          ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
            ((Etale.upperStar (ModuleCat.{u + 1} Λ) ηT).obj G))) :=
  AddMonoidHom.codRestrict
    (AddMonoidHom.pi fun x ↦ (coinducedFunAt g τ hτ ηS ηT hη Λ G x).hom) _ fun m σ x ↦
      (congrArg (galoisFiberIso Λ Ls ηT G).inv
        (coinducedFun_galoisTransportHom_mul g τ hτ ηS ηT hη Λ G
          ((galoisFiberIso Λ Ks ηS ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G)).hom m)
          σ x)).trans
        (galoisFiberIso_inv_precompHom Λ Ls ηT G σ _)

/-- The value of `coinducedHom m` at `x` is `coinducedFun` at `x`, transported through
`galoisFiberIso`. -/
lemma coinducedHom_apply (m) (x : Ks ≃ₐ[K] Ks) :
    (coinducedHom g τ hτ ηS ηT hη Λ G m).1 x =
      (galoisFiberIso Λ Ls ηT G).inv (coinducedFun g τ hτ ηS ηT hη Λ G
        ((galoisFiberIso Λ Ks ηS ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G)).hom m) x) :=
  rfl

variable [IsFinite g] [Etale g]
  (htrans : ∀ t : g.GeometricFiber (specAlgebraMap K Ks ≫ ηS), ∃ x : Ks ≃ₐ[K] Ks,
    (galoisOverHom x).left ≫ t.1 = (basePoint g τ hτ ηS ηT hη).1)

include htrans in
/-- `coinducedFun` is injective when `Gal(Ks/K)` acts transitively on the geometric points of `T`
over `Spec Ks → Spec K → S`. -/
theorem coinducedFun_injective : Function.Injective (coinducedFun g τ hτ ηS ηT hη Λ G) := by
  intro v₁ v₂ h
  refine (bijective_stalkRestrict g Λ G (specAlgebraMap K Ks ≫ ηS)).1 (funext fun t ↦ ?_)
  obtain ⟨x, hx⟩ := htrans t
  have h1 := (coinducedFun_eq_of_comp g τ hτ ηS ηT hη Λ G t x hx v₁).symm.trans
    ((congrFun h x).trans (coinducedFun_eq_of_comp g τ hτ ηS ηT hη Λ G t x hx v₂))
  exact (bijective_precompHom_apply Λ (x : Ks →+* Ks) hx G.obj).1
    ((bijective_precompHom_apply Λ (τ.symm : Ks →+* Ls) (specMap_symm_comp_basePoint τ ηT)
      G.obj).1 h1)

include htrans in
/-- Every function `Gal(Ks/K) → G_{t₀'}` satisfying the coinduction condition is a value of
`coinducedFun`, when `Gal(Ks/K)` acts transitively on the geometric points of `T` over
`Spec Ks → Spec K → S` and `Spec L → T` is a monomorphism. -/
theorem coinducedFun_surjective [Mono ηT]
    (f : (Ks ≃ₐ[K] Ks) → ToType ((pointSmallEtale (specAlgebraMap L Ls ≫ ηT)).presheafFiber.obj
      G.obj))
    (hf : ∀ (σ : Ls ≃ₐ[L] Ls) (x : Ks ≃ₐ[K] Ks), f (galoisTransportHom τ hτ σ * x) =
      (GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom _ (galoisOverHom_left_comp ηT σ))).app G.obj (f x)) :
    ∃ v, coinducedFun g τ hτ ηS ηT hη Λ G v = f := by
  choose xt hxt using htrans
  have hu : ∀ t : g.GeometricFiber (specAlgebraMap K Ks ≫ ηS),
      ∃ u : ToType ((pointSmallEtale t.1).sheafFiber.obj G),
        (GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj
          ((GrothendieckTopology.Point.Hom.presheafFiber (precompHom _ (hxt t))).app G.obj u) =
        f (xt t) := by
    intro t
    obtain ⟨w, hw⟩ := (bijective_precompHom_apply Λ (τ.symm : Ks →+* Ls)
      (specMap_symm_comp_basePoint τ ηT) G.obj).2 (f (xt t))
    obtain ⟨u, hu⟩ := (bijective_precompHom_apply Λ (xt t : Ks →+* Ks) (hxt t) G.obj).2 w
    exact ⟨u, (congrArg ((GrothendieckTopology.Point.Hom.presheafFiber
      (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj) hu).trans hw⟩
  choose u hu using hu
  obtain ⟨v, hv⟩ := (bijective_stalkRestrict g Λ G (specAlgebraMap K Ks ≫ ηS)).2 u
  refine ⟨v, funext fun x ↦ ?_⟩
  let tx : g.GeometricFiber (specAlgebraMap K Ks ≫ ηS) :=
    ⟨(galoisOverHom x⁻¹).left ≫ Spec.map (CommRingCat.ofHom (τ : Ls →+* Ks)) ≫
      specAlgebraMap L Ls ≫ ηT, by
      rw [Category.assoc, basePoint_comp g τ hτ ηS ηT hη]
      exact galoisOverHom_left_comp ηS x⁻¹⟩
  have hx : (galoisOverHom x).left ≫ tx.1 = (basePoint g τ hτ ηS ηT hη).1 := by
    change (galoisOverHom x).left ≫ (galoisOverHom x⁻¹).left ≫ _ = _
    rw [← Category.assoc, galoisOverHom_mul_left, mul_inv_cancel, galoisOverHom_one]
    exact Category.id_comp _
  obtain ⟨x', hx', e1⟩ : ∃ x' : Ks ≃ₐ[K] Ks,
      (galoisOverHom x').left ≫ tx.1 = (basePoint g τ hτ ηS ηT hη).1 ∧
        coinducedFun g τ hτ ηS ηT hη Λ G v x' = f x' :=
    ⟨xt tx, hxt tx, (coinducedFun_eq_of_comp g τ hτ ηS ηT hη Λ G tx (xt tx) (hxt tx) v).trans
      ((congrArg (fun z ↦ (GrothendieckTopology.Point.Hom.presheafFiber
          (precompHom _ (specMap_symm_comp_basePoint τ ηT))).app G.obj
          ((GrothendieckTopology.Point.Hom.presheafFiber (precompHom _ (hxt tx))).app G.obj z))
        (congrFun hv tx)).trans (hu tx))⟩
  have hk : (galoisOverHom (x * x'⁻¹)).left ≫ (basePoint g τ hτ ηS ηT hη).1 =
      (basePoint g τ hτ ηS ηT hη).1 := by
    rw [← galoisOverHom_mul_left, Category.assoc, ← hx', ← Category.assoc
      (galoisOverHom x'⁻¹).left, galoisOverHom_mul_left, inv_mul_cancel, galoisOverHom_one]
    exact (congrArg ((galoisOverHom x).left ≫ ·) (Category.id_comp _)).trans (hx.trans hx'.symm)
  obtain ⟨σ, hσ⟩ := exists_galoisTransportHom_eq τ hτ ηT (x * x'⁻¹) hk
  have hxx : x = galoisTransportHom τ hτ σ * x' := by
    rw [hσ, inv_mul_cancel_right]
  exact (congrArg (coinducedFun g τ hτ ηS ηT hη Λ G v) hxx).trans
    ((coinducedFun_galoisTransportHom_mul g τ hτ ηS ηT hη Λ G v σ x').trans
      ((congrArg ((GrothendieckTopology.Point.Hom.presheafFiber
        (precompHom _ (galoisOverHom_left_comp ηT σ))).app G.obj) e1).trans
        ((hf σ x').symm.trans (congrArg f hxx).symm)))

include htrans in
/-- `coinducedHom` is bijective when `Gal(Ks/K)` acts transitively on the geometric points of `T`
over `Spec Ks → Spec K → S` and `Spec L → T` is a monomorphism. -/
theorem coinducedHom_bijective [Mono ηT] :
    Function.Bijective (coinducedHom g τ hτ ηS ηT hη Λ G) := by
  set EF := galoisFiberIso Λ Ks ηS ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G)
  set EG := galoisFiberIso Λ Ls ηT G
  refine ⟨fun m₁ m₂ h ↦ ?_, fun f ↦ ?_⟩
  · have h1 : coinducedFun g τ hτ ηS ηT hη Λ G (EF.hom m₁) =
        coinducedFun g τ hτ ηS ηT hη Λ G (EF.hom m₂) := funext fun x ↦
      (Iso.inv_hom_id_apply EG _).symm.trans
        ((congrArg EG.hom (congrFun (congrArg Subtype.val h) x)).trans
          (Iso.inv_hom_id_apply EG _))
    have h2 := coinducedFun_injective g τ hτ ηS ηT hη Λ G htrans h1
    exact (Iso.hom_inv_id_apply EF _).symm.trans
      ((congrArg EF.inv h2).trans (Iso.hom_inv_id_apply EF _))
  · obtain ⟨f, hf⟩ := f
    have hf' : ∀ (σ : Ls ≃ₐ[L] Ls) (x : Ks ≃ₐ[K] Ks),
        EG.hom (f (galoisTransportHom τ hτ σ * x)) =
          (GrothendieckTopology.Point.Hom.presheafFiber
            (precompHom _ (galoisOverHom_left_comp ηT σ))).app G.obj (EG.hom (f x)) :=
      fun σ x ↦ (congrArg EG.hom (hf σ x)).trans
        (galoisFiberIso_hom_presheafFiberAct Λ Ls ηT G σ (f x))
    obtain ⟨p, hp⟩ := coinducedFun_surjective g τ hτ ηS ηT hη Λ G htrans
      (fun x ↦ EG.hom (f x)) hf'
    refine ⟨EF.inv p, Subtype.ext (funext fun x ↦ ?_)⟩
    refine (coinducedHom_apply g τ hτ ηS ηT hη Λ G (EF.inv p) x).trans ?_
    have hq := galoisFiberIso_hom_inv_apply Λ Ks ηS
      ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G) p
    have h1 : EG.inv (coinducedFun g τ hτ ηS ηT hη Λ G (EF.hom (EF.inv p)) x) =
        EG.inv (EG.hom (f x)) := by
      rw [hq, hp]
    exact h1.trans (Iso.hom_inv_id_apply EG (f x))

include htrans in
/-- **The Galois module of a finite étale direct image is coinduced** (general form). For a
finite étale `g : T ⟶ S`, points `ηS : Spec K ⟶ S` and `ηT : Spec L ⟶ T` compatible with
`K → L`, separably closed `Ks ⊇ K`, `Ls ⊇ L` and a ring isomorphism `τ : Ls ≅ Ks` over `K`, if
`Gal(Ks/K)` acts transitively on the geometric points of `T` over `Spec Ks → Spec K → S` and
`ηT` is a monomorphism, the Galois module of `ηS^* g_* G` at `Spec Ks → Spec K` is isomorphic to
the module coinduced from the Galois module of `ηT^* G` at `Spec Ls → Spec L` along
`galoisTransportHom τ hτ`. -/
theorem nonempty_iso_coinducedAction [Mono ηT] :
    Nonempty (((galoisPoint K Ks).sheafFiberAction (galoisPointAct K Ks)).obj
        ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
          ((Etale.upperStar (ModuleCat.{u + 1} Λ) ηS).obj
            ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G))) ≅
      coinducedAction (galoisTransportHom τ hτ)
        (((galoisPoint L Ls).sheafFiberAction (galoisPointAct L Ls)).obj
          ((sheafCompose _ (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1})).obj
            ((Etale.upperStar (ModuleCat.{u + 1} Λ) ηT).obj G)))) := by
  refine ⟨Action.mkIso (AddEquiv.ofBijective _
    (coinducedHom_bijective g τ hτ ηS ηT hη Λ G htrans)).toAddCommGrpIso fun σ ↦ ?_⟩
  refine AddCommGrpCat.ext fun m ↦ Subtype.ext (funext fun x ↦ ?_)
  exact congrArg (galoisFiberIso Λ Ls ηT G).inv
    ((congrArg (fun q ↦ coinducedFun g τ hτ ηS ηT hη Λ G q x)
      (galoisFiberIso_hom_presheafFiberAct Λ Ks ηS
        ((Etale.lowerStar (ModuleCat.{u + 1} Λ) g).obj G) σ m)).trans
      (coinducedFun_precompHom g τ hτ ηS ηT hη Λ G _ σ x))

end Core

end GenericModuleCoinduction

open GenericModuleCoinduction

section Main

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] (f : Y ⟶ X) [IsFinite f] (U : X.Opens)
  [Nonempty U] [Nonempty (f ⁻¹ᵁ U)] (hgen : f (genericPoint Y) = genericPoint X)

/-- **Transitivity on the generic geometric fibre.** Let `f : Y ⟶ X` be a finite morphism of
integral schemes mapping the generic point of `Y` to that of `X`, and `τ : K(Y)^sep ≅ K(X)^sep`
a ring isomorphism over `K(X)`. Every geometric point of `f⁻¹(U)` over the geometric generic
point `Spec K(X)^sep → U` is carried to the base point `Spec τ ≫ (Spec K(Y)^sep → f⁻¹(U))` by
`Spec x` for some `x ∈ Gal(K(X)^sep / K(X))`. -/
theorem exists_galoisOverHom_comp_eq_basePoint :
    letI := (f.functionFieldMap hgen).hom.toAlgebra
    ∀ (τ : SeparableClosure Y.functionField ≃+* SeparableClosure X.functionField)
      (hτ : ∀ a : X.functionField,
        τ (algebraMap Y.functionField (SeparableClosure Y.functionField)
            (algebraMap X.functionField Y.functionField a)) =
          algebraMap X.functionField (SeparableClosure X.functionField) a)
      (t : (f ∣_ U).GeometricFiber (Scheme.specAlgebraMap X.functionField
        (SeparableClosure X.functionField) ≫ curveGenericPoint X U)),
      ∃ x : Gal(SeparableClosure X.functionField/X.functionField),
        (galoisOverHom x).left ≫ t.1 =
          (basePoint (f ∣_ U) τ hτ (curveGenericPoint X U) (curveGenericPoint Y (f ⁻¹ᵁ U))
            (curveGenericPoint_comp_morphismRestrict f U hgen)).1 := by
  let := (f.functionFieldMap hgen).hom.toAlgebra
  intro τ hτ t
  obtain ⟨ψ, rfl⟩ := (algHomToGeometricFiber_bijective f U hgen
    (SeparableClosure X.functionField)).2 t
  let φ : Y.functionField →ₐ[X.functionField] SeparableClosure X.functionField :=
    { toRingHom := (τ : SeparableClosure Y.functionField →+* SeparableClosure X.functionField).comp
        (algebraMap Y.functionField (SeparableClosure Y.functionField))
      commutes' := hτ }
  let : Algebra Y.functionField (SeparableClosure X.functionField) := ψ.toRingHom.toAlgebra
  have : IsScalarTower X.functionField Y.functionField (SeparableClosure X.functionField) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ (ψ.commutes r).symm
  let x : Gal(SeparableClosure X.functionField/X.functionField) :=
    AlgEquiv.ofBijective (φ.liftNormal (SeparableClosure X.functionField))
      (AlgHom.normal_bijective _ _ _ _)
  refine ⟨x, ?_⟩
  have key : ((x : SeparableClosure X.functionField →+* SeparableClosure X.functionField)).comp
      ψ.toRingHom = (τ : SeparableClosure Y.functionField →+* SeparableClosure X.functionField).comp
        (algebraMap Y.functionField (SeparableClosure Y.functionField)) := by
    refine RingHom.ext fun l ↦ ?_
    exact φ.liftNormal_commutes (SeparableClosure X.functionField) l
  change Spec.map (CommRingCat.ofHom _) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫ _ = _
  rw [← Category.assoc, specMap_ofHom_comp, key, ← specMap_ofHom_comp, Category.assoc]
  rfl

/-- **The generic Galois module of a finite étale direct image is coinduced.** This gives
the generic rank comparison in the proof of Raynaud 1965, §4, Lemme 1, printed p. 134.
For a finite morphism `f : Y ⟶ X` of integral schemes, étale over a
nonempty open `U` with nonempty preimage and mapping the generic point of `Y` to that of `X`, a
ring isomorphism `τ : K(Y)^sep ≅ K(X)^sep` over `K(X)` and an étale sheaf `G` of `Λ`-modules on
`f⁻¹(U)`, the generic Galois module of `(f|_U)_* G` is coinduced from that of `G` along
`galoisTransportHom τ hτ`. -/
theorem torsionGenericModuleFiniteLowerStar_of_separableFiniteEtaleStalk :
    TorsionGenericModuleFiniteLowerStarStatement.{u} := by
  intro X Y _ _ f _ U _ _ _ hgen
  let := (f.functionFieldMap hgen).hom.toAlgebra
  intro τ hτ Λ _ G
  exact nonempty_iso_coinducedAction (f ∣_ U) τ hτ (curveGenericPoint X U)
    (curveGenericPoint Y (f ⁻¹ᵁ U)) (curveGenericPoint_comp_morphismRestrict f U hgen) Λ G
    (exists_galoisOverHom_comp_eq_basePoint f U hgen τ hτ)

end Main

end Langlands.Henniart.Laumon
