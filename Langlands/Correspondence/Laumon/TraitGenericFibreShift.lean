import Langlands.Correspondence.Laumon.ChartVanishingShiftProof
import Langlands.Correspondence.Laumon.LocalFourierStalkEquivariance
import Langlands.Correspondence.Laumon.PointStalkActionTransfer
import Langlands.Correspondence.Laumon.TraitGenericFibreNaturality
import Langlands.Tactic.ApplySyntactic
import Langlands.Tactic.ApplyUnchecked

/-! # Naturality and shift of the geometric generic fibre action

The Galois action `traitGenericFibreAction` on the derived sections of the geometric generic
fibre of the origin trait commutes with the maps induced by morphisms of complexes
(`traitGenericFibreAction_naturality`) and with shifts (`traitGenericFibreShiftIso_hom_comm`),
hence also with the induced identification of cohomology in shifted degrees
(`traitGenericFibreCohomologyShiftIso_hom_comm`). -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Functor AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

/- The instance choices below make the terms elaborated in this file use the same instances
for sheafification, Grothendieck abelian structure, derived categories, monoidal structures on
sheaves and the ring structure of `condensedRingObj` as the types of the derived pullback,
pushforward and section functors that they are compared with. -/
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.compactInternalDerivedCategory
  AlgebraicGeometry.ProEtale.ModuleObjectRingedComparison.coefficientMonoid
attribute [local instance 200000] CategoryTheory.GrothendieckTopology.hasSheafify_proEtTopology
  CategoryTheory.Mod.instIsGrothendieckAbelian_weilConjectures
  CategoryTheory.GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
attribute [local instance 300000] AlgebraicGeometry.ProEtale.sheafMonoidalCategory
attribute [-instance] WeilConjectures.SixFunctors.integralModel_coefficientMonObj

namespace Langlands.Henniart.Laumon

set_option maxHeartbeats 400000

variable {k : Type u} [Field k]
  (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "η₀" => puncturedEnd k FourierEnd.zero
local notation "X" => traitNearbyGeneric (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero))
local notation "p" => traitGeometricGenericPoint k
local notation "π" => toSpecZ (traitNearbyGeneric (endStrictRingHom k) (𝟙 (endTrait k FourierEnd.zero)))
local notation "P" => L((traitGeometricGenericPoint k)^*⟦Λ⟧)
local notation "Rπ" => R((π)_*⟦Λ⟧)
set_option quotPrecheck false in
local notation "Sections" => (condensedRingCoefficientSections Λ specZ).rightDerivedFunctor
set_option hygiene false in
local notation "H" => DerivedCategory.homologyFunctor (ModuleCat.{u + 1} (MonObj.Γ Λ))

private theorem genericTransport_naturality
    (g : X ⟶ X) (hg : g ≫ p = p) {D D' : DΛ[Λ, η₀]} (e : D ⟶ D') :
    (leftDerivedUpperStarCompOfEq Λ hg).inv.app D ≫ (P).map e =
      L((g)^*⟦Λ⟧).map ((P).map e) ≫ (leftDerivedUpperStarCompOfEq Λ hg).inv.app D' :=
  ((leftDerivedUpperStarCompOfEq Λ hg).inv.naturality e).symm

/-- The maps on the geometric generic fibre intertwine the Galois action on its
coefficient complex. -/
theorem traitGenericFibreAction_naturality {D D' : DΛ[Λ, η₀]} (e : D ⟶ D')
    (σ : Gal(endGenericClosure k/endField k)) :
    traitGenericFibreAction Λ D σ ≫ (traitGenericFibreFunctor Λ).map e =
      (traitGenericFibreFunctor Λ).map e ≫ traitGenericFibreAction Λ D' σ := by
  let g := traitNearbyGenericGalois (𝟙 (endTrait k FourierEnd.zero)) σ
    (strictRingGalois_comp_endStrictRingHom σ)
  let hg := traitNearbyGenericGalois_geometricGenericPoint σ
  let t := (leftDerivedUpperStarCompOfEq Λ hg).inv
  have w := genericTransport_naturality Λ g hg e
  have h := adjointSemilinearEndo_naturality (derivedUpperStarLowerStarAdjunction Λ π)
    L((g)^*⟦Λ⟧) (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ g)).hom
    ((P).map e) (t.app D) (t.app D') w
  have h' := functor_map_comm_of_comm (Sections) h
  apply_unchecked id with [] using [h']

/-- Pullback to the geometric generic fibre and derived coefficient sections
commute with shifts. -/
def traitGenericFibreShiftIso (a : ℤ) :
    shiftFunctor DΛ[Λ, η₀] a ⋙ traitGenericFibreFunctor Λ ≅
      traitGenericFibreFunctor Λ ⋙ shiftFunctor _ a :=
  ((P) ⋙ (Rπ) ⋙ (Sections)).commShiftIso a

private theorem genericTransport_shift
    (g : X ⟶ X) (hg : g ≫ p = p) (D : DΛ[Λ, η₀]) (a : ℤ) :
    (leftDerivedUpperStarCompOfEq Λ hg).inv.app (D⟦a⟧) ≫ ((P).commShiftIso a).hom.app D =
      L((g)^*⟦Λ⟧).map (((P).commShiftIso a).hom.app D) ≫
        (L((g)^*⟦Λ⟧).commShiftIso a).hom.app ((P).obj D) ≫
        ((leftDerivedUpperStarCompOfEq Λ hg).inv.app D) ⟦a⟧' := by
  have := commShift_leftDerivedUpperStarCompOfEq_inv Λ hg
  have h := NatTrans.shift_app_comm (leftDerivedUpperStarCompOfEq Λ hg).inv a D
  have e := Functor.commShiftIso_comp_hom_app (P) L((g)^*⟦Λ⟧) a D
  exact h.symm.trans ((congrArg (fun x => x ≫
    ((leftDerivedUpperStarCompOfEq Λ hg).inv.app D) ⟦a⟧') e).trans (Category.assoc _ _ _))

/-- For an adjunction `G ⊣ R`, a further functor `Q` before it and `Γ` after it, all compatible
with the shifts, the endomorphisms adjoint to `G R Q D ⟶ E G R Q D ⟶ E Q D ⟶ Q D` are
intertwined by the shift comparison of `Q ⋙ R ⋙ Γ` whenever the maps `E Q D ⟶ Q D` are. -/
private theorem adjointSemilinearEndo_shift_comp {𝒞 𝒵 𝒜 𝒲 : Type*} [Category 𝒞] [Category 𝒵]
    [Category 𝒜] [Category 𝒲] [HasShift 𝒞 ℤ] [HasShift 𝒵 ℤ] [HasShift 𝒜 ℤ] [HasShift 𝒲 ℤ]
    {G : 𝒵 ⥤ 𝒜} {R : 𝒜 ⥤ 𝒵} (adj : G ⊣ R) [G.CommShift ℤ] [R.CommShift ℤ] [adj.CommShift ℤ]
    (E : 𝒜 ⥤ 𝒜) [E.CommShift ℤ] (c : G ⟶ G ⋙ E) [NatTrans.CommShift c ℤ]
    (Q : 𝒞 ⥤ 𝒜) [Q.CommShift ℤ] (Γ : 𝒵 ⥤ 𝒲) [Γ.CommShift ℤ] (D : 𝒞) (n : ℤ)
    (a : E.obj (Q.obj D) ⟶ Q.obj D) (a' : E.obj (Q.obj (D⟦n⟧)) ⟶ Q.obj (D⟦n⟧))
    (h : a' ≫ (Q.commShiftIso n).hom.app D =
      E.map ((Q.commShiftIso n).hom.app D) ≫ (E.commShiftIso n).hom.app (Q.obj D) ≫ a⟦n⟧') :
    Γ.map (adj.homEquiv _ _ (c.app (R.obj (Q.obj (D⟦n⟧))) ≫
        E.map (adj.counit.app (Q.obj (D⟦n⟧))) ≫ a')) ≫
        ((Q ⋙ R ⋙ Γ).commShiftIso n).hom.app D =
      ((Q ⋙ R ⋙ Γ).commShiftIso n).hom.app D ≫
        (Γ.map (adj.homEquiv _ _ (c.app (R.obj (Q.obj D)) ≫
          E.map (adj.counit.app (Q.obj D)) ≫ a))) ⟦n⟧' := by
  have h' := adjointSemilinearEndo_shift_of_comp adj E c Γ n ((Q.commShiftIso n).hom.app D) a a' h
  rw [Functor.commShiftIso_comp_hom_app, Functor.commShiftIso_comp_hom_app]
  simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at h' ⊢
  exact h'

/-- `adjointSemilinearEndo_shift_comp` for an isomorphism `φ` equal to the shift comparison
of `Q ⋙ R ⋙ Γ`. -/
private theorem adjointSemilinearEndo_shift_comp_of_eq {𝒞 𝒵 𝒜 𝒲 : Type*} [Category 𝒞]
    [Category 𝒵] [Category 𝒜] [Category 𝒲] [HasShift 𝒞 ℤ] [HasShift 𝒵 ℤ] [HasShift 𝒜 ℤ]
    [HasShift 𝒲 ℤ] {G : 𝒵 ⥤ 𝒜} {R : 𝒜 ⥤ 𝒵} (adj : G ⊣ R) [G.CommShift ℤ] [R.CommShift ℤ]
    [adj.CommShift ℤ] (E : 𝒜 ⥤ 𝒜) [E.CommShift ℤ] (c : G ⟶ G ⋙ E) [NatTrans.CommShift c ℤ]
    (Q : 𝒞 ⥤ 𝒜) [Q.CommShift ℤ] (Γ : 𝒵 ⥤ 𝒲) [Γ.CommShift ℤ] (D : 𝒞) (n : ℤ)
    (φ : shiftFunctor 𝒞 n ⋙ Q ⋙ R ⋙ Γ ≅ (Q ⋙ R ⋙ Γ) ⋙ shiftFunctor 𝒲 n)
    (hφ : φ = (Q ⋙ R ⋙ Γ).commShiftIso n)
    (a : E.obj (Q.obj D) ⟶ Q.obj D) (a' : E.obj (Q.obj (D⟦n⟧)) ⟶ Q.obj (D⟦n⟧))
    (h : a' ≫ (Q.commShiftIso n).hom.app D =
      E.map ((Q.commShiftIso n).hom.app D) ≫ (E.commShiftIso n).hom.app (Q.obj D) ≫ a⟦n⟧') :
    Γ.map (adj.homEquiv _ _ (c.app (R.obj (Q.obj (D⟦n⟧))) ≫
        E.map (adj.counit.app (Q.obj (D⟦n⟧))) ≫ a')) ≫ (φ.app D).hom =
      (φ.app D).hom ≫ (Γ.map (adj.homEquiv _ _ (c.app (R.obj (Q.obj D)) ≫
          E.map (adj.counit.app (Q.obj D)) ≫ a))) ⟦n⟧' := by
  subst hφ
  exact adjointSemilinearEndo_shift_comp adj E c Q Γ D n a a' h

local notation "γ[" σ "]" => traitNearbyGenericGalois (𝟙 (endTrait k FourierEnd.zero)) σ
  (strictRingGalois_comp_endStrictRingHom σ)

/-- The defining formula of the Galois action on the geometric generic fibre. -/
private theorem traitGenericFibreAction_eq (D : DΛ[Λ, η₀])
    (σ : Gal(endGenericClosure k/endField k)) :
    traitGenericFibreAction Λ D σ = (Sections).map
      ((derivedUpperStarLowerStarAdjunction Λ π).homEquiv _ _
        ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ γ[σ])).hom.app ((Rπ).obj ((P).obj D)) ≫
          L((γ[σ])^*⟦Λ⟧).map ((derivedUpperStarLowerStarAdjunction Λ π).counit.app ((P).obj D)) ≫
          (leftDerivedUpperStarCompOfEq Λ (traitNearbyGenericGalois_geometricGenericPoint σ)).inv.app
            D)) := by
  apply_unchecked id with [] using [Eq.refl (traitGenericFibreAction Λ D σ)]

private theorem traitGenericFibreShiftIso_eq (a : ℤ) :
    traitGenericFibreShiftIso Λ a = ((P) ⋙ (Rπ) ⋙ (Sections)).commShiftIso a := rfl

local notation "adjπ" => derivedUpperStarLowerStarAdjunction Λ π
local notation "tσ[" σ "]" =>
  leftDerivedUpperStarCompOfEq Λ (traitNearbyGenericGalois_geometricGenericPoint σ)
local notation "cσ[" σ "]" => leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ γ[σ])

set_option maxHeartbeats 200000 in
private theorem traitGenericFibreShiftIso_hom_comm_aux (D : DΛ[Λ, η₀]) (a : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) :
    (Sections).map ((adjπ).homEquiv _ _ ((cσ[σ]).hom.app ((Rπ).obj ((P).obj (D⟦a⟧))) ≫
          L((γ[σ])^*⟦Λ⟧).map ((adjπ).counit.app ((P).obj (D⟦a⟧))) ≫
          (tσ[σ]).inv.app (D⟦a⟧))) ≫ ((traitGenericFibreShiftIso Λ a).app D).hom =
      ((traitGenericFibreShiftIso Λ a).app D).hom ≫
        ((Sections).map ((adjπ).homEquiv _ _ ((cσ[σ]).hom.app ((Rπ).obj ((P).obj D)) ≫
          L((γ[σ])^*⟦Λ⟧).map ((adjπ).counit.app ((P).obj D)) ≫ (tσ[σ]).inv.app D))) ⟦a⟧' := by
  apply_syntactic_congr adjointSemilinearEndo_shift_comp_of_eq
    (derivedUpperStarLowerStarAdjunction Λ π) L((γ[σ])^*⟦Λ⟧)
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ γ[σ])).hom (P) (Sections) D a
    (traitGenericFibreShiftIso Λ a) (traitGenericFibreShiftIso_eq Λ a)
    ((leftDerivedUpperStarCompOfEq Λ (traitNearbyGenericGalois_geometricGenericPoint σ)).inv.app D)
    ((leftDerivedUpperStarCompOfEq Λ
      (traitNearbyGenericGalois_geometricGenericPoint σ)).inv.app (D⟦a⟧))
    (genericTransport_shift Λ γ[σ] (traitNearbyGenericGalois_geometricGenericPoint σ) D a)

set_option maxHeartbeats 200000 in
/-- The shift comparison commutes with the Galois action on the geometric generic fibre. -/
theorem traitGenericFibreShiftIso_hom_comm (D : DΛ[Λ, η₀]) (a : ℤ)
    (σ : Gal(endGenericClosure k/endField k)) :
    traitGenericFibreAction Λ (D⟦a⟧) σ ≫ ((traitGenericFibreShiftIso Λ a).app D).hom =
      ((traitGenericFibreShiftIso Λ a).app D).hom ≫ (traitGenericFibreAction Λ D σ) ⟦a⟧' := by
  refine (congrArg (fun (x : traitGenericFibreComplex Λ (D⟦a⟧) ⟶
    traitGenericFibreComplex Λ (D⟦a⟧)) => x ≫ ((traitGenericFibreShiftIso Λ a).app D).hom)
      (traitGenericFibreAction_eq Λ (D⟦a⟧) σ)).trans ?_
  refine Eq.trans ?_ (congrArg (fun (x : traitGenericFibreComplex Λ D ⟶
    traitGenericFibreComplex Λ D) => ((traitGenericFibreShiftIso Λ a).app D).hom ≫ x⟦a⟧')
      (traitGenericFibreAction_eq Λ D σ)).symm
  exact traitGenericFibreShiftIso_hom_comm_aux Λ D a σ


/-- Degree `n` of the geometric generic fibre of `D[a]` is naturally identified
with degree `a + n` of the geometric generic fibre of `D`. -/
def traitGenericFibreCohomologyShiftIso (a n n' : ℤ) (hn : a + n = n') :
    shiftFunctor DΛ[Λ, η₀] a ⋙ traitGenericFibreFunctor Λ ⋙ H n ≅
      traitGenericFibreFunctor Λ ⋙ H n' :=
  isoWhiskerRight (traitGenericFibreShiftIso Λ a) (H n) ≪≫
    isoWhiskerLeft (traitGenericFibreFunctor Λ) ((H 0).shiftIso a n n' hn)

private theorem cohomologyShiftIso_hom_comm {C D W : Type*} [Category C] [Category D] [Category W]
    {F G : C ⥤ D} {J : D ⥤ D} {K K' : D ⥤ W} (e : F ≅ G ⋙ J) (f : J ⋙ K ≅ K')
    (B : C) {x : F.obj B ⟶ F.obj B} {y : G.obj B ⟶ G.obj B}
    (h : x ≫ (e.app B).hom = (e.app B).hom ≫ J.map y) :
    K.map x ≫ ((isoWhiskerRight e K ≪≫ isoWhiskerLeft G f).app B).hom =
      ((isoWhiskerRight e K ≪≫ isoWhiskerLeft G f).app B).hom ≫ K'.map y := by
  change K.map x ≫ (K.map (e.app B).hom ≫ f.hom.app (G.obj B)) =
    (K.map (e.app B).hom ≫ f.hom.app (G.obj B)) ≫ K'.map y
  have hf := f.hom.naturality y
  rw [Functor.comp_map] at hf
  rw [← K.map_comp_assoc, h, K.map_comp_assoc, hf, Category.assoc]

/-- The shift comparison on the cohomology of the geometric generic fibre
intertwines the Galois actions. -/
theorem traitGenericFibreCohomologyShiftIso_hom_comm (D : DΛ[Λ, η₀]) (a n n' : ℤ)
    (hn : a + n = n') (σ : Gal(endGenericClosure k/endField k)) :
    (H n).map (traitGenericFibreAction Λ (D⟦a⟧) σ) ≫
        ((traitGenericFibreCohomologyShiftIso Λ a n n' hn).app D).hom =
      ((traitGenericFibreCohomologyShiftIso Λ a n n' hn).app D).hom ≫
        (H n').map (traitGenericFibreAction Λ D σ) := by
  have he := traitGenericFibreShiftIso_hom_comm Λ D a σ
  apply_unchecked cohomologyShiftIso_hom_comm with [e := traitGenericFibreShiftIso (k := k) Λ a,
    f := (H 0).shiftIso a n n' hn, B := D] using [he]

end Langlands.Henniart.Laumon
