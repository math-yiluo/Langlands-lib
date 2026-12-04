import Langlands.Correspondence.Laumon.FourierFiniteGenericPoint
import Langlands.Correspondence.Laumon.NearbyCyclesGaloisCoherence
import Langlands.Correspondence.Laumon.TameFourierReferenceTriviality
import Langlands.Correspondence.Laumon.TraitSpecialization
import WeilConjectures.WeilObject.Sheaf.Stalk

/-!
# Trivial wild action on a generic-fibre complex trivialized over the tame closure

A geometric generic-fibre complex that becomes the unit over the tame closure has trivial
wild action on derived coefficient sections. The adjunction counit descends to the tame
closure because both of its objects come from the separably closed constants.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

private theorem exists_preimage_of_comp_full {A B C : Type*}
    [Category A] [Category B] [Category C] (F : A ⥤ B) (G : B ⥤ C) [(F ⋙ G).Full]
    {P Q : B} {U V : A} (eP : P ≅ F.obj U) (eQ : Q ≅ F.obj V) (w : G.obj P ⟶ G.obj Q) :
    ∃ v : P ⟶ Q, G.map v = w := by
  let a := G.mapIso eP
  let b := G.mapIso eQ
  let v := (F ⋙ G).preimage (a.inv ≫ w ≫ b.hom)
  have hv : G.map (F.map v) = a.inv ≫ w ≫ b.hom := (F ⋙ G).map_preimage _
  refine ⟨eP.hom ≫ F.map v ≫ eQ.inv, ?_⟩
  simp only [Functor.map_comp, hv, Category.assoc]
  change a.hom ≫ a.inv ≫ w ≫ b.hom ≫ b.inv = w
  simp

section Abstract

/-- A map `m = αa ≫ LQ v ≫ αb⁻¹` through a functor `LQ` fixed by an endofunctor `LG` (through
`γ : LQ ≅ LQ ⋙ LG`) is unchanged by transport along `LG`, given the two associativity
coherences of the comparison isomorphisms. -/
private theorem transport_map_eq_of_fixed_factor {C D M E : Type*} [Category C] [Category D]
    [Category M] [Category E] {LA : C ⥤ M} {LB : D ⥤ M} {LQ : M ⥤ E} {LG : E ⥤ E}
    {LP : C ⥤ E} {LR : D ⥤ E} (αa : LP ≅ LA ⋙ LQ) (αb : LR ≅ LB ⋙ LQ) (γ : LQ ≅ LQ ⋙ LG)
    (αp : LP ≅ LP ⋙ LG) (αr : LR ≅ LR ⋙ LG) {P : C} {Q : D} (v : LA.obj P ⟶ LB.obj Q)
    (h₁ : αa.hom.app P ≫ γ.hom.app (LA.obj P) = αp.hom.app P ≫ LG.map (αa.hom.app P))
    (h₃ : γ.hom.app (LB.obj Q) ≫ LG.map (αb.inv.app Q) ≫ αr.inv.app Q = αb.inv.app Q) :
    αp.hom.app P ≫ LG.map (αa.hom.app P ≫ LQ.map v ≫ αb.inv.app Q) ≫ αr.inv.app Q =
      αa.hom.app P ≫ LQ.map v ≫ αb.inv.app Q := by
  have h₂ := γ.hom.naturality v
  simp only [Functor.comp_map] at h₂
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₁, ← reassoc_of% h₂, h₃]

/-- Abstract form of the triviality of a transported action: the counit of `LP ⊣ G` at `LR D₀`
becomes `LQ v` for some `v`, by fullness of `LC ⋙ LQ`, because its source and target come
through `LC`; the transport along `LG` then fixes it, so its adjoint is the identity. -/
private theorem homEquiv_transport_eq_id {C D M N E : Type*} [Category C] [Category D]
    [Category M] [Category N] [Category E] {LP : C ⥤ E} {G : E ⥤ C} (adj : LP ⊣ G)
    {LA : C ⥤ M} {LB : D ⥤ M} {LQ : M ⥤ E} {LG : E ⥤ E} {LR : D ⥤ E} {LC : N ⥤ M}
    {LZ : C ⥤ N} [(LC ⋙ LQ).Full] (αa : LP ≅ LA ⋙ LQ) (αb : LR ≅ LB ⋙ LQ)
    (γ : LQ ≅ LQ ⋙ LG) (αp : LP ≅ LP ⋙ LG) (αr : LR ≅ LR ⋙ LG) (αc : LA ≅ LZ ⋙ LC)
    {D₀ : D} {I : N} (e : LB.obj D₀ ≅ LC.obj I)
    (h₁ : αa.hom.app (G.obj (LR.obj D₀)) ≫ γ.hom.app (LA.obj (G.obj (LR.obj D₀))) =
      αp.hom.app (G.obj (LR.obj D₀)) ≫ LG.map (αa.hom.app (G.obj (LR.obj D₀))))
    (h₃ : γ.hom.app (LB.obj D₀) ≫ LG.map (αb.inv.app D₀) ≫ αr.inv.app D₀ = αb.inv.app D₀) :
    adj.homEquiv _ _ (αp.hom.app (G.obj (LR.obj D₀)) ≫ LG.map (adj.counit.app (LR.obj D₀)) ≫
      αr.inv.app D₀) = 𝟙 _ :=
  (exists_preimage_of_comp_full LC LQ (αc.app (G.obj (LR.obj D₀))) e
    (αa.inv.app (G.obj (LR.obj D₀)) ≫ adj.counit.app (LR.obj D₀) ≫ αb.hom.app D₀)).elim
    fun v hv => by
      have hm : αa.hom.app (G.obj (LR.obj D₀)) ≫ LQ.map v ≫ αb.inv.app D₀ =
          adj.counit.app (LR.obj D₀) := by
        rw [hv]
        simp
      apply (adj.homEquiv _ _).symm.injective
      rw [Equiv.symm_apply_apply, adj.homEquiv_symm_id, ← hm]
      exact transport_map_eq_of_fixed_factor αa αb γ αp αr v h₁ h₃

end Abstract

section Derived

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "L[" a "]" => L((a)^*⟦Λ⟧)

private theorem isEquivalence_pullback_to_geometricPoint {X : Scheme.{u}}
    {E F : Type u} [Field E] [Field F] [IsSepClosed E] [IsSepClosed F]
    (e : X ≅ Spec (.of E)) (r : X ⟶ Spec (.of F)) :
    (L[r]).IsEquivalence := by
  let : (upperStarFromPointMod Λ X).IsEquivalence :=
    Functor.isEquivalence_of_iso (upperStarFromPointModComp Λ e.hom)
  let : (upperStarFromPointMod Λ (Spec (.of F)) ⋙ (r)^*⟦Λ⟧).IsEquivalence :=
    Functor.isEquivalence_of_iso (upperStarFromPointModComp Λ r).symm
  let : ((r)^*⟦Λ⟧).IsEquivalence :=
    Functor.isEquivalence_of_comp_left (upperStarFromPointMod Λ (Spec (.of F))) ((r)^*⟦Λ⟧)
  exact Functor.isEquivalence_of_iso (leftDerivedUpperStarIsoMapDerivedCategory Λ r).symm

/-- Let `g` be an endomorphism of `X` fixing a factor `q : X ⟶ Y` of `r = q ≫ b`, and let
`c : Y ⟶ A` be such that `L[c] ⋙ L[q]` is full. If `Lb^* D` is the unit, then the adjoint of the
transport along `g` of the counit at `Lr^* D` is the identity. -/
private theorem adjoint_transport_eq_id_of_unit_over_fixed_factor
    {X Y A Z : Scheme.{u}} {g : X ⟶ X} {q : X ⟶ Y} {b : Y ⟶ Z} {r : X ⟶ Z}
    (hg : g ≫ q = q) (hb : q ≫ b = r) (hr : g ≫ r = r) (c : Y ⟶ A)
    [(L[c] ⋙ L[q]).Full] (D : DΛ[Z]) (e : (L[b]).obj D ≅ 𝟙_ _) :
    (derivedUpperStarLowerStarAdjunction Λ (toSpecZ X)).homEquiv _ _
      ((leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ g)).hom.app
          ((R((toSpecZ X)_*⟦Λ⟧)).obj ((L[r]).obj D)) ≫
        (L[g]).map ((derivedUpperStarLowerStarAdjunction Λ (toSpecZ X)).counit.app
          ((L[r]).obj D)) ≫
        (leftDerivedUpperStarCompOfEq Λ hr).inv.app D) = 𝟙 _ :=
  homEquiv_transport_eq_id (derivedUpperStarLowerStarAdjunction Λ (toSpecZ X))
    (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ q)) (leftDerivedUpperStarCompOfEq Λ hb)
    (leftDerivedUpperStarCompOfEq Λ hg) (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ g))
    (leftDerivedUpperStarCompOfEq Λ hr) (leftDerivedUpperStarCompOfEq Λ (comp_toSpecZ c))
    (e ≪≫ (leftDerivedUpperStarUnitIso Λ c).symm)
    (leftDerivedUpperStarCompOfEq_hom_app_assoc Λ hg (comp_toSpecZ q) (comp_toSpecZ q)
      (comp_toSpecZ g) _)
    (leftDerivedUpperStarCompOfEq_inv_app_assoc Λ hg hb hb hr D)

end Derived

section End

variable (k : Type u) [Field k]

local notation "T" => endTameField k
local notation "Ω" => endGenericClosure k
local notation "X" => traitNearbyGeneric (endStrictRingHom k) (𝟙 (Spec (CommRingCat.of (endRing k))))

/-- The projection of the geometric generic fibre to the tame closure. -/
def traitGenericToTame : X ⟶ Spec (.of T) :=
  (finiteFourierTargetGenericFibreIso k).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap T Ω))

private theorem finiteFourierTargetGenericFibreIso_hom :
    (finiteFourierTargetGenericFibreIso k).hom = pullback.snd _ _ := rfl

/-- The geometric generic point is obtained from the generic point over the tame closure. -/
theorem traitGenericToTame_comp (e : FourierEnd) :
    traitGenericToTame k ≫ tameEndPoint k e = traitGeometricGenericPoint k := by
  rw [traitGenericToTame, Category.assoc, tameEndPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← IsScalarTower.algebraMap_eq, finiteFourierTargetGenericFibreIso_hom]
  rfl

private theorem traitGenericToTame_galois {σ : Gal(Ω/endField k)} (hσ : σ ∈ endWildInertia k) :
    traitNearbyGenericGalois (𝟙 (Spec (CommRingCat.of (endRing k)))) σ
      (strictRingGalois_comp_endStrictRingHom σ) ≫ traitGenericToTame k = traitGenericToTame k := by
  have hσT : σ.toRingHom.comp (algebraMap T Ω) = algebraMap T Ω :=
    RingHom.ext fun t => (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ t t.property
  have hsnd : traitNearbyGenericGalois (𝟙 (Spec (CommRingCat.of (endRing k)))) σ
      (strictRingGalois_comp_endStrictRingHom σ) ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) :=
    pullback.lift_snd _ _ _
  rw [traitGenericToTame, finiteFourierTargetGenericFibreIso_hom, reassoc_of% hsnd,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, hσT]

variable [Fintype k] (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The map from the tame closure to the algebraic constants. -/
def tameEndConstantsPoint : Spec (.of T) ⟶ Spec (.of (AlgebraicClosure k)) :=
  Spec.map (CommRingCat.ofHom (tameEndAlgebraicConstants k))

/-- Trivialization over the tame closure makes the wild action on derived sections of the
geometric generic fibre the identity. -/
theorem traitGenericFibreAction_eq_id_of_tameUnit (e : FourierEnd)
    (D : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (puncturedEnd k e)) Ab)
      (condensedRingObj Λ (puncturedEnd k e))))
    (hD : (L((tameEndPoint k e)^*⟦Λ⟧)).obj D ≅ 𝟙_ _)
    {σ : Gal(Ω/endField k)} (hσ : σ ∈ endWildInertia k) :
    traitGenericFibreAction Λ D σ = 𝟙 _ := by
  have : IsSepClosed Ω := IsSepClosure.sep_closed (endField k)
  have : (L((traitGenericToTame k ≫ tameEndConstantsPoint k)^*⟦Λ⟧)).IsEquivalence :=
    isEquivalence_pullback_to_geometricPoint Λ (finiteFourierTargetGenericFibreIso k) _
  have : (L((tameEndConstantsPoint k)^*⟦Λ⟧) ⋙ L((traitGenericToTame k)^*⟦Λ⟧)).IsEquivalence :=
    Functor.isEquivalence_of_iso (leftDerivedUpperStarComp Λ _ _)
  have h := adjoint_transport_eq_id_of_unit_over_fixed_factor Λ (traitGenericToTame_galois k hσ)
    (traitGenericToTame_comp k e) (traitNearbyGenericGalois_geometricGenericPoint σ)
    (tameEndConstantsPoint k) D hD
  rw [traitGenericFibreAction, h, CategoryTheory.Functor.map_id]

end End

end Langlands.Henniart.Laumon
