import Langlands.Correspondence.Laumon.NearbyGenericFibre

/-!
# The generic-fibre comparison and the Galois actions

The module proves the third part of `NearbyGenericFibreComparisonStatement`
(`nearbyGenericFibreComparison_action`): for `σ` preserving `ι` and a lift `τ` of `σ` to `Ω_a`,
the generic-fibre comparison at `B^nr = strictChartPullback Λ ι f B` intertwines
`nearbyCyclesAction Λ f B σ hσ` with `algebraicNearbyCyclesAction Λ f B σ hσ τ hτ`.

The automorphism of the geometric generic fibre over `Ω_a` lies over the one over `Ω_s`
(`algebraicNearbyGenericGalois_comp`). So the square of morphisms of models formed by
`algebraicTraitNearbyModelGalois`, `algebraicGenericFibreHom` (twice) and
`traitNearbyModelGalois` commutes, and the weil-conjectures square law
`NearbyCyclesModel.Hom.pullbackExchange_square` relates the four pullback exchanges. The pullback
comparisons of the squares with identity sides are given by the identifications
`L(𝟙)^* ≅ 𝟭` (`pullbackSquareComparison_hom_app_id_right`). The diagram chase
`genericFibreComparison_action_aux`, in arbitrary categories, turns the square law into the
stated equation.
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

/-- The abstract form of the compatibility of the generic-fibre comparison with the actions. -/
theorem genericFibreComparison_action_aux {DT DS : Type*} [Category DT] [Category DS]
    {Ψs Ψa : DT ⥤ DS} {Ls L1s : DS ⥤ DS} {Lx L1 : DT ⥤ DT}
    {Eg : Ψs ⋙ L1s ⟶ L1 ⋙ Ψa} {Ea : Ψa ⋙ Ls ⟶ Lx ⋙ Ψa} {Es : Ψs ⋙ Ls ⟶ Lx ⋙ Ψs}
    {Is : L1s ≅ 𝟭 DS} {I : L1 ≅ 𝟭 DT} {ps : Ls ⋙ L1s ≅ L1s ⋙ Ls} {pb : Lx ⋙ L1 ≅ L1 ⋙ Lx}
    {P : DT}
    (hsq : ps.hom.app (Ψs.obj P) ≫ Ls.map (Eg.app P) ≫ Ea.app (L1.obj P) =
      L1s.map (Es.app P) ≫ Eg.app (Lx.obj P) ≫ Ψa.map (pb.hom.app P))
    (hps : ps.hom.app (Ψs.obj P) =
      Is.hom.app (Ls.obj (Ψs.obj P)) ≫ Ls.map (Is.inv.app (Ψs.obj P)))
    (hpb : pb.hom.app P = I.hom.app (Lx.obj P) ≫ Lx.map (I.inv.app P))
    (c : Lx.obj P ⟶ P)
    (C : Ψs.obj P ⟶ Ψa.obj P)
    (hC : C = Is.inv.app (Ψs.obj P) ≫ Eg.app P ≫ Ψa.map (I.hom.app P))
    (aA : Ls.obj (Ψa.obj P) ⟶ Ψa.obj P) (hA : aA = Ea.app P ≫ Ψa.map c)
    (aS : Ls.obj (Ψs.obj P) ⟶ Ψs.obj P) (hS : aS = Es.app P ≫ Ψs.map c) :
    Ls.map C ≫ aA = aS ≫ C := by
  subst hC hA hS
  have e1 : Ls.map (Is.inv.app (Ψs.obj P)) ≫ ps.inv.app (Ψs.obj P) =
      Is.inv.app (Ls.obj (Ψs.obj P)) := by
    rw [← cancel_mono (ps.hom.app _), Category.assoc, Iso.inv_hom_id_app, hps,
      Iso.inv_hom_id_app_assoc]
    simp
  have e2 : Ls.map (Eg.app P) ≫ Ea.app (L1.obj P) = ps.inv.app (Ψs.obj P) ≫
      L1s.map (Es.app P) ≫ Eg.app (Lx.obj P) ≫ Ψa.map (pb.hom.app P) := by
    rw [← hsq, Iso.inv_hom_id_app_assoc]
  have e3 : pb.hom.app P ≫ Lx.map (I.hom.app P) = I.hom.app (Lx.obj P) := by
    rw [hpb, Category.assoc, ← Lx.map_comp, Iso.inv_hom_id_app]
    simp
  have e4 := Ea.naturality (I.hom.app P)
  have e5 := Is.inv.naturality (Es.app P)
  have e6 := Is.inv.naturality (Ψs.map c)
  have e7 := Eg.naturality c
  have e8 := I.hom.naturality c
  simp only [Functor.comp_map, Functor.id_map, Functor.id_obj, Functor.comp_obj] at e4 e5 e6 e7 e8
  calc Ls.map (Is.inv.app (Ψs.obj P) ≫ Eg.app P ≫ Ψa.map (I.hom.app P)) ≫ Ea.app P ≫ Ψa.map c
      = Ls.map (Is.inv.app (Ψs.obj P)) ≫ (Ls.map (Eg.app P) ≫ Ea.app (L1.obj P)) ≫
          Ψa.map (Lx.map (I.hom.app P)) ≫ Ψa.map c := by
        simp only [Functor.map_comp, Category.assoc, reassoc_of% e4]
    _ = Is.inv.app (Ls.obj (Ψs.obj P)) ≫ L1s.map (Es.app P) ≫ Eg.app (Lx.obj P) ≫
          Ψa.map (I.hom.app (Lx.obj P)) ≫ Ψa.map c := by
        rw [e2, ← e3]
        simp only [Functor.map_comp, Category.assoc, reassoc_of% e1]
    _ = (Es.app P ≫ Ψs.map c) ≫ Is.inv.app (Ψs.obj P) ≫ Eg.app P ≫ Ψa.map (I.hom.app P) := by
        rw [← Functor.map_comp, ← e8, Functor.map_comp]
        simp only [Category.assoc]
        rw [reassoc_of% e6, reassoc_of% e5, reassoc_of% e7]

end Abstract

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The automorphism of the geometric generic fibre over `Ω_a` lies over the automorphism of the
geometric generic fibre over `Ω_s`. -/
theorem algebraicNearbyGenericGalois_comp (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom) :
    algebraicNearbyGenericGalois f σ hσ τ hτ ≫ algebraicGenericFibreMap ι f =
      algebraicGenericFibreMap ι f ≫ traitNearbyGenericGalois f σ hσ := by
  apply pullback.hom_ext
  · rw [Category.assoc, algebraicGenericFibreMap_fst, Category.assoc, traitNearbyGenericGalois,
      pullback.lift_fst, algebraicGenericFibreMap_fst_assoc, algebraicNearbyGenericGalois,
      pullback.lift_fst]
  · have hA : algebraicGenericFibreMap ι f ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ genericClosureInclusion k := pullback.lift_snd _ _ _
    have hB : algebraicNearbyGenericGalois f σ hσ τ hτ ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom τ) := pullback.lift_snd _ _ _
    have hC : traitNearbyGenericGalois f σ hσ ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := pullback.lift_snd _ _ _
    rw [Category.assoc, hA, reassoc_of% hB, Category.assoc, hC, reassoc_of% hA]
    congr 1
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hτ]

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The generic-fibre comparison intertwines the actions of `σ` on `Ψ_s(B^nr)` and of
`(σ, τ)` on `Ψ_a(B^nr)`. -/
theorem nearbyGenericFibreComparison_action
    (B : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
      (condensedRingObj Λ X)))
    (σ : Gal(endGenericClosure k/endField k)) (hσ : (strictRingGalois σ).comp ι = ι)
    (τ : algebraicGenericClosure k →+* algebraicGenericClosure k)
    (hτ : τ.comp (algebraMap (endGenericClosure k) (algebraicGenericClosure k)) =
      (algebraMap (endGenericClosure k) (algebraicGenericClosure k)).comp σ.toRingHom) :
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).map
        (nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B)) ≫
      algebraicNearbyCyclesAction Λ f B σ hσ τ hτ =
    nearbyCyclesAction Λ f B σ hσ ≫
      nearbyGenericFibreComparison Λ ι f (strictChartPullback Λ ι f B) := by
  have htot : (algebraicTraitNearbyModelGalois f σ hσ τ hτ).total ≫
      (algebraicGenericFibreHom ι f).total =
      (algebraicGenericFibreHom ι f).total ≫ (traitNearbyModelGalois f σ hσ).total :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have hgen : (algebraicTraitNearbyModelGalois f σ hσ τ hτ).generic ≫
      (algebraicGenericFibreHom ι f).generic =
      (algebraicGenericFibreHom ι f).generic ≫ (traitNearbyModelGalois f σ hσ).generic :=
    algebraicNearbyGenericGalois_comp f σ hσ τ hτ
  have hb : strictChartGalois f σ hσ ≫ 𝟙 _ = 𝟙 _ ≫ strictChartGalois f σ hσ :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  have hs : strictChartSpecialGalois f σ hσ ≫ 𝟙 _ = 𝟙 _ ≫ strictChartSpecialGalois f σ hσ :=
    (Category.comp_id _).trans (Category.id_comp _).symm
  exact genericFibreComparison_action_aux
    (NearbyCyclesModel.Hom.pullbackExchange_square Λ (algebraicTraitNearbyModelGalois f σ hσ τ hτ)
      (algebraicGenericFibreHom ι f) (algebraicGenericFibreHom ι f) (traitNearbyModelGalois f σ hσ)
      htot hgen hb hs (strictChartPullback Λ ι f B))
    (pullbackSquareComparison_hom_app_id_right Λ (strictChartSpecialGalois f σ hσ) ⟨hs⟩ _)
    (pullbackSquareComparison_hom_app_id_right Λ (strictChartGalois f σ hσ) ⟨hb⟩ _)
    _ _ rfl _ rfl _ rfl

end Langlands.Henniart.Laumon
