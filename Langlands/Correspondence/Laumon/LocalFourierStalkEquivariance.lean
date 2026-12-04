import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.PointStalkGalois
import Langlands.Correspondence.Laumon.WildLevelComparison
import Langlands.Tactic.ExactModProofs

/-!
# Inertia equivariance of local Fourier stalk maps

For `σ` in the inertia group, the action of `σ` on the stalk at the lift of a rational point is
the stalk of the endomorphism `C ≅ L(𝟙)^* C = L(s_σ)^* C ⟶ C`
(`rationalPointStalkAction_eq_of_mem_inertia`). A morphism intertwining two such endomorphisms
therefore intertwines the actions on the stalk complexes and on their cohomology. For the maps
`Φ(g)` of a compatible system of vanishing-cycles maps this is the naturality of the action
(`VanishingCyclesMaps.IsEquivariant`), so the maps of local Fourier stalks commute with the
inertia and wild inertia actions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- A functor carries a morphism intertwining two endomorphisms to a morphism intertwining their
images. -/
theorem functor_map_comm_of_comm {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y : C} {a : X ⟶ X} {b : Y ⟶ Y} {m : X ⟶ Y} (h : a ≫ m = m ≫ b) :
    F.map a ≫ F.map m = F.map m ≫ F.map b := by
  rw [← F.map_comp, h, F.map_comp]

/-- A morphism intertwining two endomorphisms intertwines any endomorphisms equal to them. -/
theorem comm_of_eq_of_comm {D : Type*} [Category D] {X Y : D} {α a : X ⟶ X} {β b : Y ⟶ Y}
    {m : X ⟶ Y} (hα : α = a) (hβ : β = b) (h : a ≫ m = m ≫ b) : α ≫ m = m ≫ β := by
  subst hα hβ
  exact h

/-- A morphism equal to one intertwining two endomorphisms intertwines them. -/
theorem comm_of_comm_of_eq {D : Type*} [Category D] {X Y : D} {a : X ⟶ X} {b : Y ⟶ Y}
    {m m' : X ⟶ Y} (hm : m = m') (h : a ≫ m = m ≫ b) : a ≫ m' = m' ≫ b := by
  subst hm
  exact h

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- If `s = 𝟙`, a morphism `m` with `L(s)^* m ≫ b = a ≫ m` intertwines the endomorphisms
`D ≅ L(𝟙)^* D = L(s)^* D ⟶ D` given by `a` and `b`. -/
theorem leftDerivedUpperStarId_comp_eqToHom_comm {Y : Scheme.{u}} {s : Y ⟶ Y} (es : s = 𝟙 Y)
    {D D' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Y) Ab.{u + 1})
      (condensedRingObj Λ Y))} (m : D ⟶ D')
    {a : L((s)^*⟦Λ⟧).obj D ⟶ D} {b : L((s)^*⟦Λ⟧).obj D' ⟶ D'}
    (h : L((s)^*⟦Λ⟧).map m ≫ b = a ≫ m) :
    ((leftDerivedUpperStarId Λ Y).inv.app D ≫
        eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj D) es.symm) ≫ a : D ⟶ D) ≫ m =
      m ≫ ((leftDerivedUpperStarId Λ Y).inv.app D' ≫
        eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj D') es.symm) ≫ b : D' ⟶ D') := by
  subst es
  simp only [eqToHom_refl, Category.id_comp, Category.assoc, ← h]
  exact ((leftDerivedUpperStarId Λ Y).inv.naturality_assoc m b).symm

section PointSections

variable {F : Type u} [CommRing F]
  {D D' : DerivedCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (.of F)))
    Ab.{u + 1}) (condensedRingObj Λ (Spec (.of F))))}

/-- `pointSectionsCohomologyMap` carries a morphism intertwining two endomorphisms to one
intertwining their images. -/
theorem pointSectionsCohomologyMap_comm {a : D ⟶ D} {b : D' ⟶ D'} {m : D ⟶ D'}
    (h : a ≫ m = m ≫ b) (n : ℤ) :
    pointSectionsCohomologyMap Λ a n ≫ pointSectionsCohomologyMap Λ m n =
      pointSectionsCohomologyMap Λ m n ≫ pointSectionsCohomologyMap Λ b n := by
  simp only [pointSectionsCohomologyMap, ← Functor.map_comp, h]

/-- `pointSectionsCohomologyMap` is the cohomology of `pointComplexMap`. -/
theorem pointSectionsCohomologyMap_eq_homology_pointComplexMap (m : D ⟶ D') (n : ℤ) :
    pointSectionsCohomologyMap Λ m n =
      (DerivedCategory.homologyFunctor _ n).map (pointComplexMap Λ m) :=
  rfl

end PointSections

section Rational

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  {C C' : DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology (strictChartSpecial (endStrictRingHom k) f)) Ab.{u + 1})
    (condensedRingObj Λ (strictChartSpecial (endStrictRingHom k) f)))}
  (act : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C ⟶ C)
  (act' : ∀ (σ : Gal(endGenericClosure k/endField k))
    (hσ : (strictRingGalois σ).comp (endStrictRingHom k) = endStrictRingHom k),
    L((strictChartSpecialGalois f σ hσ)^*⟦Λ⟧).obj C' ⟶ C')
  (x₀ : Spec (.of k) ⟶ X) (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))

set_option maxHeartbeats 100000 in
/-- `homology_rationalPointStalkAction_eq_of_mem_inertia`, restated in this module. -/
private theorem homology_rationalPointStalkAction_eq_of_mem_inertia'
    (σ : Gal(endGenericClosure k/endField k)) (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (es : strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) = 𝟙 _)
    (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ) =
      pointSectionsCohomologyMap Λ
        (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map
          ((leftDerivedUpperStarId Λ _).inv.app C ≫
            eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) es.symm) ≫
            act σ (strictRingGalois_comp_endStrictRingHom σ))) n := by
  exact_mod_proofs homology_rationalPointStalkAction_eq_of_mem_inertia Λ C act x₀ hx₀ n σ hI es

set_option maxHeartbeats 100000 in
/-- The stalk at the lift of a rational point of `leftDerivedUpperStarId_comp_eqToHom_comm`, on
cohomology. -/
private theorem pointSectionsCohomologyMap_actionStalk_comm (m : C ⟶ C')
    (σ : Gal(endGenericClosure k/endField k))
    (es : strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ) = 𝟙 _)
    (hm : L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map m ≫
        act' σ (strictRingGalois_comp_endStrictRingHom σ) =
      act σ (strictRingGalois_comp_endStrictRingHom σ) ≫ m) (n : ℤ) :
    pointSectionsCohomologyMap Λ
        (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map
          ((leftDerivedUpperStarId Λ _).inv.app C ≫
            eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C) es.symm) ≫
            act σ (strictRingGalois_comp_endStrictRingHom σ))) n ≫
      pointSectionsCohomologyMap Λ (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map m) n =
    pointSectionsCohomologyMap Λ (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map m) n ≫
      pointSectionsCohomologyMap Λ
        (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map
          ((leftDerivedUpperStarId Λ _).inv.app C' ≫
            eqToHom (congrArg (fun g => (L((g)^*⟦Λ⟧)).obj C') es.symm) ≫
            act' σ (strictRingGalois_comp_endStrictRingHom σ))) n :=
  pointSectionsCohomologyMap_comm Λ
    (functor_map_comm_of_comm (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧))
      (leftDerivedUpperStarId_comp_eqToHom_comm Λ es m hm)) n

set_option maxHeartbeats 100000 in
/-- For `σ` in the inertia group, a morphism `m : C ⟶ C'` with `L(s_σ)^* m ≫ act' σ = act σ ≫ m`
intertwines the actions of `σ` on the stalk cohomology at the lift of a rational point. -/
theorem homology_rationalPointStalkAction_comm_of_mem_inertia (m : C ⟶ C')
    (σ : Gal(endGenericClosure k/endField k)) (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (hm : L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map m ≫
        act' σ (strictRingGalois_comp_endStrictRingHom σ) =
      act σ (strictRingGalois_comp_endStrictRingHom σ) ≫ m) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ) ≫
        pointSectionsCohomologyMap Λ (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map m) n =
      pointSectionsCohomologyMap Λ (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map m) n ≫
        (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C' act' x₀ hx₀ σ) :=
  comm_of_eq_of_comm
    (homology_rationalPointStalkAction_eq_of_mem_inertia' Λ act x₀ hx₀ σ hI
      (strictChartSpecialGalois_of_mem_fixingSubgroup σ hI _) n)
    (homology_rationalPointStalkAction_eq_of_mem_inertia' Λ act' x₀ hx₀ σ hI
      (strictChartSpecialGalois_of_mem_fixingSubgroup σ hI _) n)
    (pointSectionsCohomologyMap_actionStalk_comm Λ act act' x₀ hx₀ m σ
      (strictChartSpecialGalois_of_mem_fixingSubgroup σ hI _) hm n)

set_option maxHeartbeats 100000 in
/-- The form of `homology_rationalPointStalkAction_comm_of_mem_inertia` with the cohomology of
`pointComplexMap`. -/
theorem homology_rationalPointStalkAction_comp_of_mem_inertia (m : C ⟶ C')
    (σ : Gal(endGenericClosure k/endField k)) (hI : σ ∈ (endUnramifiedField k).fixingSubgroup)
    (hm : L((strictChartSpecialGalois f σ (strictRingGalois_comp_endStrictRingHom σ))^*⟦Λ⟧).map m ≫
        act' σ (strictRingGalois_comp_endStrictRingHom σ) =
      act σ (strictRingGalois_comp_endStrictRingHom σ) ≫ m) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C act x₀ hx₀ σ) ≫
        (DerivedCategory.homologyFunctor _ n).map
          (pointComplexMap Λ (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map m)) =
      (DerivedCategory.homologyFunctor _ n).map
          (pointComplexMap Λ (L((rationalStrictChartPoint (f := f) x₀ hx₀)^*⟦Λ⟧).map m)) ≫
        (DerivedCategory.homologyFunctor _ n).map (rationalPointStalkAction Λ C' act' x₀ hx₀ σ) :=
  comm_of_comm_of_eq (pointSectionsCohomologyMap_eq_homology_pointComplexMap Λ _ n)
    (homology_rationalPointStalkAction_comm_of_mem_inertia Λ act act' x₀ hx₀ m σ hI hm n)

end Rational

section LocalFourier

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "η" => puncturedEnd k FourierEnd.zero
local notation "DΛ[" X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))

variable [Fintype k] [Fact (ringChar k ≠ ℓ)] (ψ : AddChar k (PadicAlgCl ℓ))
  (φ : LocalFourierPhase) (S : LocalFourierSystem k)

/-- The local Fourier stalk map is the map of point-section cohomology of the stalk of the
vanishing-cycles map. -/
theorem localFourierStalkMap_eq {A B : DΛ[η]} (g : A ⟶ B) :
    localFourierStalkMap ℓ ψ φ S g = pointSectionsCohomologyMap Λ
      (L((localFourierStrictPoint k)^*⟦Λ⟧).map
        (S.1.map Λ (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
          ((localFourierKernel ℓ ψ φ).map g)))) 1 :=
  rfl

set_option maxHeartbeats 200000 in
/-- The maps of local Fourier stalks commute with the action of the inertia group. -/
theorem localFourierStalkMap_inertia_equivariant {A B : DΛ[η]} (g : A ⟶ B)
    {σ : Gal(endGenericClosure k/endField k)} (hI : σ ∈ (endUnramifiedField k).fixingSubgroup) :
    localFourierStalkAction ℓ ψ φ S A σ ≫ localFourierStalkMap ℓ ψ φ S g =
      localFourierStalkMap ℓ ψ φ S g ≫ localFourierStalkAction ℓ ψ φ S B σ :=
  homology_rationalPointStalkAction_comp_of_mem_inertia Λ
    (S.1.act Λ ((localFourierKernel ℓ ψ φ).obj A)) (S.1.act Λ ((localFourierKernel ℓ ψ φ).obj B))
    (localFourierClosedPoint k) (localFourierClosedPoint_chart k)
    (S.1.map Λ (L((strictChartProjection (endStrictRingHom k) (localFourierChart k))^*⟦Λ⟧).map
      ((localFourierKernel ℓ ψ φ).map g))) σ hI
    (S.2.2.1.2 Λ ((localFourierKernel ℓ ψ φ).map g) σ (strictRingGalois_comp_endStrictRingHom σ)) 1

/-- The maps of local Fourier stalks commute with the action of the wild inertia group. -/
theorem localFourierStalkMap_wild_equivariant {A B : DΛ[η]} (g : A ⟶ B)
    {σ : Gal(endGenericClosure k/endField k)} (hσ : σ ∈ endWildInertia k) :
    localFourierStalkAction ℓ ψ φ S A σ ≫ localFourierStalkMap ℓ ψ φ S g =
      localFourierStalkMap ℓ ψ φ S g ≫ localFourierStalkAction ℓ ψ φ S B σ :=
  localFourierStalkMap_inertia_equivariant ℓ ψ φ S g
    (mem_fixingSubgroup_endUnramifiedField_of_mem_endWildInertia k hσ)

end LocalFourier

end Langlands.Henniart.Laumon
