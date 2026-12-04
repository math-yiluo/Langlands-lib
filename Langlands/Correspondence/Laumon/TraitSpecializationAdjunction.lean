import Langlands.Correspondence.Laumon.TraitSpecialization

/-!
# Adjunction for arithmetic specialization

The identity `i ≫ b = 𝟙` of the origin trait gives a natural identification
`Li^* Lb^* ≅ 𝟭`. With it, the counit of `Lb^* ⊣ Rb_*` determines the restriction
`Rb_* K ⟶ Li^* K`, its naturality, and the closed pullback of the specialization arrow,
the first arrow of the specialization triangle in Fu (2014), Lemma 4.1.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

set_option maxHeartbeats 60000

namespace Langlands.Henniart.Laumon

section Adjunction

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) (I : D ⥤ C) (e : F ⋙ I ≅ 𝟭 C)

/-- Adjoints of inverses of natural invertible restrictions are natural. -/
private theorem homEquiv_symm_inv_naturality {K K' : D} (g : K ⟶ K')
    {ρ : G.obj K ⟶ I.obj K} {ρ' : G.obj K' ⟶ I.obj K'} [IsIso ρ] [IsIso ρ']
    (hr : G.map g ≫ ρ' = ρ ≫ I.map g) :
    F.map (I.map g) ≫ (adj.homEquiv _ _).symm (inv ρ') = (adj.homEquiv _ _).symm (inv ρ) ≫ g := by
  have hn : I.map g ≫ inv ρ' = inv ρ ≫ G.map g := by
    rw [← cancel_epi ρ, ← cancel_mono ρ']
    simpa only [Category.assoc, IsIso.inv_hom_id, IsIso.hom_inv_id_assoc,
      Category.comp_id] using hr.symm
  rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm, hn]

end Adjunction

section AdjunctionFamily

variable {C D : Type*} [Category C] [Category D] {F : C ⥤ D} {G : D ⥤ C}
  (adj : F ⊣ G) (I : D ⥤ C) (e : ∀ X : C, I.obj (F.obj X) ≅ X)

/-- A restriction `G K ⟶ I K` given by inverses of `e` and the image of the counit is natural. -/
private theorem restriction_naturality
    (he : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (e Y).inv = (e X).inv ≫ I.map (F.map f))
    {K K' : D} (g : K ⟶ K') :
    G.map g ≫ ((e (G.obj K')).inv ≫ I.map (adj.counit.app K')) =
      ((e (G.obj K)).inv ≫ I.map (adj.counit.app K)) ≫ I.map g := by
  have hc : F.map (G.map g) ≫ adj.counit.app K' = adj.counit.app K ≫ g :=
    adj.counit.naturality g
  rw [← Category.assoc, he, Category.assoc, Category.assoc, ← I.map_comp, hc, I.map_comp]

/-- If such a restriction is invertible, the image under `I` of the adjoint of its inverse
is the component of `e`. -/
private theorem map_homEquiv_symm_inv_restriction
    (he : ∀ {X Y : C} (f : X ⟶ Y), f ≫ (e Y).inv = (e X).inv ≫ I.map (F.map f))
    {K : D} {ρ : G.obj K ⟶ I.obj K} [IsIso ρ]
    (hρ : ρ = (e (G.obj K)).inv ≫ I.map (adj.counit.app K)) :
    I.map ((adj.homEquiv _ _).symm (inv ρ)) = (e (I.obj K)).hom := by
  have hi : inv ρ ≫ (e (G.obj K)).inv = (e (I.obj K)).inv ≫ I.map (F.map (inv ρ)) := he _
  rw [← cancel_epi (e (I.obj K)).inv, Adjunction.homEquiv_counit, I.map_comp,
    ← Category.assoc, ← hi, Category.assoc, ← hρ, Iso.inv_hom_id]
  exact IsIso.inv_hom_id ρ

end AdjunctionFamily

variable {k : Type u} [Field k]

local notation "DΛ[" Λ ", " X "]" => DerivedCategory (CategoryTheory.Mod
  (Sheaf (Scheme.ProEt.topology X) Ab) (condensedRingObj Λ X))
local notation "T₀" => endTrait k FourierEnd.zero
local notation "i₀" => endClosedPoint k
local notation "b₀" => endTraitBase k

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- The identification `Li^* Lb^* ≅ 𝟭` of `traitClosedPullbackIso`, as a natural
isomorphism. -/
def traitClosedPullbackNatIso :
    L((b₀)^*⟦Λ⟧) ⋙ L((i₀)^*⟦Λ⟧) ≅ 𝟭 DΛ[Λ, Spec (.of k)] :=
  (leftDerivedUpperStarCompOfEq Λ (endClosedPoint_base k)).symm ≪≫
    leftDerivedUpperStarId Λ (Spec (.of k))

theorem traitClosedPullbackNatIso_app (C : DΛ[Λ, Spec (.of k)]) :
    (traitClosedPullbackNatIso Λ).app C = traitClosedPullbackIso Λ C :=
  NatIso.trans_app _ _ _

theorem traitClosedPullbackNatIso_inv_app (C : DΛ[Λ, Spec (.of k)]) :
    (traitClosedPullbackNatIso Λ).inv.app C = (traitClosedPullbackIso Λ C).inv :=
  (Iso.app_inv _ _).symm.trans (congrArg Iso.inv (traitClosedPullbackNatIso_app Λ C))

theorem traitClosedPullbackNatIso_hom_app (C : DΛ[Λ, Spec (.of k)]) :
    (traitClosedPullbackNatIso Λ).hom.app C = (traitClosedPullbackIso Λ C).hom :=
  (Iso.app_hom _ _).symm.trans (congrArg Iso.hom (traitClosedPullbackNatIso_app Λ C))

/-- The inverses of the closed pullback identifications are natural. -/
theorem traitClosedPullbackIso_inv_naturality {C C' : DΛ[Λ, Spec (.of k)]} (f : C ⟶ C') :
    f ≫ (traitClosedPullbackIso Λ C').inv =
      (traitClosedPullbackIso Λ C).inv ≫ L((i₀)^*⟦Λ⟧).map (L((b₀)^*⟦Λ⟧).map f) :=
  ((congrArg (fun φ => f ≫ φ) (traitClosedPullbackNatIso_inv_app Λ C')).symm.trans
    ((traitClosedPullbackNatIso Λ).inv.naturality f)).trans
    (congrArg (fun φ => φ ≫ L((i₀)^*⟦Λ⟧).map (L((b₀)^*⟦Λ⟧).map f))
      (traitClosedPullbackNatIso_inv_app Λ C))

theorem traitSectionsRestriction_naturality {K K' : DΛ[Λ, T₀]} (g : K ⟶ K') :
    R((b₀)_*⟦Λ⟧).map g ≫ traitSectionsRestriction Λ K' =
      traitSectionsRestriction Λ K ≫ L((i₀)^*⟦Λ⟧).map g :=
  restriction_naturality (derivedUpperStarLowerStarAdjunction Λ b₀) L((i₀)^*⟦Λ⟧)
    (traitClosedPullbackIso Λ) (fun f => traitClosedPullbackIso_inv_naturality Λ f) g

theorem leftDerivedUpperStar_map_traitSpecializationMap (K : DΛ[Λ, T₀])
    (h : IsIso (traitSectionsRestriction Λ K)) :
    L((i₀)^*⟦Λ⟧).map (traitSpecializationMap Λ K h) =
      (traitClosedPullbackIso Λ (L((i₀)^*⟦Λ⟧).obj K)).hom :=
  map_homEquiv_symm_inv_restriction (derivedUpperStarLowerStarAdjunction Λ b₀) L((i₀)^*⟦Λ⟧)
    (traitClosedPullbackIso Λ) (fun f => traitClosedPullbackIso_inv_naturality Λ f) (K := K)
    (ρ := traitSectionsRestriction Λ K) rfl

/-- The first arrow of the specialization triangle is natural in the input complex. -/
theorem traitSpecializationMap_naturality {K K' : DΛ[Λ, T₀]} (g : K ⟶ K')
    (h : IsIso (traitSectionsRestriction Λ K)) (h' : IsIso (traitSectionsRestriction Λ K')) :
    L((b₀)^*⟦Λ⟧).map (L((i₀)^*⟦Λ⟧).map g) ≫ traitSpecializationMap Λ K' h' =
      traitSpecializationMap Λ K h ≫ g := by
  have := h
  have := h'
  exact homEquiv_symm_inv_naturality (derivedUpperStarLowerStarAdjunction Λ b₀)
    L((i₀)^*⟦Λ⟧) g (traitSectionsRestriction_naturality Λ g)

end Langlands.Henniart.Laumon
