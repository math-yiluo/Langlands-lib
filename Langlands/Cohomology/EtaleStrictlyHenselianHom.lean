import WeilConjectures.SixFunctors.Etale.BaseChangeTheorems.StrictlyHenselianSections
import WeilConjectures.SixFunctors.Etale.Derived.GlobalSectionsRestrictionStrictlyLocal
import WeilConjectures.SixFunctors.Etale.Derived.StrictlyHenselianConstantSections
import WeilConjectures.SixFunctors.BaseChange.GlobalSections

/-!
# Morphisms from the unit complex over a strictly henselian local ring

Let `R` be a strictly henselian local ring with residue field `κ`, and let
`t : Spec Ω ⟶ Spec R` be a geometric point factoring through the closed geometric point
`Spec κ ⟶ Spec R`. For every sheaf `G` of `Λ`-modules on `(Spec R)_ét` the restriction of global
sections along `t` is an isomorphism
(`AlgebraicGeometry.Etale.isIso_globalSectionsUpperStarMap_comp_closedGeometricPoint`): it is the
restriction to the closed geometric point, an isomorphism over a strictly henselian local ring,
followed by a restriction over the separably closed field `κ`.

Consequently, for every `L ∈ D⁺((Spec R)_ét, Λ)` the pullback `D⁺(t^*)` is bijective on
morphisms `Λ[0] ⟶ L` from the free sheaf on the terminal object placed in degree `0`
(`AlgebraicGeometry.Etale.bijective_upperStar_map_singleFreeSheafTerminal`): over the strictly
henselian local rings `R` and `Ω`, these morphisms are the global sections of `H⁰`, and on global
sections the pullback is the restriction map.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite

open scoped CategoryTheory.Functor AlgebraicGeometry.Etale

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] (R : Type u) [CommRing R]
  [IsStrictlyHenselianLocalRing R] {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- Over a strictly henselian local ring `R`, restriction of global sections along a geometric
point `Spec Ω ⟶ Spec κ ⟶ Spec R` through the closed geometric point is an isomorphism. -/
theorem isIso_globalSectionsUpperStarMap_comp_closedGeometricPoint
    (g : Spec (.of Ω) ⟶ Spec (.of (IsLocalRing.ResidueField R)))
    (G : Sheaf (Spec (.of R)).smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    IsIso (globalSectionsUpperStarMap (ModuleCat.{u + 1} Λ) (g ≫ closedGeometricPoint R) G) := by
  have h := globalSectionsUpperStarMap_comp (ModuleCat.{u + 1} Λ) g (closedGeometricPoint R) G
  have : IsIso (globalSectionsUpperStarMap (ModuleCat.{u + 1} Λ) g
      ((closedGeometricPoint R)^*[ModuleCat.{u + 1} Λ].obj G)) :=
    isIso_globalSectionsUpperStarMap_of_isSepClosed g _
  exact IsIso.of_isIso_fac_right h

/-- **Morphisms from the unit complex.** Let `t : Spec Ω ⟶ Spec R` be a geometric point of the
spectrum of a strictly henselian local ring along which restriction of global sections of every
sheaf is an isomorphism. Then for `L ∈ D⁺((Spec R)_ét, Λ)` the pullback `D⁺(t^*)` is bijective on
morphisms `Λ[⊤][0] ⟶ L`. -/
theorem bijective_upperStar_map_singleFreeSheafTerminal (t : Spec (.of Ω) ⟶ Spec (.of R))
    (ht : ∀ G, IsIso (globalSectionsUpperStarMap (ModuleCat.{u + 1} Λ) t G))
    (L : DerivedCategory.Plus (Sheaf (Spec (.of R)).smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    Function.Bijective (D+((t)^*[ModuleCat.{u + 1} Λ]).map :
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((Etale.freeSheaf Λ _).obj (⊤_ (Spec (.of R)).Etale)) ⟶ L) → _) := by
  have := IsStrictlyHenselianLocalRing.of_isSepClosed Ω
  have := ht ((DerivedCategory.Plus.homologyFunctor _ 0).obj L)
  let eR := Sheaf.ΓNatIsoSheafSections (Spec (.of R)).smallEtaleTopology (ModuleCat.{u + 1} Λ)
    terminalIsTerminal
  let eΩ := Sheaf.ΓNatIsoSheafSections (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{u + 1} Λ)
    terminalIsTerminal
  have key : ⇑(Etale.globalSectionsUpperStarMap (ModuleCat.{u + 1} Λ) t
      ((DerivedCategory.Plus.homologyFunctor _ 0).obj L)) ∘
      (⇑(eR.inv.app ((DerivedCategory.Plus.homologyFunctor _ 0).obj L)) ∘
        Etale.derivedHomToSections (⊤_ (Spec (.of R)).Etale) L) =
      (⇑(eΩ.inv.app
          ((t)^*[ModuleCat.{u + 1} Λ].obj ((DerivedCategory.Plus.homologyFunctor _ 0).obj L))) ∘
        ⇑(((((t)^*[ModuleCat.{u + 1} Λ]).mapDerivedCategoryPlusHomologyFunctorIso 0).inv.app
          L).hom.app (op (⊤_ (Spec (.of Ω)).Etale))) ∘
        Etale.derivedHomToSections (⊤_ (Spec (.of Ω)).Etale) _) ∘
      (fun γ ↦ (Etale.singleFreeSheafTerminalUpperStarIso t).hom ≫ γ) ∘
        D+((t)^*[ModuleCat.{u + 1} Λ]).map :=
    funext fun β ↦ Etale.globalSectionsUpperStarMap_derivedHomToSections t L β
  have hl : Function.Bijective (⇑(Etale.globalSectionsUpperStarMap (ModuleCat.{u + 1} Λ) t
      ((DerivedCategory.Plus.homologyFunctor _ 0).obj L)) ∘
      (⇑(eR.inv.app ((DerivedCategory.Plus.homologyFunctor _ 0).obj L)) ∘
        Etale.derivedHomToSections (⊤_ (Spec (.of R)).Etale) L)) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).comp
      (((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).comp
        (Etale.bijective_derivedHomToSections_terminal R L))
  rw [key] at hl
  have hΩ : Function.Bijective (⇑(eΩ.inv.app
          ((t)^*[ModuleCat.{u + 1} Λ].obj ((DerivedCategory.Plus.homologyFunctor _ 0).obj L))) ∘
        ⇑(((((t)^*[ModuleCat.{u + 1} Λ]).mapDerivedCategoryPlusHomologyFunctorIso 0).inv.app
          L).hom.app (op (⊤_ (Spec (.of Ω)).Etale))) ∘
        Etale.derivedHomToSections (⊤_ (Spec (.of Ω)).Etale)
          (D+((t)^*[ModuleCat.{u + 1} Λ]).obj L)) :=
    ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).comp
      (((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).comp
        (Etale.bijective_derivedHomToSections_terminal Ω _))
  have hc : Function.Bijective (fun γ : D+((t)^*[ModuleCat.{u + 1} Λ]).obj
      ((DerivedCategory.Plus.singleFunctor _ 0).obj
        ((Etale.freeSheaf Λ _).obj (⊤_ (Spec (.of R)).Etale))) ⟶
        D+((t)^*[ModuleCat.{u + 1} Λ]).obj L ↦
      (Etale.singleFreeSheafTerminalUpperStarIso t).hom ≫ γ) :=
    ⟨fun _ _ h ↦ (cancel_epi _).1 h, fun γ ↦
      ⟨(Etale.singleFreeSheafTerminalUpperStarIso t).inv ≫ γ,
        (Etale.singleFreeSheafTerminalUpperStarIso t).hom_inv_id_assoc γ⟩⟩
  exact (Function.Bijective.of_comp_iff' hc _).1
    ((Function.Bijective.of_comp_iff' hΩ _).1 hl)

end AlgebraicGeometry.Etale
