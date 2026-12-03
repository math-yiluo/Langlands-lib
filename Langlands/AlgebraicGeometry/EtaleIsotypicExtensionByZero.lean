import WeilConjectures.SixFunctors.Finite.Isotypic
import WeilConjectures.SixFunctors.Finite.BaseChange
import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.FiniteComparison
import WeilConjectures.SixFunctors.Etale.LowerShriek.OpenImmersion.FullyFaithful
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# Isotypic components of finite coverings: base change and extension by zero

Let `f : Y ⟶ X` be a finite morphism and let a finite abelian group `G` act on `Y` over `X`
through endomorphisms `τ_g`. For a character `χ` of `G` with `|G|` invertible in `Λ`, the
idempotent `e_χ = |G|⁻¹ ∑_g χ(-g) τ_g^♯` of `f_* Λ`
(`AlgebraicGeometry.Etale.isotypicIdempotent`) cuts out the `χ`-isotypic component of `f_* Λ`
on the small étale site.

This file proves three facts about these components.

* `isZero_sheafFiber_image_isotypicIdempotent`: the `χ`-isotypic component has zero stalk at
  every geometric point `x` of `X` above which `f` has exactly one geometric point, when
  `χ(c) - 1` is a unit for some `c`. At such a point the unit `ε : Λ ⟶ f_* Λ` is an
  isomorphism on stalks, and `ε` is fixed by every `τ_g^♯`; so `G` acts trivially on the stalk
  of `f_* Λ` at `x`, and `e_χ` acts on it by `|G|⁻¹ ∑_g χ(-g) = 0`.
* `upperStarImageIsotypicIdempotentIso`: for a cartesian square with `f` finite and compatible
  actions, the pullback of the `χ`-isotypic component of `f_* Λ` is the `χ`-isotypic component
  of the direct image along the base-changed covering. The finite base change isomorphism
  intertwines the two idempotents.
* `isIso_counit_app_image_isotypicIdempotent` and
  `nonempty_iso_openImmersionLowerShriek_image_isotypicIdempotent_of_iso`: if `χ(c) - 1` is
  a unit for some `c` and `f` has a single geometric point above every geometric point outside
  an open `U` of `X`, the `χ`-isotypic component of `f_* Λ` is the extension by zero of its
  restriction to `U`.

For the Artin–Schreier covering, totally ramified over the point at infinity, these identify
the extension by zero of the character sheaf for `χ` with a direct summand of the direct
image of the constant sheaf, under the unit difference hypothesis (N. Katz and G. Laumon,
*Transformation de Fourier et majoration de sommes exponentielles*, Publ. Math. IHÉS 62 (1985),
Lemme (2.4.2)).
-/

universe u

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Langlands.AlgebraicGeometry

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Etale

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- The sum of the values of an additive character `χ` with `χ(c) - 1` a unit is zero. -/
lemma AddChar.sum_eq_zero_of_isUnit_sub_one {G : Type*} [AddCommGroup G] [Fintype G]
    (χ : AddChar G Λ) {c : G} (hc : IsUnit (χ c - 1)) : ∑ g : G, χ g = 0 := by
  have h : ∑ g : G, χ g = χ c * ∑ g : G, χ g := by
    rw [Finset.mul_sum]
    exact (Fintype.sum_equiv (Equiv.addLeft c) _ _ fun g ↦ by
      simp [AddChar.map_add_eq_mul]).symm
  have h' : (χ c - 1) * ∑ g : G, χ g = 0 := by rw [sub_mul, one_mul, ← h, sub_self]
  exact (hc.mul_right_eq_zero).1 h'

/-- The unit `ε : Λ ⟶ f_* Λ` is fixed by pulling back sections along an endomorphism of `Y`
over `X`. -/
lemma ε_lowerStar_comp_lowerStarConstantSheafEndOfOver {X Y : Scheme.{u}} (f : Y ⟶ X)
    (g : Y ⟶ Y) (h : g ≫ f = f) :
    Functor.LaxMonoidal.ε (f)_*[ModuleCat.{u + 1} Λ] ≫
        lowerStarConstantSheafEndOfOver f g h =
      Functor.LaxMonoidal.ε (f)_*[ModuleCat.{u + 1} Λ] := by
  rw [lowerStarConstantSheafEndOfOver_eq]
  conv_rhs => rw [ε_lowerStar_comp g f f h.symm]

/-- At a geometric point `x` of `X` above which the finite morphism `f` has exactly one
geometric point, the unit `ε : Λ ⟶ f_* Λ` is an isomorphism on stalks. -/
lemma isIso_sheafFiber_map_ε_of_unique {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    [Unique (Scheme.Hom.GeometricFiber f x)] :
    IsIso ((Scheme.pointSmallEtale x).sheafFiber.map
      (Functor.LaxMonoidal.ε (f)_*[ModuleCat.{u + 1} Λ])) := by
  have : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
    hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  have h₁ : IsIso (Etale.stalkRestrict (ModuleCat.{u + 1} Λ) f x default
      (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))) := by
    rw [← Pi.lift_comp_π (fun t ↦ Etale.stalkRestrict (ModuleCat.{u + 1} Λ) f x t
      (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ)))) default,
      ← productUniqueIso_hom]
    infer_instance
  obtain ⟨s, hs⟩ : Scheme.Hom.GeometricFiber f x := default
  have hd : (default : Scheme.Hom.GeometricFiber f x) = ⟨s, hs⟩ := Subsingleton.elim _ _
  subst hs
  rw [hd] at h₁
  have h₂ := isIso_sheafFiber_map_ε_comp_stalkRestrict (Λ := Λ) f s
  exact IsIso.of_isIso_comp_right _ (Etale.stalkRestrict (ModuleCat.{u + 1} Λ) f (s ≫ f)
    ⟨s, rfl⟩ (𝟙_ (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))))

/-- **The isotypic component vanishes at a totally ramified point.** Let `f : Y ⟶ X` be finite,
let a finite abelian group `G` act on `Y` over `X` through `τ`, and let `χ` be a character of
`G` with `χ(c) - 1` a unit for some `c`. At a geometric point `x` of `X` above which `f` has
exactly one geometric point, the stalk of the `χ`-isotypic component of `f_* Λ` is zero. -/
theorem isZero_sheafFiber_image_isotypicIdempotent {X Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f]
    {G : Type*} [AddCommGroup G] [Fintype G] (τ : G → (Y ⟶ Y)) (hτ : ∀ g, τ g ≫ f = f)
    [Invertible (Fintype.card G : Λ)] (χ : AddChar G Λ) (hadd : ∀ a b, τ (a + b) = τ a ≫ τ b)
    {c : G} (hc : IsUnit (χ c - 1)) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) [Unique (Scheme.Hom.GeometricFiber f x)] :
    IsZero ((Scheme.pointSmallEtale x).sheafFiber.obj
      (image (isotypicIdempotent f τ hτ χ))) := by
  have : HasLimitsOfSize.{u, u} (ModuleCat.{u + 1} Λ) :=
    hasLimitsOfSizeShrink.{u, u, u + 1, u + 1} _
  have := (Scheme.pointSmallEtale x).sheafFiber_additive (A := ModuleCat.{u + 1} Λ)
  set P := Scheme.pointSmallEtale x
  set ε := Functor.LaxMonoidal.ε (f)_*[ModuleCat.{u + 1} Λ]
  have : IsIso (P.sheafFiber.map ε) := isIso_sheafFiber_map_ε_of_unique f x
  have hσ (g : G) : P.sheafFiber.map (lowerStarConstantSheafEndOfOver (Λ := Λ) f (τ g) (hτ g)) =
      𝟙 _ := by
    rw [← cancel_epi (P.sheafFiber.map ε), ← Functor.map_comp,
      ε_lowerStar_comp_lowerStarConstantSheafEndOfOver, Category.comp_id]
  have he : P.sheafFiber.map (isotypicIdempotent f τ hτ χ) = 0 := by
    simp only [isotypicIdempotent, Functor.map_sum,
      GrothendieckTopology.Point.sheafFiber_map_smul, hσ, ← Finset.sum_smul]
    have hs : ∑ g : G, ⅟(Fintype.card G : Λ) * χ (-g) = 0 := by
      rw [← Finset.mul_sum]
      have : ∑ g : G, χ (-g) = ∑ g : G, χ g :=
        Fintype.sum_equiv (Equiv.neg G) _ _ fun g ↦ rfl
      rw [this, AddChar.sum_eq_zero_of_isUnit_sub_one χ hc, mul_zero]
    rw [hs, zero_smul]
  have hιr := image_ι_comp_factorThruImage_isotypicIdempotent (Λ := Λ) f τ hτ χ hadd
  rw [IsZero.iff_id_eq_zero, ← CategoryTheory.Functor.map_id, ← hιr, Functor.map_comp]
  have hι : P.sheafFiber.map (image.ι (isotypicIdempotent f τ hτ χ)) = 0 := by
    calc P.sheafFiber.map (image.ι (isotypicIdempotent f τ hτ χ))
        = P.sheafFiber.map (image.ι (isotypicIdempotent f τ hτ χ) ≫
            factorThruImage (isotypicIdempotent f τ hτ χ) ≫
              image.ι (isotypicIdempotent f τ hτ χ)) := by
          rw [← Category.assoc, hιr, Category.id_comp]
      _ = 0 := by rw [image.fac, Functor.map_comp, he, comp_zero]
  rw [hι, zero_comp]

section Restriction

variable {X U N N' : Scheme.{u}} (π : N ⟶ X) (j : U ⟶ X) (π' : N' ⟶ U) (j' : N' ⟶ N)
  (p : N' ⟶ X) (hp : j' ≫ π = p) (hp' : π' ≫ j = p)

/-- For a commutative square `j' ≫ π = π' ≫ j`, the morphism `π_* Λ ⟶ j_* π'_* Λ` restricting
sections along `j'`. -/
def isotypicRestriction :
    (π)_*[ModuleCat Λ].obj (𝟙_ _) ⟶ (j)_*[ModuleCat Λ].obj ((π')_*[ModuleCat Λ].obj (𝟙_ _)) :=
  lowerStarConstantSheafMapOfOver π p j' hp ≫
    (lowerStarComp (ModuleCat Λ) π' j p hp'.symm).inv.app _

/-- Restricting sections along `j'` intertwines pulling back sections along endomorphisms
`σ` of `N` and `σ'` of `N'` with `σ' ≫ j' = j' ≫ σ`. -/
lemma lowerStarConstantSheafEndOfOver_comp_isotypicRestriction (σ : N ⟶ N) (hσ : σ ≫ π = π)
    (σ' : N' ⟶ N') (hσ' : σ' ≫ π' = π') (hσσ' : σ' ≫ j' = j' ≫ σ) :
    lowerStarConstantSheafEndOfOver π σ hσ ≫ isotypicRestriction (Λ := Λ) π j π' j' p hp hp' =
      isotypicRestriction π j π' j' p hp hp' ≫
        (j)_*[ModuleCat Λ].map (lowerStarConstantSheafEndOfOver π' σ' hσ') := by
  subst hp'
  have h1 := lowerStar_map_lowerStarConstantSheafMapOfOver (Λ := Λ) j π' π' σ' hσ'
  rw [isotypicRestriction, lowerStarConstantSheafEndOfOver_eq_mapOfOver,
    lowerStarConstantSheafEndOfOver_eq_mapOfOver, ← Category.assoc,
    ← lowerStarConstantSheafMapOfOver_comp,
    ← cancel_mono ((lowerStarComp (ModuleCat Λ) π' j (π' ≫ j) rfl).hom.app _)]
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  rw [h1, Iso.inv_hom_id_app_assoc, ← lowerStarConstantSheafMapOfOver_comp]
  exact lowerStarConstantSheafMapOfOver_congr _ _ hσσ'.symm _ _

/-- The morphism `j^* π_* Λ ⟶ π'_* Λ` adjoint to `isotypicRestriction`. -/
def isotypicBaseChange :
    (j)^*[ModuleCat Λ].obj ((π)_*[ModuleCat Λ].obj (𝟙_ _)) ⟶ (π')_*[ModuleCat Λ].obj (𝟙_ _) :=
  ((upperStarLowerStarAdjunction (ModuleCat Λ) j).homEquiv _ _).symm
    (isotypicRestriction π j π' j' p hp hp')

lemma upperStar_map_lowerStarConstantSheafEndOfOver_comp_isotypicBaseChange (σ : N ⟶ N)
    (hσ : σ ≫ π = π) (σ' : N' ⟶ N') (hσ' : σ' ≫ π' = π') (hσσ' : σ' ≫ j' = j' ≫ σ) :
    (j)^*[ModuleCat Λ].map (lowerStarConstantSheafEndOfOver π σ hσ) ≫
        isotypicBaseChange (Λ := Λ) π j π' j' p hp hp' =
      isotypicBaseChange π j π' j' p hp hp' ≫ lowerStarConstantSheafEndOfOver π' σ' hσ' := by
  apply ((upperStarLowerStarAdjunction (ModuleCat Λ) j).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    isotypicBaseChange, Equiv.apply_symm_apply]
  exact lowerStarConstantSheafEndOfOver_comp_isotypicRestriction π j π' j' p hp hp' σ hσ σ'
    hσ' hσσ'

/-- For a cartesian square with `π` finite, `isotypicBaseChange` is the finite base change
isomorphism `j^* π_* Λ ≅ π'_* j'^* Λ ≅ π'_* Λ`. -/
lemma isotypicBaseChange_eq (sq : IsPullback j' π' π j) :
    isotypicBaseChange (Λ := Λ) π j π' j' (j' ≫ π) rfl sq.w.symm =
      (Etale.baseChangeMap (ModuleCat.{u + 1} Λ) sq.toCommSq).app (𝟙_ _) ≫
        (π')_*[ModuleCat Λ].map (Functor.Monoidal.εIso (j')^*[ModuleCat.{u + 1} Λ]).inv := by
  have hR : isotypicRestriction (Λ := Λ) π j π' j' (j' ≫ π) rfl sq.w.symm =
      (π)_*[ModuleCat Λ].map
          ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j').unit.app (𝟙_ _)) ≫
        (lowerStarComp (ModuleCat.{u + 1} Λ) j' π (j' ≫ π) rfl).hom.app _ ≫
        (lowerStarComp (ModuleCat.{u + 1} Λ) π' j (j' ≫ π) sq.w).inv.app _ ≫
        (j)_*[ModuleCat Λ].map
          ((π')_*[ModuleCat Λ].map (Functor.Monoidal.εIso (j')^*[ModuleCat.{u + 1} Λ]).inv) := by
    have h₁ := (lowerStarComp (ModuleCat.{u + 1} Λ) j' π (j' ≫ π) rfl).hom.naturality
      (Functor.Monoidal.εIso (j')^*[ModuleCat.{u + 1} Λ]).inv
    have h₂ := (lowerStarComp (ModuleCat.{u + 1} Λ) π' j (j' ≫ π) sq.w).inv.naturality
      (Functor.Monoidal.εIso (j')^*[ModuleCat.{u + 1} Λ]).inv
    simp only [Functor.comp_map] at h₁ h₂
    rw [isotypicRestriction, lowerStarConstantSheafMapOfOver, ← unit_app_comp_lowerStar_map_η,
      Functor.map_comp]
    simp only [Category.assoc]
    rw [reassoc_of% h₁, h₂]
  rw [isotypicBaseChange, Adjunction.homEquiv_counit, hR, Etale.baseChangeMap_app_eq]
  simp only [Functor.map_comp, Category.assoc]
  rw [Adjunction.counit_naturality]

lemma isIso_isotypicBaseChange [IsFinite π] (sq : IsPullback j' π' π j) :
    IsIso (isotypicBaseChange (Λ := Λ) π j π' j' (j' ≫ π) rfl sq.w.symm) := by
  rw [isotypicBaseChange_eq π j π' j' sq]
  have := Etale.isIso_baseChangeMap_of_isFinite (A := ModuleCat.{u + 1} Λ) sq
  infer_instance

end Restriction

/-- Endomorphisms conjugate by an isomorphism have isomorphic images. -/
def imageIsoOfComp {C : Type*} [Category C] [Abelian C] {A B : C} {a : A ⟶ A} {b : B ⟶ B}
    (κ : A ⟶ B) [IsIso κ] (h : a ≫ κ = κ ≫ b) : image a ≅ image b :=
  image.compIso a κ ≪≫ image.eqToIso h ≪≫ asIso (image.preComp κ b)

section ImageBaseChange

variable {X U N N' : Scheme.{u}} (π : N ⟶ X) (j : U ⟶ X)
  (π' : N' ⟶ U) (j' : N' ⟶ N) (sq : IsPullback j' π' π j)
  {G : Type*} [AddCommGroup G] [Fintype G] (σ : G → (N ⟶ N)) (hσ : ∀ g, σ g ≫ π = π)
  (σ' : G → (N' ⟶ N')) (hσ' : ∀ g, σ' g ≫ π' = π') (hσσ' : ∀ g, σ' g ≫ j' = j' ≫ σ g)
  [Invertible (Fintype.card G : Λ)] (χ : AddChar G Λ)

include hσσ' in
/-- The base change morphism `j^* π_* Λ ⟶ π'_* Λ` intertwines the isotypic idempotents. -/
lemma upperStar_map_isotypicIdempotent_comp_isotypicBaseChange :
    (j)^*[ModuleCat Λ].map (isotypicIdempotent π σ hσ χ) ≫
        isotypicBaseChange (Λ := Λ) π j π' j' (j' ≫ π) rfl sq.w.symm =
      isotypicBaseChange π j π' j' (j' ≫ π) rfl sq.w.symm ≫
        isotypicIdempotent π' σ' hσ' χ := by
  simp only [isotypicIdempotent, Functor.map_sum, Functor.map_smul, Preadditive.sum_comp,
    Linear.smul_comp, Preadditive.comp_sum, Linear.comp_smul]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  rw [upperStar_map_lowerStarConstantSheafEndOfOver_comp_isotypicBaseChange π j π' j' _ rfl
    sq.w.symm (σ g) (hσ g) (σ' g) (hσ' g) (hσσ' g)]

/-- **Isotypic components commute with base change along a finite morphism.** For a cartesian
square `j' ≫ π = π' ≫ j` with `π` finite and actions of `G` on `N` over `X` and on `N'` over
`U` compatible with `j'`, the pullback along `j` of the `χ`-isotypic component of `π_* Λ` is
the `χ`-isotypic component of `π'_* Λ`. -/
def upperStarImageIsotypicIdempotentIso [IsFinite π] :
    (j)^*[ModuleCat.{u + 1} Λ].obj (image (isotypicIdempotent π σ hσ χ)) ≅
      image (isotypicIdempotent π' σ' hσ' χ) :=
  haveI := isIso_isotypicBaseChange (Λ := Λ) π j π' j' sq
  (j)^*[ModuleCat.{u + 1} Λ].mapIso (Abelian.imageIsoImage _).symm ≪≫
    Abelian.PreservesImage.iso (j)^*[ModuleCat.{u + 1} Λ] _ ≪≫
    Abelian.imageIsoImage _ ≪≫
    imageIsoOfComp _ (upperStar_map_isotypicIdempotent_comp_isotypicBaseChange π j π' j' sq σ hσ
      σ' hσ' hσσ' χ)

end ImageBaseChange

section ExtensionByZero

variable {X U N N' : Scheme.{u}} (π : N ⟶ X) [IsFinite π] (j : U ⟶ X) [IsOpenImmersion j]
  (π' : N' ⟶ U) (j' : N' ⟶ N) (sq : IsPullback j' π' π j)
  {G : Type*} [AddCommGroup G] [Fintype G] (σ : G → (N ⟶ N)) (hσ : ∀ g, σ g ≫ π = π)
  [Invertible (Fintype.card G : Λ)] (χ : AddChar G Λ)

/-- **The isotypic component is the extension by zero of its restriction to an open.** Let
`π : N ⟶ X` be finite with an action of a finite abelian group `G` over `X`, and let `χ` be a
character of `G` with `χ(c) - 1` a unit for some `c`. If above each geometric point of `X`
outside the open `j : U ⟶ X` the morphism `π` has a single geometric point, then the counit
`j_! j^* I ⟶ I` is an isomorphism for the `χ`-isotypic component `I` of `π_* Λ`. -/
theorem isIso_counit_app_image_isotypicIdempotent (hadd : ∀ a b, σ (a + b) = σ a ≫ σ b)
    {c : G} (hc : IsUnit (χ c - 1))
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X),
      x.base (IsLocalRing.closedPoint Ω) ∉ Set.range j.base →
        Nonempty (Unique (Scheme.Hom.GeometricFiber π x))) :
    IsIso ((Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
      (image (isotypicIdempotent π σ hσ χ))) := by
  set I := image (isotypicIdempotent π σ hσ χ)
  set adj := Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j
  refine Scheme.isIso_of_isIso_sheafFiber_map _ fun s ↦ ?_
  rw [Scheme.uliftPointSmallEtale, NatIso.isIso_map_iff
    ((Scheme.pointSmallEtale _).uliftSheafFiberIso (ModuleCat.{u + 1} Λ))]
  by_cases hs : s ∈ Set.range j.base
  · have hr : Set.range (X.algClosurePoint s).base ⊆ Set.range j.base := by
      rintro _ ⟨y, rfl⟩
      rwa [Scheme.algClosurePoint_base]
    set t := IsOpenImmersion.lift j (X.algClosurePoint s) hr
    have ht : t ≫ j = X.algClosurePoint s := IsOpenImmersion.lift_fac _ _ _
    rw [← ht, ← NatIso.isIso_map_iff
      (Etale.upperStarCompSheafFiberIso (ModuleCat.{u + 1} Λ) j t)]
    have : IsIso ((j)^*[ModuleCat.{u + 1} Λ].map (adj.counit.app I)) := by
      have := adj.right_triangle_components I
      have : IsIso (adj.unit.app ((j)^*[ModuleCat.{u + 1} Λ].obj I)) := inferInstance
      exact IsIso.of_isIso_comp_left (adj.unit.app _) _
    rw [Functor.comp_map]
    exact Functor.map_isIso _ _
  · have hcl : (X.algClosurePoint s).base
        (IsLocalRing.closedPoint (AlgebraicClosure (X.residueField s))) = s :=
      X.algClosurePoint_base s _
    obtain ⟨hu⟩ := hfib _ (X.algClosurePoint s) (by rw [hcl]; exact hs)
    have hz₁ : IsZero ((Scheme.pointSmallEtale (X.algClosurePoint s)).sheafFiber.obj I) :=
      isZero_sheafFiber_image_isotypicIdempotent π σ hσ χ hadd hc _
    have hz₀ := Etale.isZero_uliftSheafFiber_openImmersionLowerShriek_obj
      (ModuleCat.{u + 1} Λ) j (X.algClosurePoint s)
      (by rw [hcl]; exact hs) ((j)^*[ModuleCat.{u + 1} Λ].obj I)
    have hz₂ : IsZero ((Scheme.pointSmallEtale (X.algClosurePoint s)).sheafFiber.obj
        ((j)_!open[ModuleCat.{u + 1} Λ].obj ((j)^*[ModuleCat.{u + 1} Λ].obj I))) :=
      hz₀.of_iso (((Scheme.pointSmallEtale _).uliftSheafFiberIso
        (ModuleCat.{u + 1} Λ)).app _).symm
    exact ⟨(hz₁.iso hz₂).hom, hz₂.eq_of_src _ _, hz₁.eq_of_src _ _⟩

variable (σ' : G → (N' ⟶ N')) (hσ' : ∀ g, σ' g ≫ π' = π') (hσσ' : ∀ g, σ' g ≫ j' = j' ≫ σ g)

include sq hσσ' in
/-- **The isotypic component of a finite covering is the extension by zero of the isotypic
component over an open.** Let `π : N ⟶ X` be finite with an action of a finite abelian group
`G` over `X`, let `χ` be a character of `G` with `χ(c) - 1` a unit for some `c`, and let
`j : U ⟶ X` be an open immersion over which `π` restricts to `π' : N' ⟶ U`, with the
restricted action. If above each geometric point of `X` outside `U` the morphism `π` has a
single geometric point, then the extension by zero of any sheaf `F` isomorphic to the
`χ`-isotypic component of `π'_* Λ` is isomorphic to the `χ`-isotypic component of `π_* Λ`. -/
theorem nonempty_iso_openImmersionLowerShriek_image_isotypicIdempotent_of_iso
    (hadd : ∀ a b, σ (a + b) = σ a ≫ σ b) {c : G} (hc : IsUnit (χ c - 1))
    (hfib : ∀ (Ω : Type u) [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X),
      x.base (IsLocalRing.closedPoint Ω) ∉ Set.range j.base →
        Nonempty (Unique (Scheme.Hom.GeometricFiber π x)))
    {F : Sheaf U.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    (eF : F ≅ image (isotypicIdempotent π' σ' hσ' χ)) :
    Nonempty ((j)_!open[ModuleCat.{u + 1} Λ].obj F ≅ image (isotypicIdempotent π σ hσ χ)) := by
  have := isIso_counit_app_image_isotypicIdempotent π j σ hσ χ hadd hc hfib
  exact ⟨(j)_!open[ModuleCat.{u + 1} Λ].mapIso
    (eF ≪≫ (upperStarImageIsotypicIdempotentIso π j π' j' sq σ hσ σ' hσ' hσσ' χ).symm) ≪≫
      asIso ((Etale.openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        _)⟩

end ExtensionByZero

end Langlands.AlgebraicGeometry
