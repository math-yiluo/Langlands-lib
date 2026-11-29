import Langlands.Correspondence.Laumon.GmConstantSheaves
import Langlands.Correspondence.Laumon.TameCovers

/-!
# Morphisms to the punctured line from units

A morphism from a scheme `X` to `𝔾_m = gmOpen k` over a field `k` is the same as a morphism
`X ⟶ Spec k` together with a unit of `Γ(X, 𝒪)`, the pullback of the coordinate. This module
constructs the morphism attached to such a pair (`gmUnitHom`), proves that a morphism to `𝔾_m`
is determined by its structure morphism and the pullback of the coordinate (`gm_hom_ext`), and
gives the special case of morphisms from the spectrum of a ring (`gmSpecHom`). It computes the
structure morphism and the coordinate of the map `puncturedEndToGm` of a punctured end trait.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k]

section Hom

variable {X : Scheme.{u}}

/-- A morphism to the affine line that pulls the coordinate back to a unit factors through
`𝔾_m`. -/
theorem range_subset_range_gmι_of_isUnit (g : X ⟶ affineLine k)
    (h : IsUnit (g.appTop (lineCoordinate k))) : Set.range g ⊆ Set.range (gmOpen k).ι := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Opens.range_ι, SetLike.mem_coe]
  have h1 : g ⁻¹ᵁ gmOpen k = ⊤ := by
    rw [gmOpen, Scheme.preimage_basicOpen_top]
    exact Scheme.basicOpen_of_isUnit _ h
  have h2 : x ∈ g ⁻¹ᵁ gmOpen k := by
    rw [h1]
    trivial
  exact h2

/-- The morphism `X ⟶ 𝔾_m` with structure morphism `f : X ⟶ Spec k` that pulls the coordinate
back to the unit `a`. -/
def gmUnitHom (f : X ⟶ Spec (.of k)) (a : Γ(X, ⊤)) (ha : IsUnit a) : X ⟶ gmOpen k :=
  IsOpenImmersion.lift (gmOpen k).ι (AffineSpace.homOfVector f fun _ => a)
    (range_subset_range_gmι_of_isUnit k _ (by
      rw [lineCoordinate, AffineSpace.homOfVector_appTop_coord]
      exact ha))

variable {k}

@[reassoc]
theorem gmUnitHom_ι (f : X ⟶ Spec (.of k)) (a : Γ(X, ⊤)) (ha : IsUnit a) :
    gmUnitHom k f a ha ≫ (gmOpen k).ι = AffineSpace.homOfVector f fun _ => a :=
  IsOpenImmersion.lift_fac _ _ _

@[reassoc (attr := simp)]
theorem gmUnitHom_comp_gmStructure (f : X ⟶ Spec (.of k)) (a : Γ(X, ⊤)) (ha : IsUnit a) :
    gmUnitHom k f a ha ≫ gmStructure k = f := by
  rw [gmStructure, ← Category.assoc, gmUnitHom_ι, AffineSpace.homOfVector_over]

@[simp]
theorem gmUnitHom_appTop_gmCoordinate (f : X ⟶ Spec (.of k)) (a : Γ(X, ⊤)) (ha : IsUnit a) :
    (gmUnitHom k f a ha).appTop (gmCoordinate k) = a := by
  rw [gmCoordinate, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, gmUnitHom_ι,
    lineCoordinate, AffineSpace.homOfVector_appTop_coord]

/-- A morphism to `𝔾_m` is determined by its structure morphism and the pullback of the
coordinate. -/
theorem gm_hom_ext {g h : X ⟶ gmOpen k} (h₁ : g ≫ gmStructure k = h ≫ gmStructure k)
    (h₂ : g.appTop (gmCoordinate k) = h.appTop (gmCoordinate k)) : g = h := by
  rw [← cancel_mono (gmOpen k).ι]
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc]
    exact h₁
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    exact h₂

/-- Every morphism to `𝔾_m` is the morphism attached to its structure morphism and the pullback
of the coordinate. -/
theorem eq_gmUnitHom_self (g : X ⟶ gmOpen k) :
    g = gmUnitHom k (g ≫ gmStructure k) (g.appTop (gmCoordinate k))
      ((gmCoordinate_isUnit k).map g.appTop.hom) :=
  gm_hom_ext (by rw [gmUnitHom_comp_gmStructure]) (by rw [gmUnitHom_appTop_gmCoordinate])

/-- Composition of a morphism with the morphism attached to a unit. -/
theorem comp_gmUnitHom {X' : Scheme.{u}} (g : X' ⟶ X) (f : X ⟶ Spec (.of k)) (a : Γ(X, ⊤))
    (ha : IsUnit a) :
    g ≫ gmUnitHom k f a ha = gmUnitHom k (g ≫ f) (g.appTop a) (ha.map g.appTop.hom) :=
  gm_hom_ext (by rw [Category.assoc, gmUnitHom_comp_gmStructure, gmUnitHom_comp_gmStructure])
    (by rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmUnitHom_appTop_gmCoordinate,
      gmUnitHom_appTop_gmCoordinate])

end Hom

section Spec

variable {k} {A B : Type u} [CommRing A] [CommRing B]

/-- The morphism `Spec A ⟶ 𝔾_m` attached to a ring homomorphism `φ : k →+* A` and a unit `a` of
`A`: on functions it is `φ` on the constants and sends the coordinate to `a`. -/
def gmSpecHom (φ : k →+* A) (a : Aˣ) : Spec (.of A) ⟶ gmOpen k :=
  gmUnitHom k (Spec.map (CommRingCat.ofHom φ)) ((Scheme.ΓSpecIso (.of A)).inv (a : A))
    (a.isUnit.map (Scheme.ΓSpecIso (.of A)).inv.hom)

@[reassoc (attr := simp)]
theorem gmSpecHom_comp_gmStructure (φ : k →+* A) (a : Aˣ) :
    gmSpecHom φ a ≫ gmStructure k = Spec.map (CommRingCat.ofHom φ) :=
  gmUnitHom_comp_gmStructure _ _ _

@[simp]
theorem gmSpecHom_appTop_gmCoordinate (φ : k →+* A) (a : Aˣ) :
    (gmSpecHom φ a).appTop (gmCoordinate k) = (Scheme.ΓSpecIso (.of A)).inv (a : A) :=
  gmUnitHom_appTop_gmCoordinate _ _ _

/-- Composition of `Spec` of a ring homomorphism with the morphism attached to a unit. -/
theorem specMap_comp_gmSpecHom (ψ : A →+* B) (φ : k →+* A) (a : Aˣ) :
    Spec.map (CommRingCat.ofHom ψ) ≫ gmSpecHom φ a = gmSpecHom (ψ.comp φ) (Units.map ψ a) := by
  refine gm_hom_ext ?_ ?_
  · rw [Category.assoc, gmSpecHom_comp_gmStructure, gmSpecHom_comp_gmStructure, ← Spec.map_comp]
    rfl
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmSpecHom_appTop_gmCoordinate,
      gmSpecHom_appTop_gmCoordinate, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      CommRingCat.comp_apply]
    rfl

/-- If the morphisms `Spec A ⟶ 𝔾_m` attached to two homomorphisms and two units are equal, the
homomorphisms are equal and the units are equal. -/
theorem gmSpecHom_injective {φ φ' : k →+* A} {a a' : Aˣ} (h : gmSpecHom φ a = gmSpecHom φ' a') :
    φ = φ' ∧ a = a' := by
  constructor
  · have h1 := congrArg (· ≫ gmStructure k) h
    simp only [gmSpecHom_comp_gmStructure] at h1
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective h1)
  · have h2 := congrArg (fun g => g.appTop (gmCoordinate k)) h
    simp only [gmSpecHom_appTop_gmCoordinate] at h2
    have h3 := congrArg (Scheme.ΓSpecIso (.of A)).hom h2
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Iso.inv_hom_id] at h3
    exact Units.ext h3

/-- Every morphism `Spec A ⟶ 𝔾_m` is attached to a homomorphism and a unit. -/
theorem exists_eq_gmSpecHom (g : Spec (.of A) ⟶ gmOpen k) :
    ∃ (φ : k →+* A) (a : Aˣ), g = gmSpecHom φ a := by
  have hu : IsUnit ((Scheme.ΓSpecIso (.of A)).hom (g.appTop (gmCoordinate k))) :=
    ((gmCoordinate_isUnit k).map g.appTop.hom).map (Scheme.ΓSpecIso (.of A)).hom.hom
  refine ⟨(Spec.preimage (g ≫ gmStructure k)).hom, hu.unit, gm_hom_ext ?_ ?_⟩
  · rw [gmSpecHom_comp_gmStructure]
    exact (Spec.map_preimage _).symm
  · rw [gmSpecHom_appTop_gmCoordinate, IsUnit.unit_spec, ← CommRingCat.comp_apply,
      Iso.hom_inv_id]
    rfl

end Spec

section End

/-- The inverse of `affineLine.isoSpecPolynomial` pulls the coordinate of the affine line back to
the section corresponding to `X` in `k[X]`. -/
theorem lineCoordinate_pullback_isoSpecPolynomial_inv :
    (affineLine.isoSpecPolynomial k).inv.appTop (lineCoordinate k) =
      (Scheme.ΓSpecIso (.of k[X])).inv Polynomial.X := by
  rw [affineLine.isoSpecPolynomial_inv, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    lineCoordinate, AffineSpace.SpecIso_inv_appTop_coord, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  congr 1
  simp

/-- The coordinate of `𝔾_m` pulls back along the punctured end trait at `e` to `t ^ ε`. -/
theorem puncturedEndToGm_appTop_gmCoordinate (e : FourierEnd) :
    (puncturedEndToGm k e).appTop (gmCoordinate k) =
      (Scheme.ΓSpecIso (.of (endField k))).inv (endLineCoordinate k e) := by
  rw [gmCoordinate, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, puncturedEndToGm,
    IsOpenImmersion.lift_fac, puncturedEndToLine, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    lineCoordinate_pullback_isoSpecPolynomial_inv, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
  simp

end End

end Langlands.Henniart.Laumon
