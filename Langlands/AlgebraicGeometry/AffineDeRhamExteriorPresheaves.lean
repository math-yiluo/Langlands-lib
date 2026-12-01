import Langlands.AlgebraicGeometry.AffineDeRhamExteriorPullback

/-! # Exterior form presheaves for the affine de Rham complex -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open KaehlerDifferential Langlands.Algebra

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

variable (R : Type u) [CommRing R]

/-- Degreewise exterior forms, covariantly functorial in the coefficient algebra. -/
def exteriorFormModules (n : ℕ) : CommAlgCat.{u} R ⥤ ModuleCat.{u} R where
  obj A := ModuleCat.of R (ExteriorForms R A n)
  map a := ModuleCat.ofHom (mapExteriorLinear a.hom n)
  map_id A := ModuleCat.hom_ext (mapExteriorLinear_id (R := R) (A := A) n)
  map_comp a b := ModuleCat.hom_ext (mapExteriorLinear_comp a.hom b.hom n)

/-- The first three exterior differentials as natural transformations. -/
def exteriorFormDifferential (n : ℕ) (hn : n ≤ 2) :
    exteriorFormModules R n ⟶ exteriorFormModules R (n + 1) where
  app A := ModuleCat.ofHom (dExterior R A n hn)
  naturality {_ _} a := ModuleCat.hom_ext (mapExteriorLinear_dExterior a.hom n hn).symm

lemma exteriorFormDifferential_comp (n : ℕ) (hn : n + 1 ≤ 2) :
    exteriorFormDifferential R n (by omega) ≫ exteriorFormDifferential R (n + 1) hn = 0 := by
  apply NatTrans.ext
  funext A
  apply ModuleCat.hom_ext
  change (dExterior R A (n + 1) hn).comp (dExterior R A n (by omega)) = 0
  apply LinearMap.ext_on_range (scaledDifferentialMonomial_span R A n)
  rintro ⟨a, v⟩
  change dExterior R A (n + 1) hn (dExterior R A n (by omega)
    (a • differentialMonomial R A n v)) = 0
  rw [dExterior_smul_monomial]
  rw [← one_smul A (differentialMonomial R A (n + 1) (Fin.cons a v)),
    dExterior_smul_monomial]
  change exteriorPower.ιMulti A (n + 1 + 1) _ = 0
  exact (exteriorPower.ιMulti A (n + 1 + 1)).map_coord_zero (i := 0) (by simp)

variable {R} {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))

/-- The presheaf on opens with values the exterior powers of the relative
Kähler modules of their section algebras. Its comparison with the de Rham
terms is used on affine opens. -/
abbrev exteriorForms (n : ℕ) : (Opens X)ᵒᵖ ⥤ ModuleCat.{u} R :=
  sectionAlgebras f ⋙ exteriorFormModules R n

/-- The homogeneous exterior differential on section algebras. -/
abbrev exteriorDifferential (n : ℕ) (hn : n ≤ 2) :
    exteriorForms f n ⟶ exteriorForms f (n + 1) :=
  Functor.whiskerLeft (sectionAlgebras f) (exteriorFormDifferential R n hn)

/-- Homogeneous degree zero is the function presheaf. -/
def exteriorFormsZeroIso : exteriorForms f 0 ≅ functions f :=
  NatIso.ofComponents
    (fun W => ((exteriorPower.zeroEquiv ((sectionAlgebras f).obj W)
      Ω[((sectionAlgebras f).obj W)⁄R]).restrictScalars R).toModuleIso)
    (fun {_ _} a => ModuleCat.hom_ext (LinearMap.ext fun x =>
      zeroEquiv_mapExterior ((sectionAlgebras f).map a).hom x))

/-- Homogeneous degree one is the Kähler differential presheaf. -/
def exteriorFormsOneIso : exteriorForms f 1 ≅ oneForms f :=
  NatIso.ofComponents
    (fun W => ((exteriorPower.oneEquiv ((sectionAlgebras f).obj W)
      Ω[((sectionAlgebras f).obj W)⁄R]).restrictScalars R).toModuleIso)
    (fun {_ _} a => ModuleCat.hom_ext (LinearMap.ext fun x =>
      oneEquiv_mapExterior ((sectionAlgebras f).map a).hom x))

/-- The comparison in degree two is the identity on the exterior square. -/
def exteriorFormsTwoIso : exteriorForms f 2 ≅ twoForms f :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun {W V} a => by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      apply ModuleCat.hom_ext
      ext x
      change mapExterior ((sectionAlgebras f).map a).hom 2 x = mapTwo ((sectionAlgebras f).map a).hom x
      rw [mapExterior_two])

/-- The comparison in degree three is the identity on the exterior cube. -/
def exteriorFormsThreeIso : exteriorForms f 3 ≅ threeForms f :=
  NatIso.ofComponents (fun _ => Iso.refl _)
    (fun {W V} a => by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
      apply ModuleCat.hom_ext
      ext x
      change mapExterior ((sectionAlgebras f).map a).hom 3 x = mapThree ((sectionAlgebras f).map a).hom x
      rw [mapExterior_three])

lemma exteriorDifferential_zero :
    exteriorDifferential f 0 (by decide) ≫ (exteriorFormsOneIso f).hom =
      (exteriorFormsZeroIso f).hom ≫ exteriorD0 f := by
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  ext x
  let A := (sectionAlgebras f).obj W
  let e := exteriorPower.oneEquiv A Ω[A⁄R]
  let d := dZero R A
  let c := exteriorPower.zeroEquiv A Ω[A⁄R]
  change e (e.symm (d (c x))) = d (c x)
  exact e.apply_symm_apply _

lemma exteriorDifferential_one :
    exteriorDifferential f 1 (by decide) ≫ (exteriorFormsTwoIso f).hom =
      (exteriorFormsOneIso f).hom ≫ exteriorD1 f := by
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  ext x
  let A := (sectionAlgebras f).obj W
  change dOne R A (exteriorPower.oneEquiv A Ω[A⁄R] x) =
    dOne R A (exteriorPower.oneEquiv A Ω[A⁄R] x)
  rfl

lemma exteriorDifferential_two :
    exteriorDifferential f 2 (by decide) ≫ (exteriorFormsThreeIso f).hom =
      (exteriorFormsTwoIso f).hom ≫ exteriorD2 f := by
  apply NatTrans.ext
  funext W
  apply ModuleCat.hom_ext
  ext x
  change dTwo R ((sectionAlgebras f).obj W) x = dTwo R ((sectionAlgebras f).obj W) x
  rfl

end Langlands.AlgebraicGeometry.AffineCechDeRham
