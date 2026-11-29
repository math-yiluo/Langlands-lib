import Langlands.Cohomology.ModuleComplex.TotalDegreeTwoComparison
import Mathlib.Algebra.Homology.TotalComplexSymmetry

/-! # Flipping the nonnegative total complex -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Cohomology.ModuleComplex

local notation "up" => ComplexShape.up ℕ

/-- The symmetry sign on nonnegative total cochains is `(-1)^(p*q)`. -/
instance totalComplexShapeSymmetryUpNat : TotalComplexShapeSymmetry up up up where
  symm p q := add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    rintro p _ rfl q
    change (-1 : ℤˣ) ^ (p * q) * 1 = _ * (-1 : ℤˣ) ^ ((p + 1) * q)
    rw [show ComplexShape.ε₂ up up up (q, p) = (-1 : ℤˣ) ^ q from rfl,
      mul_one, add_mul, one_mul, pow_add, ← mul_assoc, mul_comm ((-1 : ℤˣ) ^ q), mul_assoc,
      Int.units_mul_self, mul_one]
  σ_ε₂ := by
    rintro p q _ rfl
    change (-1 : ℤˣ) ^ (p * q) * _ = 1 * (-1 : ℤˣ) ^ (p * (q + 1))
    rw [show ComplexShape.ε₂ up up up (p, q) = (-1 : ℤˣ) ^ p from rfl,
      one_mul, mul_add, mul_one, pow_add]

variable {R : Type u} [CommRing R]
  {K L : HomologicalComplex₂ (ModuleCat.{u} R) up up} (a : K ⟶ L)

/-- Interchanging the two directions of a total complex is natural in
the morphism of bicomplexes. -/
lemma totalFlipIso_natural_upNat :
    HomologicalComplex₂.total.map ((HomologicalComplex₂.flipFunctor _ up up).map a) up ≫
        (L.totalFlipIso up).hom =
      (K.totalFlipIso up).hom ≫ HomologicalComplex₂.total.map a up := by
  ext n : 1
  apply HomologicalComplex₂.total.hom_ext
  intro q p h
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, HomologicalComplex₂.ιTotal_map_assoc]
  change (a.f p).f q ≫ L.flip.ιTotal up q p n h ≫ (L.totalFlipIso up).hom.f n =
    K.flip.ιTotal up q p n h ≫ (K.totalFlipIso up).hom.f n ≫ (HomologicalComplex₂.total.map a up).f n
  rw [HomologicalComplex₂.ιTotal_totalFlipIso_f_hom,
    HomologicalComplex₂.ιTotal_totalFlipIso_f_hom_assoc, Linear.comp_units_smul,
    Linear.units_smul_comp, HomologicalComplex₂.ιTotal_map]

/-- An isomorphism in row cohomology through degree two induces an
isomorphism in total degree two. -/
theorem quasiIsoAt_two_totalMap_of_rows
    (h : ∀ p q, q ≤ 2 → QuasiIsoAt
      (((HomologicalComplex₂.flipFunctor _ up up).map a).f p) q) :
    QuasiIsoAt (HomologicalComplex₂.total.map a up) 2 := by
  let a' := (HomologicalComplex₂.flipFunctor _ up up).map a
  let : QuasiIsoAt (HomologicalComplex₂.total.map a' up) 2 := quasiIsoAt_two_totalMap_of_columns a' h
  rw [← quasiIsoAt_iff_comp_left (K.totalFlipIso up).hom,
    ← totalFlipIso_natural_upNat, quasiIsoAt_iff_comp_right (HomologicalComplex₂.total.map a' up)
      (L.totalFlipIso up).hom]
  infer_instance

end Langlands.Cohomology.ModuleComplex
