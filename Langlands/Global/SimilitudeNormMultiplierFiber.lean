import Langlands.Global.SimilitudeNormMultiplierCharacter

/-! # Parametrizing the multiplier-one fiber by the exponent-zero torus -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.CentralSimple Langlands.GroupScheme Langlands.ReducedNorm Langlands.Shimura
open Langlands.GroupScheme.SU3Root (conjugation)
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.CentralSimple.UnitaryPoints

variable (k F E : Type u) [Field k] [Field F] [Field E] [Algebra k F] [Algebra F E]
  [FiniteDimensional k F] [FiniteDimensional F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

local notation "Base" => Spec (CommRingCat.of k)
local notation "D" => restrictedNormMultiplierGroupScheme k F E
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

/-- Send the norm-one center unit to the same unit with trivial multiplier. -/
def normMultiplierFiberMap (R : Type u) [CommRing R] [Algebra k R] (n : ℕ) :
    restrictedNormMultiplierTarget k F E R 0 →* restrictedNormMultiplierTarget k F E R n where
  toFun x := ⟨(x.1.1, 1), by
    have hx := (mem_restrictedNormMultiplierTarget k F E R 0 x.1).mp x.2
    apply (mem_restrictedNormMultiplierTarget k F E R n _).mpr
    simpa only [map_one, one_pow, pow_zero] using hx⟩
  map_one' := rfl
  map_mul' x y := Subtype.ext (Prod.ext rfl (one_mul (1 : Rˣ)).symm)

private abbrev fiberSections (T : Over Base) : CommAlgCat (CommRingCat.of k) :=
  ((algΓ (CommRingCat.of k)).obj T).unop

private def fiberPoint (n : ℕ) (T : Over Base) : (T ⟶ (D 0).X) →* (T ⟶ (D n).X) :=
  (restrictedNormMultiplierPointsEquiv k F E n T).symm.toMonoidHom.comp
    ((normMultiplierFiberMap k F E (fiberSections k T) n).comp
      (restrictedNormMultiplierPointsEquiv k F E 0 T).toMonoidHom)

private theorem fiberPoint_apply (n : ℕ) (T : Over Base) (x : T ⟶ (D 0).X) :
    restrictedNormMultiplierPointsEquiv k F E n T (fiberPoint k F E n T x) =
      normMultiplierFiberMap k F E (fiberSections k T) n (restrictedNormMultiplierPointsEquiv k F E 0 T x) :=
  MulEquiv.apply_symm_apply _ _

private theorem fiberPoint_naturality (n : ℕ) {T T' : Over Base} (a : T' ⟶ T)
    (x : T ⟶ (D 0).X) :
    fiberPoint k F E n T' (a ≫ x) = a ≫ fiberPoint k F E n T x := by
  apply (restrictedNormMultiplierPointsEquiv k F E n T').injective
  rw [fiberPoint_apply, restrictedNormMultiplierPointsEquiv_naturality,
    restrictedNormMultiplierPointsEquiv_naturality, fiberPoint_apply]
  apply Subtype.ext
  refine Prod.ext rfl ?_
  exact (map_one (Units.map (((algΓ (CommRingCat.of k)).map a).unop.hom.toMonoidHom))).symm

/-- The exponent-zero group maps onto the kernel of the multiplier character. -/
def normMultiplierFiberHom (n : ℕ) : D 0 ⟶ D n :=
  homOfPoints (fiberPoint k F E n) (fiberPoint_naturality k F E n)

/-- A point has trivial multiplier precisely if it lifts to the exponent-zero group. -/
theorem normMultiplierFiberHom_range (n : ℕ) (T : Over Base) (x : T ⟶ (D n).X) :
    (∃ y : T ⟶ (D 0).X, y ≫ (normMultiplierFiberHom k F E n).hom.hom = x) ↔
      x ≫ (restrictedNormMultiplierCharacter k F E n).hom.hom = 1 := by
  rw [← (Gm.pointsEquiv Base T).injective.eq_iff, restrictedNormMultiplierCharacter_points, map_one]
  let u := restrictedNormMultiplierPointsEquiv k F E n T x
  constructor
  · rintro ⟨y,rfl⟩
    rw [normMultiplierFiberHom,comp_homOfPoints,fiberPoint_apply]
    rfl
  · intro h
    change u.1.2 = 1 at h
    have hmem := (mem_restrictedNormMultiplierTarget k F E (fiberSections k T) n _).mp u.2
    rw [h, map_one,map_one,one_pow] at hmem
    let v : restrictedNormMultiplierTarget k F E (fiberSections k T) 0 :=
      ⟨u.1,(mem_restrictedNormMultiplierTarget k F E (fiberSections k T) 0 _).mpr
        (by rw [pow_zero]; exact hmem)⟩
    refine ⟨(restrictedNormMultiplierPointsEquiv k F E 0 T).symm v, ?_⟩
    apply (restrictedNormMultiplierPointsEquiv k F E n T).injective
    rw [normMultiplierFiberHom,comp_homOfPoints,fiberPoint_apply,MulEquiv.apply_symm_apply]
    exact Subtype.ext (Prod.ext rfl h.symm)

end Langlands.CentralSimple.UnitaryPoints
