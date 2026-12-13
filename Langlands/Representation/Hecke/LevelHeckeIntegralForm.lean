import Langlands.Shimura.LevelHeckeBasis

/-! # The integral form of a level Hecke algebra -/

noncomputable section

namespace Langlands.Shimura.LevelHecke

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : Type*) [CommRing R] (K : CompactOpenLevel G)

private def integralMapLinear : LevelHeckeAlgebra ℤ K.subgroup →ₗ[ℤ]
    LevelHeckeAlgebra R K.subgroup :=
  (heckeAlgebraBasis ℤ K).constr ℤ (heckeAlgebraBasis R K)

private theorem integralMapLinear_basis (i : DoubleCoset.Quotient (K.subgroup : Set G) K.subgroup) :
    integralMapLinear R K (heckeAlgebraBasis ℤ K i) = heckeAlgebraBasis R K i := by
  exact (heckeAlgebraBasis ℤ K).constr_basis ℤ (heckeAlgebraBasis R K) i

private theorem integralMapLinear_doubleCoset (g : G) :
    integralMapLinear R K (doubleCoset K g) = doubleCoset K g := by
  rw [← heckeAlgebraBasis_mk, integralMapLinear_basis, heckeAlgebraBasis_mk]

private theorem integralMapLinear_repr (a : LevelHeckeAlgebra ℤ K.subgroup)
    (i : DoubleCoset.Quotient (K.subgroup : Set G) K.subgroup) :
    (heckeAlgebraBasis R K).repr (integralMapLinear R K a) i =
      (((heckeAlgebraBasis ℤ K).repr a i : ℤ) : R) := by
  classical
  have he : (((heckeAlgebraBasis R K).coord i).restrictScalars ℤ).comp (integralMapLinear R K) =
      (Int.castRingHom R).toAddMonoidHom.toIntLinearMap.comp ((heckeAlgebraBasis ℤ K).coord i) := by
    apply (heckeAlgebraBasis ℤ K).ext
    intro j
    change (heckeAlgebraBasis R K).repr (integralMapLinear R K (heckeAlgebraBasis ℤ K j)) i =
      (((heckeAlgebraBasis ℤ K).repr (heckeAlgebraBasis ℤ K j) i : ℤ) : R)
    erw [integralMapLinear_basis R K j]
    simp only [Module.Basis.repr_self_apply, apply_ite Int.cast, Int.cast_one, Int.cast_zero]
  exact DFunLike.congr_fun he a

theorem heckeAlgebraBasis_repr_mul (g h x : G) :
    (heckeAlgebraBasis R K).repr (doubleCoset K g * doubleCoset K h)
        (DoubleCoset.mk K.subgroup K.subgroup x) =
      (heckeStructureConstant K K K g h x : R) :=
  heckeBasis_repr_heckeMul R K K K g h x

private theorem integralMapLinear_mul_doubleCoset (g h : G) :
    integralMapLinear R K (doubleCoset K g * doubleCoset K h) =
      doubleCoset K g * doubleCoset K h := by
  apply (heckeAlgebraBasis R K).repr.injective
  ext i
  rw [← DoubleCoset.out_eq' i, integralMapLinear_repr, heckeAlgebraBasis_repr_mul,
    heckeAlgebraBasis_repr_mul, Int.cast_natCast]

private theorem integralMapLinear_mul (a b : LevelHeckeAlgebra ℤ K.subgroup) :
    integralMapLinear R K (a * b) = integralMapLinear R K a * integralMapLinear R K b := by
  let f := integralMapLinear R K
  suffices f.comp (LinearMap.mulLeft ℤ a) = (LinearMap.mulLeft ℤ (f a)).comp f from
    DFunLike.congr_fun this b
  apply (heckeAlgebraBasis ℤ K).ext
  intro i
  let u := heckeAlgebraBasis ℤ K i
  suffices f.comp (LinearMap.mulRight ℤ u) = (LinearMap.mulRight ℤ (f u)).comp f from
    DFunLike.congr_fun this a
  apply (heckeAlgebraBasis ℤ K).ext
  intro j
  change integralMapLinear R K (heckeAlgebraBasis ℤ K j * heckeAlgebraBasis ℤ K i) =
    integralMapLinear R K (heckeAlgebraBasis ℤ K j) * integralMapLinear R K (heckeAlgebraBasis ℤ K i)
  rw [← DoubleCoset.out_eq' i, ← DoubleCoset.out_eq' j, heckeAlgebraBasis_mk,
    heckeAlgebraBasis_mk, integralMapLinear_mul_doubleCoset, integralMapLinear_doubleCoset,
    integralMapLinear_doubleCoset]

/-- Extend coefficients from the integral double-coset algebra. -/
def integralMap : LevelHeckeAlgebra ℤ K.subgroup →+* LevelHeckeAlgebra R K.subgroup :=
  { (integralMapLinear R K).toAddMonoidHom with
    map_one' := by
      change integralMapLinear R K 1 = 1
      simpa only [doubleCoset_one] using integralMapLinear_doubleCoset R K 1
    map_mul' := integralMapLinear_mul R K }

theorem integralMap_basis (i : DoubleCoset.Quotient (K.subgroup : Set G) K.subgroup) :
    integralMap R K (heckeAlgebraBasis ℤ K i) = heckeAlgebraBasis R K i :=
  integralMapLinear_basis R K i

theorem integralMap_repr (a : LevelHeckeAlgebra ℤ K.subgroup)
    (i : DoubleCoset.Quotient (K.subgroup : Set G) K.subgroup) :
    (heckeAlgebraBasis R K).repr (integralMap R K a) i =
      (((heckeAlgebraBasis ℤ K).repr a i : ℤ) : R) := integralMapLinear_repr R K a i

theorem integralMap_injective [CharZero R] : Function.Injective (integralMap R K) := by
  intro x y he
  apply (heckeAlgebraBasis ℤ K).repr.injective
  ext i
  apply Int.cast_injective (α := R)
  rw [← integralMap_repr, ← integralMap_repr, he]

end Langlands.Shimura.LevelHecke
