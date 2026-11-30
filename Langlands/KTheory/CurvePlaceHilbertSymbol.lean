import Langlands.Global.CurvePlaceCompletionLocalField
import Langlands.KTheory.HilbertNormResidue

/-!
# Local Hilbert symbols of a global function field

Let `F` be a function field over a finite field `k` containing a primitive `n`-th root
of unity. For units `a b : Fˣ` and an actual place `v : AlgebraicCurve.Place k F`, the
local Hilbert symbol `curvePlaceHilbertSymbol hζ v a b` is an element of the global group
`rootsOfUnity n F`. Map `a` and `b` into the completion `curvePlaceCompletion v`, which
is a nonarchimedean local field by `curvePlaceCompletion_isNonarchimedeanLocalField`.
Evaluate the arithmetic Hilbert norm-residue symbol `hilbertNormResidue` there. Then
transport the value back along the isomorphism
`rootsOfUnity n F ≃* rootsOfUnity n (curvePlaceCompletion v)` induced by the completion
embedding.

The primitive root forces `n` to be nonzero in `F`, hence in `k`, hence in the residue
field of every place, since the places are trivial on `k`
(`curvePlaceResidueField_natCast_ne_zero`,
`curvePlaceCompletionResidueField_natCast_ne_zero`).

Moore, *Group extensions of p-adic and adelic linear groups* (1968), §7, p. 186
(`moore-1968-group-extensions`), identifies all local symbols of a global field with
values in the global roots of unity before stating the product formula. The arithmetic
convention, in which the first argument acts on a radical of the second, follows Milnor,
*Introduction to Algebraic K-Theory* (1971), Remarks 15.9–15.10, pp. 151–152
(`milnor-1971-introduction-algebraic-k-theory`).
-/

noncomputable section

universe u

open IsDedekindDomain ValuativeRel Langlands.Global
open Langlands.ClassFieldTheory.Local.Artin

namespace Langlands.KTheory

variable {k F : Type u} [Field k] [Field F] [Algebra k F] {n : ℕ} [NeZero n]

section Residue

/-- If `F` contains a primitive `n`-th root of unity, then `n` is nonzero in the residue
field of every place of `F` over `k`. -/
theorem curvePlaceResidueField_natCast_ne_zero (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) : (n : v.ResidueField) ≠ 0 := by
  obtain ⟨ζ, hζ⟩ := hζ
  have hF : (n : F) ≠ 0 := (((mem_primitiveRoots (NeZero.pos n)).mp hζ).neZero').out
  have hk : (n : k) ≠ 0 := by
    intro h
    apply hF
    rw [← map_natCast (algebraMap k F), h, map_zero]
  rw [← map_natCast (algebraMap k v.ResidueField)]
  exact (map_ne_zero (algebraMap k v.ResidueField)).mpr hk

/-- If `F` contains a primitive `n`-th root of unity, then `n` is nonzero in the residue
field `𝓀[curvePlaceCompletion v]` of the completion at every place `v` of `F` over `k`. -/
theorem curvePlaceCompletionResidueField_natCast_ne_zero (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) : (n : 𝓀[curvePlaceCompletion v]) ≠ 0 := by
  rw [← map_natCast (curvePlaceValuativeResidueEquiv v)]
  exact (map_ne_zero (curvePlaceValuativeResidueEquiv v)).mpr
    (curvePlaceResidueField_natCast_ne_zero hζ v)

end Residue

/-- The completion at a place contains a primitive `n`-th root of unity whenever `F`
does. -/
theorem primitiveRoots_curvePlaceCompletion_nonempty (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) : (primitiveRoots n (curvePlaceCompletion v)).Nonempty := by
  obtain ⟨ζ, hζ⟩ := hζ
  exact ⟨algebraMap F (curvePlaceCompletion v) ζ, (mem_primitiveRoots (NeZero.pos n)).mpr
    (((mem_primitiveRoots (NeZero.pos n)).mp hζ).map_of_injective
      (algebraMap F (curvePlaceCompletion v)).injective)⟩

/-- The isomorphism between the `n`-th roots of unity of `F` and of the completion at
`v`, given by the completion embedding. -/
def curvePlaceRootsOfUnityEquiv (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) :
    rootsOfUnity n F ≃* rootsOfUnity n (curvePlaceCompletion v) :=
  rootsOfUnityEquivOfPrimitiveRoots (algebraMap F (curvePlaceCompletion v)).injective hζ

/-- `curvePlaceRootsOfUnityEquiv hζ v` is given by the completion embedding. -/
theorem coe_curvePlaceRootsOfUnityEquiv_apply (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (η : rootsOfUnity n F) :
    ((curvePlaceRootsOfUnityEquiv hζ v η : (curvePlaceCompletion v)ˣ) :
        curvePlaceCompletion v) =
      algebraMap F (curvePlaceCompletion v) (η : Fˣ) :=
  val_rootsOfUnityEquivOfPrimitiveRoots_apply_coe _ _ η

/-- The completion embedding sends the preimage of a root of unity of the completion
under `curvePlaceRootsOfUnityEquiv hζ v` to that root of unity. -/
theorem algebraMap_curvePlaceRootsOfUnityEquiv_symm_apply
    (hζ : (primitiveRoots n F).Nonempty) (v : AlgebraicCurve.Place k F)
    (η : rootsOfUnity n (curvePlaceCompletion v)) :
    algebraMap F (curvePlaceCompletion v) ((curvePlaceRootsOfUnityEquiv hζ v).symm η : Fˣ) =
      (η : (curvePlaceCompletion v)ˣ) :=
  rootsOfUnityEquivOfPrimitiveRoots_symm_apply _ hζ η

variable [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- The local Hilbert symbol of `a` and `b` at the place `v`, with values in the global
roots of unity. It is the arithmetic Hilbert norm-residue symbol of the images of `a` and
`b` in the completion of `F` at `v`, carried back to `rootsOfUnity n F` by the inverse of
the isomorphism induced by the completion embedding. -/
def curvePlaceHilbertSymbol (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b : Fˣ) : rootsOfUnity n F :=
  (curvePlaceRootsOfUnityEquiv hζ v).symm
    (hilbertNormResidue (primitiveRoots_curvePlaceCompletion_nonempty hζ v)
      (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a)
      (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom b))

/-- The isomorphism induced by the completion embedding sends the local Hilbert symbol to
the Hilbert norm-residue symbol of the completed units. -/
theorem curvePlaceRootsOfUnityEquiv_curvePlaceHilbertSymbol
    (hζ : (primitiveRoots n F).Nonempty) (v : AlgebraicCurve.Place k F) (a b : Fˣ) :
    curvePlaceRootsOfUnityEquiv hζ v (curvePlaceHilbertSymbol hζ v a b) =
      hilbertNormResidue (primitiveRoots_curvePlaceCompletion_nonempty hζ v)
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a)
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom b) :=
  MulEquiv.apply_symm_apply _ _

/-- The completion embedding sends the local Hilbert symbol to the Hilbert norm-residue
symbol of the completed units. -/
theorem algebraMap_curvePlaceHilbertSymbol (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b : Fˣ) :
    algebraMap F (curvePlaceCompletion v) (curvePlaceHilbertSymbol hζ v a b : Fˣ) =
      (hilbertNormResidue (primitiveRoots_curvePlaceCompletion_nonempty hζ v)
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a)
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom b) :
          (curvePlaceCompletion v)ˣ) :=
  algebraMap_curvePlaceRootsOfUnityEquiv_symm_apply hζ v _

/-- The local Hilbert symbol is the only global root of unity whose image in the
completion is the Hilbert norm-residue symbol of the completed units. -/
theorem curvePlaceHilbertSymbol_eq_iff (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b : Fˣ) (η : rootsOfUnity n F) :
    curvePlaceHilbertSymbol hζ v a b = η ↔
      algebraMap F (curvePlaceCompletion v) (η : Fˣ) =
        (hilbertNormResidue (primitiveRoots_curvePlaceCompletion_nonempty hζ v)
          (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a)
          (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom b) :
            (curvePlaceCompletion v)ˣ) := by
  rw [← algebraMap_curvePlaceHilbertSymbol]
  constructor
  · rintro rfl
    rfl
  · intro h
    exact Subtype.ext (Units.ext ((algebraMap F _).injective h).symm)

/-- In a finite abelian extension `E` of the completion containing an `n`-th root `β` of
`b`, the image of the local Hilbert symbol is the quotient of the arithmetic Artin
conjugate of `β` under the completed unit `a` by `β`. -/
theorem algebraMap_curvePlaceHilbertSymbol_eq_div (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b : Fˣ) {E : Type*} [Field E]
    [Algebra (curvePlaceCompletion v) E] [FiniteDimensional (curvePlaceCompletion v) E]
    [IsAbelianGalois (curvePlaceCompletion v) E] {β : E}
    (hβ : β ^ n = algebraMap _ E (algebraMap F (curvePlaceCompletion v) (b : F))) :
    algebraMap _ E
        (algebraMap F (curvePlaceCompletion v) (curvePlaceHilbertSymbol hζ v a b : Fˣ)) =
      arithmeticFiniteArtin _ E
        (Units.map (algebraMap F (curvePlaceCompletion v)).toMonoidHom a) β / β := by
  rw [algebraMap_curvePlaceHilbertSymbol]
  exact algebraMap_hilbertNormResidue _ _ hβ

end Langlands.KTheory
