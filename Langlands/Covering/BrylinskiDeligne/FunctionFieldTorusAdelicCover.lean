import Langlands.Covering.BrylinskiDeligne.GlobalTorusAdelicCover
import Langlands.KTheory.FunctionFieldHilbertSteinberg
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # The adelic cover of a split torus over a function field

For a function field `F` over a finite field `k` containing a primitive `n`-th root of unity, a
split torus `T` over `F` and a bilinear form `D` on its cocharacter lattice, the tensor-symbol
covers of the groups `T(F_v)` attached to `D` and the local Hilbert symbols at all places `v` of
`F` have an adelic cover: a central extension by the group `μ_n(F)` of the restricted product of
the groups `T(F_v)`. By Hilbert reciprocity it splits canonically over `T(F)`, and the splitting
embeds `T(F)` in the adelic cover. -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj RestrictedProduct

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupTheory Langlands.KTheory Langlands.Global
open Langlands.GroupScheme.GaloisPointComparison

attribute [local instance] TorusSymbol.coefficientAction

section Structures

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

/-- The field structures of the completions of a function field at its places, as one family
indexed by the places. It is the instance found by type class resolution, under a name: used as
a local instance, it makes the family of field structures of the completions a constant. -/
@[reducible] def curvePlaceCompletionField (v : AlgebraicCurve.Place k F) :
    Field (curvePlaceCompletion v) :=
  inferInstance

/-- The structures of algebra over the function field of its completions at the places, as one
family indexed by the places. It is the instance found by type class resolution, under a
name. -/
@[reducible] def curvePlaceCompletionAlgebra (v : AlgebraicCurve.Place k F) :
    Algebra F (curvePlaceCompletion v) :=
  inferInstance

end Structures

attribute [local instance 2000] curvePlaceCompletionField curvePlaceCompletionAlgebra

variable (k : Type u) {F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} (hT : IsSplitTorus T.toGrp)
  (D : cocharacterLattice T →ₗ[ℤ] cocharacterLattice T →ₗ[ℤ] ℤ)

omit [Finite k] in
/-- A function field has a place: it has infinitely many. -/
theorem nonempty_curvePlace : Nonempty (AlgebraicCurve.Place k F) :=
  haveI := functionField_places_infinite k F
  inferInstance

section BaseChange

variable {k}

omit [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]

variable (T) in
/-- The base change of a commutative group scheme over a function field to the completion at a
place. -/
abbrev curvePlaceTorus (v : AlgebraicCurve.Place k F) :
    CommGroupScheme (Spec (CommRingCat.of (curvePlaceCompletion v))) :=
  localTorus curvePlaceCompletion T v

variable (T) in
/-- The torus at `v` is the scalar extension of `T` to the completion at `v`. -/
theorem curvePlaceTorus_eq (v : AlgebraicCurve.Place k F) :
    curvePlaceTorus T v = TorusSymbol.baseChangeTorus F (curvePlaceCompletion v) T :=
  localTorus_eq curvePlaceCompletion T v

include hT in
/-- The base change of a split torus to the completion at a place is a split torus. -/
theorem isSplitTorus_curvePlaceTorus (v : AlgebraicCurve.Place k F) :
    IsSplitTorus (curvePlaceTorus T v).toGrp :=
  isSplitTorus_localTorus curvePlaceCompletion hT v

/-- The identification of the cocharacter lattice of a split torus over a function field with
that of its base change to the completion at a place. -/
abbrev curvePlaceCocharacter (v : AlgebraicCurve.Place k F) :
    cocharacterLattice T ≃ₗ[ℤ] cocharacterLattice (curvePlaceTorus T v) :=
  localCocharacter curvePlaceCompletion hT v

/-- A bilinear form on the cocharacter lattice of a split torus over a function field, carried
to the cocharacter lattice of the base change to the completion at a place. -/
abbrev curvePlaceForm (v : AlgebraicCurve.Place k F) :
    cocharacterLattice (curvePlaceTorus T v) →ₗ[ℤ] cocharacterLattice (curvePlaceTorus T v) →ₗ[ℤ]
      ℤ :=
  localForm curvePlaceCompletion hT D v

/-- The local form at `v` is the transport of `D` to the completed cocharacter lattice. -/
theorem curvePlaceForm_eq (v : AlgebraicCurve.Place k F) :
    curvePlaceForm hT D v = TorusSymbol.baseChangeForm (curvePlaceCompletion v) hT D :=
  localForm_eq curvePlaceCompletion hT D v

/-- The form carried to the completion at a place takes on the images of two cocharacters the
value of the form on them. -/
theorem curvePlaceForm_curvePlaceCocharacter (v : AlgebraicCurve.Place k F)
    (y z : cocharacterLattice T) :
    curvePlaceForm hT D v (curvePlaceCocharacter hT v y) (curvePlaceCocharacter hT v z) = D y z :=
  localForm_localCocharacter curvePlaceCompletion hT D v y z

end BaseChange

variable {k} in
/-- **The local cover at a place** of the points of a split torus over a function field: the
tensor-symbol cover of `T(F_v)` attached to the bilinear form and the Hilbert symbol at `v`, a
central extension of `T(F_v)` by `μ_n(F)`. -/
abbrev FunctionFieldTorusLocalCover (v : AlgebraicCurve.Place k F) : Type _ :=
  GlobalTorusLocalCover (Fv := curvePlaceCompletion) (curvePlaceSteinbergSymbol hζ) hT D v

variable (T) in
/-- **The adelic points of a split torus over a function field**: the restricted product over
all places of the groups `T(F_v)`, relative to the subgroups generated by the cocharacter values
on the local units. -/
abbrev FunctionFieldTorusAdelicPoints : Type _ :=
  GlobalTorusAdelicPoints (Fv := curvePlaceCompletion) (curvePlaceUnits (k := k) (F := F)) T

/-- **The adelic cover of a split torus over a function field** attached to a bilinear form on
the cocharacter lattice and the Hilbert symbols of degree `n` at all places. -/
abbrev FunctionFieldTorusAdelicCover : Type _ :=
  GlobalTorusAdelicCover (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) hT D

/-- **The adelic cover of a split torus over a function field as a group extension** of the
adelic points by the group `μ_n(F)`. -/
def functionFieldTorusAdelicCoverExtension :
    GroupExtension (rootsOfUnity n F) (FunctionFieldTorusAdelicCover k hζ hT D)
      (FunctionFieldTorusAdelicPoints k T) :=
  globalTorusAdelicCoverExtension (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) hT D

/-- The adelic cover of a split torus over a function field is a central extension. -/
theorem functionFieldTorusAdelicCoverExtension_central :
    (functionFieldTorusAdelicCoverExtension k hζ hT D).inl.range ≤
      Subgroup.center (FunctionFieldTorusAdelicCover k hζ hT D) :=
  globalTorusAdelicCoverExtension_central (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ)
    curvePlaceUnits (eventually_curvePlaceSteinbergSymbol_units hζ) hT D

section Local

variable {k}

/-- The homomorphism from the local cover at a place, the tensor-symbol cover of `T(F_v)`
attached to the Hilbert symbol at `v`, to the adelic cover. -/
def functionFieldTorusCoverOfLocal (v : AlgebraicCurve.Place k F) :
    FunctionFieldTorusLocalCover hζ hT D v →* FunctionFieldTorusAdelicCover k hζ hT D :=
  globalTorusCoverOfLocal (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) hT D v

/-- The map from the local cover at a place to the adelic cover is the identity on the kernels
`μ_n(F)`. -/
theorem functionFieldTorusCoverOfLocal_inclusion (v : AlgebraicCurve.Place k F)
    (a : rootsOfUnity n F) :
    functionFieldTorusCoverOfLocal hζ hT D v
        (TorusSymbol.inclusion (isSplitTorus_curvePlaceTorus hT v)
          (curvePlaceForm hT D v) (curvePlaceSteinbergSymbol hζ v).toPairing a) =
      (functionFieldTorusAdelicCoverExtension k hζ hT D).inl a :=
  globalTorusCoverOfLocal_inclusion (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) hT D v a

/-- **The local covers embed in the adelic cover.** -/
theorem functionFieldTorusCoverOfLocal_injective (v : AlgebraicCurve.Place k F) :
    Function.Injective (functionFieldTorusCoverOfLocal hζ hT D v) :=
  globalTorusCoverOfLocal_injective (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) hT D v

/-- The images of the local covers at two distinct places commute in the adelic cover. -/
theorem functionFieldTorusCoverOfLocal_commute {v v' : AlgebraicCurve.Place k F} (hvv' : v ≠ v')
    (t : FunctionFieldTorusLocalCover hζ hT D v) (t' : FunctionFieldTorusLocalCover hζ hT D v') :
    Commute (functionFieldTorusCoverOfLocal hζ hT D v t)
      (functionFieldTorusCoverOfLocal hζ hT D v' t') :=
  globalTorusCoverOfLocal_commute (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) hT D hvv' t t'

end Local

section Rational

/-- **The diagonal embedding of `T(F)` in the adelic points**: the family of the scalar
extensions `T(F) → T(F_v)`. -/
def functionFieldTorusDiagonal : rationalPoints T.toGrp →* FunctionFieldTorusAdelicPoints k T :=
  globalTorusDiagonal (Fv := curvePlaceCompletion) (curvePlaceUnits (k := k) (F := F))
    eventually_units_map_mem_curvePlaceUnits hT

variable {k} in
/-- The component at `v` of the diagonal image of a point of `T(F)` is its scalar extension to
`F_v`. -/
theorem functionFieldTorusDiagonal_apply (x : rationalPoints T.toGrp)
    (v : AlgebraicCurve.Place k F) :
    functionFieldTorusDiagonal k hT x v = rationalExtend F (curvePlaceCompletion v) T.toGrp x :=
  globalTorusDiagonal_apply (Fv := curvePlaceCompletion) (curvePlaceUnits (k := k) (F := F))
    eventually_units_map_mem_curvePlaceUnits hT x v

/-- The diagonal map of `T(F)` to the adelic points is injective: a function field has a place,
and already the scalar extension to one completion is injective. -/
theorem functionFieldTorusDiagonal_injective :
    Function.Injective (functionFieldTorusDiagonal k hT) :=
  haveI := nonempty_curvePlace k (F := F)
  globalTorusDiagonal_injective (Fv := curvePlaceCompletion) (curvePlaceUnits (k := k) (F := F))
    eventually_units_map_mem_curvePlaceUnits hT

/-- **The splitting of the adelic cover over `T(F)`.** By Hilbert reciprocity the diagonal map
of the cover of `T(F)` by `K₂(F)` to the adelic cover factors through `T(F)`. -/
def functionFieldTorusRationalLift :
    rationalPoints T.toGrp →* FunctionFieldTorusAdelicCover k hζ hT D :=
  globalTorusRationalLift (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) eventually_units_map_mem_curvePlaceUnits
    (finprod_curvePlaceSteinbergSymbol hζ) hT D

/-- **The splitting lies over the diagonal embedding** of `T(F)` in the adelic points. -/
theorem functionFieldTorusAdelicCoverExtension_rightHom_rationalLift
    (x : rationalPoints T.toGrp) :
    (functionFieldTorusAdelicCoverExtension k hζ hT D).rightHom
        (functionFieldTorusRationalLift k hζ hT D x) =
      functionFieldTorusDiagonal k hT x :=
  globalTorusAdelicCoverExtension_rightHom_rationalLift (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ)
    curvePlaceUnits (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits (finprod_curvePlaceSteinbergSymbol hζ) hT D x

variable {k} in
/-- The component at `v` of the projection of the lift of a point of `T(F)` is its scalar
extension to `F_v`. -/
theorem functionFieldTorusAdelicCoverExtension_rightHom_rationalLift_apply
    (x : rationalPoints T.toGrp) (v : AlgebraicCurve.Place k F) :
    (functionFieldTorusAdelicCoverExtension k hζ hT D).rightHom
        (functionFieldTorusRationalLift k hζ hT D x) v =
      rationalExtend F (curvePlaceCompletion v) T.toGrp x :=
  globalTorusAdelicCoverExtension_rightHom_rationalLift_apply (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol hζ)
    curvePlaceUnits (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits (finprod_curvePlaceSteinbergSymbol hζ) hT D x v

/-- **`T(F)` embeds in the adelic cover**: the splitting is injective. -/
theorem functionFieldTorusRationalLift_injective :
    Function.Injective (functionFieldTorusRationalLift k hζ hT D) :=
  haveI := nonempty_curvePlace k (F := F)
  globalTorusRationalLift_injective (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) eventually_units_map_mem_curvePlaceUnits
    (finprod_curvePlaceSteinbergSymbol hζ) hT D

variable {k} in
/-- The change of field from the cover of `T(F)` by `K₂(F)` to the local cover at a place. On
the kernels it is the homomorphism `K₂(F) → μ_n(F)` induced by the Hilbert symbol at `v`. -/
def functionFieldTorusLocalMap (v : AlgebraicCurve.Place k F) :
    TorusSymbol.Extension hT D (MilnorK2.symbol F).toPairing →*
      FunctionFieldTorusLocalCover hζ hT D v :=
  globalTorusLocalMap (Fv := curvePlaceCompletion) (curvePlaceSteinbergSymbol hζ) hT D v

variable {k} in
/-- On the kernels the change of field to the local cover at `v` is the homomorphism
`K₂(F) → μ_n(F)` induced by the Hilbert symbol at `v`. -/
theorem functionFieldTorusLocalMap_inclusion (v : AlgebraicCurve.Place k F) (α : MilnorK2 F) :
    functionFieldTorusLocalMap hζ hT D v
        (TorusSymbol.inclusion hT D (MilnorK2.symbol F).toPairing α) =
      TorusSymbol.inclusion (isSplitTorus_curvePlaceTorus hT v)
        (curvePlaceForm hT D v) (curvePlaceSteinbergSymbol hζ v).toPairing
        (localSymbolMap (curvePlaceSteinbergSymbol hζ)
          (fun v => algebraMap F (curvePlaceCompletion v)) v α) :=
  globalTorusLocalMap_inclusion (Fv := curvePlaceCompletion) (curvePlaceSteinbergSymbol hζ) hT D v α

variable {k} in
/-- The change of field to the local cover at `v` lies over the scalar extension
`T(F) → T(F_v)` of rational points. -/
theorem projection_functionFieldTorusLocalMap (v : AlgebraicCurve.Place k F)
    (t : TorusSymbol.Extension hT D (MilnorK2.symbol F).toPairing) :
    TorusSymbol.projection (isSplitTorus_curvePlaceTorus hT v)
        (curvePlaceForm hT D v) (curvePlaceSteinbergSymbol hζ v).toPairing
        (functionFieldTorusLocalMap hζ hT D v t) =
      rationalExtend F (curvePlaceCompletion v) T.toGrp
        (TorusSymbol.projection hT D (MilnorK2.symbol F).toPairing t) :=
  projection_globalTorusLocalMap (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol hζ) hT D v t

/-- An element of the cover of `T(F)` by `K₂(F)` maps into the lift of the local unit values
at almost all places. -/
theorem eventually_functionFieldTorusLocalMap_mem_unitLift
    (t : TorusSymbol.Extension hT D (MilnorK2.symbol F).toPairing) :
    ∀ᶠ v : AlgebraicCurve.Place k F in cofinite,
      functionFieldTorusLocalMap hζ hT D v t ∈
        unitLift (isSplitTorus_curvePlaceTorus hT v)
          (curvePlaceForm hT D v) (curvePlaceSteinbergSymbol hζ v).toPairing
          (curvePlaceUnits v) :=
  eventually_globalTorusLocalMap_mem_unitLift (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ)
    curvePlaceUnits (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits hT D t

/-- **The diagonal map of the cover of `T(F)` by `K₂(F)` to the adelic cover**: the class of
the family of the local images at all places. -/
def functionFieldTorusK2Diagonal :
    TorusSymbol.Extension hT D (MilnorK2.symbol F).toPairing →*
      FunctionFieldTorusAdelicCover k hζ hT D :=
  globalTorusK2Diagonal (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) eventually_units_map_mem_curvePlaceUnits
    hT D

/-- **The diagonal map factors through the splitting**: an element of the cover of `T(F)` by
`K₂(F)` and its image in `T(F)` have the same image in the adelic cover. -/
theorem functionFieldTorusRationalLift_projection
    (t : TorusSymbol.Extension hT D (MilnorK2.symbol F).toPairing) :
    functionFieldTorusRationalLift k hζ hT D
        (TorusSymbol.projection hT D (MilnorK2.symbol F).toPairing t) =
      functionFieldTorusK2Diagonal k hζ hT D t :=
  globalTorusRationalLift_projection (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) eventually_units_map_mem_curvePlaceUnits
    (finprod_curvePlaceSteinbergSymbol hζ) hT D t

/-- **The diagonal map is trivial on `K₂(F)`**, by Hilbert reciprocity. -/
theorem functionFieldTorusK2Diagonal_inclusion (α : MilnorK2 F) :
    functionFieldTorusK2Diagonal k hζ hT D
        (TorusSymbol.inclusion hT D (MilnorK2.symbol F).toPairing α) = 1 :=
  globalTorusK2Diagonal_inclusion (Fv := curvePlaceCompletion)
    (curvePlaceSteinbergSymbol (k := k) hζ) curvePlaceUnits
    (eventually_curvePlaceSteinbergSymbol_units hζ) eventually_units_map_mem_curvePlaceUnits
    (finprod_curvePlaceSteinbergSymbol hζ) hT D α

end Rational

end Langlands.Covering.BrylinskiDeligne
