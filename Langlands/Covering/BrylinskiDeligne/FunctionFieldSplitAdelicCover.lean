import Langlands.Covering.BrylinskiDeligne.SplitAdelicCover
import Langlands.Covering.BrylinskiDeligne.FunctionFieldTorusAdelicCover
import Langlands.Covering.KazhdanPatterson.KPCurveAdelicCover

/-! # The adelic cover of a split reductive group over a function field

Let `F` be a function field over a finite field `k` containing a primitive `n`-th root of unity
and `S` a cover of the rational points `G(F)` of a pinned split connected reductive group by
`K₂(F)` (`SplitK2Cover.SteinbergTorusCover`). This module specializes
`Langlands.Covering.BrylinskiDeligne.SplitAdelicCover` to the places of `F`: the completions
`F_v`, the Hilbert symbols of degree `n` with values in `μ_n(F)` (`curvePlaceSteinbergSymbol`),
the valuation rings (`kpCurveIntegralRings`) and the local units (`curvePlaceUnits`).

* `IntegralLiftStatement`: for every such cover and every family of local data at the places,
  almost all integral subgroups of the local covers meet `μ_n(F)` trivially. This module
  states it and does not prove it.
* Given this statement: the adelic cover `Cover k hζ L hI`, a central extension of the
  restricted product of the groups `G(F_v)` by `μ_n(F)`, the inclusions of the local covers,
  the diagonal homomorphism, and the splitting `rationalLift` over `G(F)`, obtained from
  Hilbert reciprocity (`finprod_curvePlaceSteinbergSymbol`). It lies over the diagonal of
  `G(F)`, is the only homomorphism through which the diagonal homomorphism factors, and is
  injective.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory Langlands.Global
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.KazhdanPatterson (kpCurveIntegralRings)
open scoped CategoryTheory.MonObj RestrictedProduct

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

attribute [local instance 2000] Langlands.Covering.BrylinskiDeligne.curvePlaceCompletionField
  Langlands.Covering.BrylinskiDeligne.curvePlaceCompletionAlgebra

namespace Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover

open SplitK2Cover SplitAdelicCover

/-- Every element of a function field lies in the valuation ring of the completion at almost all
places. -/
theorem eventually_algebraMap_mem_integralRings {k F : Type u} [Field k] [Field F] [Algebra k F]
    [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
    (t : F) :
    ∀ᶠ v : AlgebraicCurve.Place k F in cofinite,
      algebraMap F (curvePlaceCompletion v) t ∈ kpCurveIntegralRings v :=
  (curvePlaceAdeleDiagonal k F t).2

/-- **Integrality of the local covers at almost all places.** For every function field `F` over
a finite field `k` containing a primitive `n`-th root of unity, every cover `S` of `G(F)` by
`K₂(F)` and every family `L` of local data of `S` at the places of `F`, for almost all places
`v` the integral subgroup of the local cover at `v` (attached to the Hilbert symbol of degree
`n`, the valuation ring and the local units) meets `μ_n(F)` trivially. -/
def IntegralLiftStatement : Prop :=
  ∀ {k F : Type u} [Field k] [Field F] [Algebra k F] [Finite k] [Algebra (RatFunc k) F]
    [IsScalarTower k (RatFunc k) F] [FunctionField k F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty)
    {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] {S : SteinbergTorusCover q M δ E}
    {Ev : AlgebraicCurve.Place k F → Type w} [∀ v, Group (Ev v)]
    (L : ∀ v, LocalData S (curvePlaceCompletion v) (Ev v)),
    ∀ᶠ v in cofinite,
      (integralLift L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings curvePlaceUnits v).comap
        (localExtension L (curvePlaceSteinbergSymbol hζ) v).inl = ⊥

variable (k : Type u) {F : Type u} [Field k] [Field F] [Algebra k F] [Finite k]
  [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F]
  {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup F} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] {S : SteinbergTorusCover q M δ E}
  {Ev : AlgebraicCurve.Place k F → Type w} [∀ v, Group (Ev v)]
  (L : ∀ v, LocalData S (curvePlaceCompletion v) (Ev v)) (hI : IntegralLiftStatement.{u, v, w})

/-- **The adelic points** of `G`: the restricted product over all places `v` of the groups
`G(F_v)`, relative to the images of the integral subgroups. -/
abbrev AdelicPoints : Type _ :=
  SplitAdelicCover.AdelicPoints L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings
    curvePlaceUnits

/-- **The adelic cover** of `G` over a function field: the restricted product of the local
`n`-fold covers relative to the integral subgroups, modulo the families of roots of unity with
product one. -/
abbrev Cover : Type _ :=
  SplitAdelicCover.Cover L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings curvePlaceUnits
    (hI hζ L)

/-- The adelic cover as an extension of the adelic points by `μ_n(F)`. -/
def extension :
    GroupExtension (rootsOfUnity n F) (Cover k hζ L hI) (AdelicPoints k hζ L) :=
  SplitAdelicCover.extension L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings
    curvePlaceUnits (hI hζ L)

/-- The adelic cover is a central extension. -/
theorem central : (extension k hζ L hI).inl.range ≤ Subgroup.center (Cover k hζ L hI) :=
  SplitAdelicCover.central L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings
    curvePlaceUnits (hI hζ L)

open Classical in
/-- The homomorphism from the local cover at `v` to the adelic cover. -/
def ofLocal (v : AlgebraicCurve.Place k F) :
    localCover L (curvePlaceSteinbergSymbol hζ) v →* Cover k hζ L hI :=
  SplitAdelicCover.ofLocal L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings
    curvePlaceUnits (hI hζ L) v

/-- On `μ_n(F)` the map from each local cover is the identity. -/
theorem ofLocal_inl (v : AlgebraicCurve.Place k F) (a : rootsOfUnity n F) :
    ofLocal k hζ L hI v ((localExtension L (curvePlaceSteinbergSymbol hζ) v).inl a) =
      (extension k hζ L hI).inl a := by
  classical
  exact SplitAdelicCover.ofLocal_inl L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings
    curvePlaceUnits (hI hζ L) v a

/-- **The local covers embed in the adelic cover.** -/
theorem ofLocal_injective (v : AlgebraicCurve.Place k F) :
    Function.Injective (ofLocal k hζ L hI v) := by
  classical
  exact SplitAdelicCover.ofLocal_injective L (curvePlaceSteinbergSymbol hζ) kpCurveIntegralRings
    curvePlaceUnits (hI hζ L) v

/-- **The diagonal homomorphism** from the cover `E` of `G(F)` to the adelic cover. -/
def diagonal : E →* Cover k hζ L hI :=
  SplitAdelicCover.diagonal L (curvePlaceSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits

/-- **The splitting of the adelic cover over `G(F)`**, from Hilbert reciprocity. -/
def rationalLift : rationalPoints G →* Cover k hζ L hI :=
  SplitAdelicCover.rationalLift L (curvePlaceSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits (finprod_curvePlaceSteinbergSymbol hζ)

/-- The splitting composed with `E → G(F)` is the diagonal homomorphism. -/
theorem rationalLift_rightHom (x : E) :
    rationalLift k hζ L hI (S.extension.rightHom x) = diagonal k hζ L hI x :=
  SplitAdelicCover.rationalLift_rightHom L (curvePlaceSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits (finprod_curvePlaceSteinbergSymbol hζ) x

/-- **The diagonal homomorphism kills `K₂(F)`** (Hilbert reciprocity). -/
theorem diagonal_inl (b : MilnorK2 F) : diagonal k hζ L hI (S.extension.inl b) = 1 :=
  SplitAdelicCover.diagonal_inl_eq_one L (curvePlaceSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits (finprod_curvePlaceSteinbergSymbol hζ) b

/-- **The splitting lies over the diagonal of `G(F)`.** -/
theorem extension_rightHom_rationalLift (g : rationalPoints G) (v : AlgebraicCurve.Place k F) :
    (extension k hζ L hI).rightHom (rationalLift k hζ L hI g) v =
      rationalExtend F (curvePlaceCompletion v) G g :=
  SplitAdelicCover.extension_rightHom_rationalLift L (curvePlaceSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits (finprod_curvePlaceSteinbergSymbol hζ) g v

/-- **Uniqueness of the splitting.** -/
theorem rationalLift_unique (σ : rationalPoints G →* Cover k hζ L hI)
    (hσ : ∀ x, σ (S.extension.rightHom x) = diagonal k hζ L hI x) :
    σ = rationalLift k hζ L hI :=
  SplitAdelicCover.rationalLift_unique L (curvePlaceSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits (finprod_curvePlaceSteinbergSymbol hζ) σ hσ

/-- **`G(F)` embeds in the adelic cover.** -/
theorem rationalLift_injective : Function.Injective (rationalLift k hζ L hI) :=
  haveI : Nonempty (AlgebraicCurve.Place k F) := nonempty_curvePlace k
  SplitAdelicCover.rationalLift_injective L (curvePlaceSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_curvePlaceSteinbergSymbol_units hζ)
    eventually_units_map_mem_curvePlaceUnits (finprod_curvePlaceSteinbergSymbol hζ)

end Langlands.Covering.BrylinskiDeligne.FunctionFieldSplitAdelicCover
