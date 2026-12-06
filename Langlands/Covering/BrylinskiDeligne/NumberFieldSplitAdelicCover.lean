import Langlands.Covering.BrylinskiDeligne.SplitAdelicCover
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover

/-! # The adelic cover of a split reductive group over a number field

Let `K` be a number field containing a primitive `n`-th root of unity and `S` a cover of the
rational points `G(K)` of a pinned split connected reductive group by `K₂(K)`
(`SplitK2Cover.SteinbergTorusCover`). This module specializes
`Langlands.Covering.BrylinskiDeligne.SplitAdelicCover` to the places of `K`: the completions
`K_v`, the Hilbert symbols of degree `n` with values in `μ_n(K)` (`placeSteinbergSymbol`), the
valuation rings at the finite places and the whole completions at the infinite places
(`kpNumberFieldIntegralRings`), and the local units (`placeUnits`).

* `IntegralLiftStatement`: for every such cover and every family of local data at the places,
  almost all integral subgroups of the local covers meet `μ_n(K)` trivially. This module
  states it and does not prove it.
* Given this statement: the adelic cover `Cover hζ L hI`, a central extension of the
  restricted product of the groups `G(K_v)` by `μ_n(K)`, the inclusions of the local covers,
  the diagonal homomorphism, and the splitting `rationalLift` over `G(K)`, obtained from
  Hilbert reciprocity (`finprod_placeSteinbergSymbol`). It lies over the diagonal of `G(K)`,
  is the only homomorphism through which the diagonal homomorphism factors, and is injective.
-/

noncomputable section

universe u v w

open AlgebraicGeometry CategoryTheory Filter NumberField
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  Langlands.KTheory
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.KazhdanPatterson (kpNumberFieldIntegralRings kpNumberFieldAdeleDiagonal)
open scoped CategoryTheory.MonObj RestrictedProduct

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Langlands.Covering.BrylinskiDeligne.NumberFieldSplitAdelicCover

open SplitK2Cover SplitAdelicCover

/-- Every element of a number field lies in the valuation ring of the completion at almost all
places. -/
theorem eventually_algebraMap_mem_integralRings {K : Type u} [Field K] [NumberField K] (t : K) :
    ∀ᶠ v in cofinite, algebraMap K (placeCompletion K v) t ∈ kpNumberFieldIntegralRings v :=
  (kpNumberFieldAdeleDiagonal t).2

/-- **Integrality of the local covers at almost all places.** For every number field `K`
containing a primitive `n`-th root of unity, every cover `S` of `G(K)` by `K₂(K)` and every
family `L` of local data of `S` at the places of `K`, for almost all places `v` the integral
subgroup of the local cover at `v` (attached to the Hilbert symbol of degree `n`, the valuation
ring and the local units) meets `μ_n(K)` trivially. -/
def IntegralLiftStatement : Prop :=
  ∀ {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty)
    {G D C : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
    {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
    {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
    {M : CD.toChevalleyData.ChevGroup K} {Q : WeylInvariantQuadraticForm p}
    {δ : BisectorDatum p Q} {E : Type v} [Group E] {S : SteinbergTorusCover q M δ E}
    {Ev : NumberFieldPlace K → Type w} [∀ v, Group (Ev v)]
    (L : ∀ v, LocalData S (placeCompletion K v) (Ev v)),
    ∀ᶠ v in cofinite,
      (integralLift L (placeSteinbergSymbol hζ) kpNumberFieldIntegralRings (placeUnits K) v).comap
        (localExtension L (placeSteinbergSymbol hζ) v).inl = ⊥

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)
  {G D C : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom C.X.hom]
  {p : SplitPinning G} {d : D ⟶ G} {π : C ⟶ D} {h : IsSimplyConnectedDerivedCover d π}
  {q : p.DerivedCoverPinning d π h} {CD : ChevalleyLieData q.pinning.rootDatum q.pinning.base}
  {M : CD.toChevalleyData.ChevGroup K} {Q : WeylInvariantQuadraticForm p}
  {δ : BisectorDatum p Q} {E : Type v} [Group E] {S : SteinbergTorusCover q M δ E}
  {Ev : NumberFieldPlace K → Type w} [∀ v, Group (Ev v)]
  (L : ∀ v, LocalData S (placeCompletion K v) (Ev v)) (hI : IntegralLiftStatement.{u, v, w})

/-- **The adelic points** of `G`: the restricted product over all places `v` of the groups
`G(K_v)`, relative to the images of the integral subgroups. -/
abbrev AdelicPoints : Type _ :=
  SplitAdelicCover.AdelicPoints L (placeSteinbergSymbol hζ) kpNumberFieldIntegralRings
    (placeUnits K)

/-- **The adelic cover** of `G` over a number field: the restricted product of the local
`n`-fold covers relative to the integral subgroups, modulo the families of roots of unity with
product one. -/
abbrev Cover : Type _ :=
  SplitAdelicCover.Cover L (placeSteinbergSymbol hζ) kpNumberFieldIntegralRings (placeUnits K)
    (hI hζ L)

/-- The adelic cover as an extension of the adelic points by `μ_n(K)`. -/
def extension : GroupExtension (rootsOfUnity n K) (Cover hζ L hI) (AdelicPoints hζ L) :=
  SplitAdelicCover.extension L (placeSteinbergSymbol hζ) kpNumberFieldIntegralRings
    (placeUnits K) (hI hζ L)

/-- The adelic cover is a central extension. -/
theorem central : (extension hζ L hI).inl.range ≤ Subgroup.center (Cover hζ L hI) :=
  SplitAdelicCover.central L (placeSteinbergSymbol hζ) kpNumberFieldIntegralRings
    (placeUnits K) (hI hζ L)

open Classical in
/-- The homomorphism from the local cover at `v` to the adelic cover. -/
def ofLocal (v : NumberFieldPlace K) :
    localCover L (placeSteinbergSymbol hζ) v →* Cover hζ L hI :=
  SplitAdelicCover.ofLocal L (placeSteinbergSymbol hζ) kpNumberFieldIntegralRings
    (placeUnits K) (hI hζ L) v

/-- On `μ_n(K)` the map from each local cover is the identity. -/
theorem ofLocal_inl (v : NumberFieldPlace K) (a : rootsOfUnity n K) :
    ofLocal hζ L hI v ((localExtension L (placeSteinbergSymbol hζ) v).inl a) =
      (extension hζ L hI).inl a := by
  classical
  exact SplitAdelicCover.ofLocal_inl L (placeSteinbergSymbol hζ) kpNumberFieldIntegralRings
    (placeUnits K) (hI hζ L) v a

/-- **The local covers embed in the adelic cover.** -/
theorem ofLocal_injective (v : NumberFieldPlace K) : Function.Injective (ofLocal hζ L hI v) := by
  classical
  exact SplitAdelicCover.ofLocal_injective L (placeSteinbergSymbol hζ) kpNumberFieldIntegralRings
    (placeUnits K) (hI hζ L) v

/-- **The diagonal homomorphism** from the cover `E` of `G(K)` to the adelic cover. -/
def diagonal : E →* Cover hζ L hI :=
  SplitAdelicCover.diagonal L (placeSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_placeSteinbergSymbol_units hζ)
    eventually_units_map_mem_placeUnits

/-- **The splitting of the adelic cover over `G(K)`**, from Hilbert reciprocity. -/
def rationalLift : rationalPoints G →* Cover hζ L hI :=
  SplitAdelicCover.rationalLift L (placeSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_placeSteinbergSymbol_units hζ)
    eventually_units_map_mem_placeUnits (finprod_placeSteinbergSymbol hζ)

/-- The splitting composed with `E → G(K)` is the diagonal homomorphism. -/
theorem rationalLift_rightHom (x : E) :
    rationalLift hζ L hI (S.extension.rightHom x) = diagonal hζ L hI x :=
  SplitAdelicCover.rationalLift_rightHom L (placeSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_placeSteinbergSymbol_units hζ)
    eventually_units_map_mem_placeUnits (finprod_placeSteinbergSymbol hζ) x

/-- **The diagonal homomorphism kills `K₂(K)`** (Hilbert reciprocity). -/
theorem diagonal_inl (b : MilnorK2 K) : diagonal hζ L hI (S.extension.inl b) = 1 :=
  SplitAdelicCover.diagonal_inl_eq_one L (placeSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_placeSteinbergSymbol_units hζ)
    eventually_units_map_mem_placeUnits (finprod_placeSteinbergSymbol hζ) b

/-- **The splitting lies over the diagonal of `G(K)`.** -/
theorem extension_rightHom_rationalLift (g : rationalPoints G) (v : NumberFieldPlace K) :
    (extension hζ L hI).rightHom (rationalLift hζ L hI g) v =
      rationalExtend K (placeCompletion K v) G g :=
  SplitAdelicCover.extension_rightHom_rationalLift L (placeSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_placeSteinbergSymbol_units hζ)
    eventually_units_map_mem_placeUnits (finprod_placeSteinbergSymbol hζ) g v

/-- **Uniqueness of the splitting.** -/
theorem rationalLift_unique (σ : rationalPoints G →* Cover hζ L hI)
    (hσ : ∀ x, σ (S.extension.rightHom x) = diagonal hζ L hI x) :
    σ = rationalLift hζ L hI :=
  SplitAdelicCover.rationalLift_unique L (placeSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_placeSteinbergSymbol_units hζ)
    eventually_units_map_mem_placeUnits (finprod_placeSteinbergSymbol hζ) σ hσ

/-- **`G(K)` embeds in the adelic cover.** -/
theorem rationalLift_injective : Function.Injective (rationalLift hζ L hI) :=
  haveI : Nonempty (NumberFieldPlace K) := ⟨Sum.inr (Classical.arbitrary (InfinitePlace K))⟩
  SplitAdelicCover.rationalLift_injective L (placeSteinbergSymbol hζ) (hI hζ L)
    eventually_algebraMap_mem_integralRings (eventually_placeSteinbergSymbol_units hζ)
    eventually_units_map_mem_placeUnits (finprod_placeSteinbergSymbol hζ)

end Langlands.Covering.BrylinskiDeligne.NumberFieldSplitAdelicCover
