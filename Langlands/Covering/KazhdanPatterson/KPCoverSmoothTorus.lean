import Langlands.Covering.CentralCoverPerCoveringStatements
import Langlands.Covering.KazhdanPatterson.KPCoverFiniteCentralCovering

/-!
# Smooth torus continuation on the Kazhdan–Patterson cover

The split torus parts `CoverSmoothTorusFor` of the smooth Bernstein–Lapid statement, read at the
adelic Kazhdan–Patterson cover `E → GL_r(𝔸_K)` of degree `n` over a number field `K`: the group
scheme `kpLinearScheme K r`, the cover `D.cocycle.Extension` of the cocycle datum
`kpNumberFieldAdelicCocycleData` with its adelic topology, the projection `kpCoverProjection`
and the rational lift `kpCoverRationalLift` of the splitting `kpNumberFieldAdelicRationalLift`
of `GL_r(K)`. The data are those of `KPCoverEisensteinInstanceStatement`, without the genuine
character and the Haar measure, which the property does not use.

* `KPCoverSmoothTorusStatement`: for every parabolic with split torus Levi and every inducing
  character, the Eisenstein series of the smooth sections of all finite levels continue
  meromorphically with one domain; the intertwining operators to a Weyl-conjugate parabolic
  continue meromorphically and satisfy the functional equation; both have their singularities
  along root hyperplanes.
* `kpCoverSmoothTorus_of_cover`: the smooth statement on all finite central coverings,
  `CoverSmoothEisensteinTheoremStatement`, implies `KPCoverSmoothTorusStatement`.

The statement `KPCoverSmoothTorusStatement` is not proved here.
-/

noncomputable section

universe u

open Filter CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GeneralLinear NumberField Langlands.GroupScheme

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Covering.CentralCover (CoverSmoothTorusFor CoverSmoothEisensteinTheoremStatement
  coverSmoothEisensteinTheoremStatement_iff_forall)

attribute [local instance] trivialCoefficientAction

/-- `CoverSmoothTorusFor` at the adelic Kazhdan–Patterson cover of `GL_r` over a number field
`K`, of any degree `n ≥ 1`, with the data of `KPCoverEisensteinInstanceStatement`: the group
scheme `kpLinearScheme K r`, the cover with its adelic topology, the projection
`kpCoverProjection` and the rational lift `kpCoverRationalLift` of the splitting
`kpNumberFieldAdelicRationalLift` of `GL_r(K)`. -/
def KPCoverSmoothTorusStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (_hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v))),
    letI := (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).adelicTopology
    letI := (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).adelic_isTopologicalGroup
      hOpen
    CoverSmoothTorusFor.{u, u} K (kpLinearScheme K r)
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension
      (kpCoverProjection (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs))
      (kpCoverRationalLift (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
        (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor))

/-- The smooth Bernstein–Lapid statement on all finite central coverings implies its split torus
parts at the Kazhdan–Patterson cover: the cover is a finite central covering
(`isFiniteCentralCovering_kpCoverProjection`) and `kpCoverRationalLift` is a rational lift
(`isRationalLift_kpCoverRationalLift`). -/
theorem kpCoverSmoothTorus_of_cover (h : CoverSmoothEisensteinTheoremStatement.{u, u}) :
    KPCoverSmoothTorusStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  exact (coverSmoothEisensteinTheoremStatement_iff_forall.mp h K (kpLinearScheme K r)
    D.cocycle.Extension (kpCoverProjection D) _ (isFiniteCentralCovering_kpCoverProjection D hOpen hπ)
    (isRationalLift_kpCoverRationalLift D _
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff
        hTor))).2

end Langlands.KazhdanPatterson
