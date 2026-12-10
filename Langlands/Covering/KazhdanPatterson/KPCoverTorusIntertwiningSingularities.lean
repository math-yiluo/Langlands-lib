import Langlands.Covering.CentralCoverTorusIntertwiningSingularities
import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance

/-!
# Level-uniform singularities of torus intertwining operators on the Kazhdan–Patterson cover

The property `CoverTorusIntertwiningSingularitiesFor` of a covering datum, read at the adelic
Kazhdan–Patterson cover `E → GL_r(𝔸_K)` of degree `n` over a number field `K`: the group scheme
`kpLinearScheme K r`, the cover `D.cocycle.Extension` of the cocycle datum
`kpNumberFieldAdelicCocycleData` with its adelic topology, the projection `kpCoverProjection`
and the rational lift `kpCoverRationalLift` of the splitting
`kpNumberFieldAdelicRationalLift` of `GL_r(K)`. The data are those of
`KPCoverEisensteinInstanceStatement`, without the genuine character and the Haar measure, which
the property does not use. Every `n ≥ 1` is allowed; for `n = 1` the cover is a cover of
`GL_r(𝔸_K)` of degree one.

* `KPCoverTorusIntertwiningSingularitiesStatement`: the intertwining operators of all
  compact-finite sections, of every finite level, induced from a split torus Levi of the
  Kazhdan–Patterson cover, continue with one domain, the complement of finitely many families of
  root hyperplanes whose sets of constants have closures with empty interior.

The statement is not proved here.
-/

noncomputable section

universe u

open Filter CategoryTheory AlgebraicGeometry
open Langlands.Global Langlands.GeneralLinear NumberField Langlands.GroupScheme

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Covering.CentralCover (CoverTorusIntertwiningSingularitiesFor)

attribute [local instance] trivialCoefficientAction

/-- `CoverTorusIntertwiningSingularitiesFor` at the adelic Kazhdan–Patterson cover of `GL_r`
over a number field `K`, of any degree `n ≥ 1`, with the data of
`KPCoverEisensteinInstanceStatement`: the group scheme `kpLinearScheme K r`, the cover with its
adelic topology, the projection `kpCoverProjection` and the rational lift `kpCoverRationalLift`
of the splitting `kpNumberFieldAdelicRationalLift` of `GL_r(K)`. -/
def KPCoverTorusIntertwiningSingularitiesStatement : Prop :=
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
    CoverTorusIntertwiningSingularitiesFor.{u, u} K (kpLinearScheme K r)
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension
      (kpCoverProjection (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs))
      (kpCoverRationalLift (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs)
        (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor))

end Langlands.KazhdanPatterson
