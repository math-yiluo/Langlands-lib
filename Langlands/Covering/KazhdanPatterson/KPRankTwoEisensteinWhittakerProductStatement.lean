import Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerPlaceSetExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerCoefficient
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTestSections
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTorus
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts

/-!
# The product expansion of the rank-two Eisenstein Whittaker coefficient

This module states, for the rank-two adelic cover of Kazhdan and Patterson at `c = 0`, the
expansion of the Whittaker coefficient of the Eisenstein series in its range of absolute
convergence as a sum over the rational torus of products of local Jacquet integrals
(*Metaplectic forms*, §II.2, p. 120, the formula after the remark on Theorem II.2.2):
`W(E(f₀))(g) = κ ∑_η ∏_v ∫ ψ_v(-x) f_v(η w₀ u(x) g_v) dx` for `f₀(g) = ∑_t f(σ(t) g)` with `f`
a pure tensor `⊗ f_v` of nonzero local functions, induced from the inducing torus `H̃_{*,𝔸}`.
The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K)

/-- The product expansion of the Whittaker coefficient of the rank-two Eisenstein series at
`c = 0` for a given cocycle datum `D`, rational lift `σ` and genuine character `ε`. For a
family `U` of unipotent lifts, the Whittaker coefficient is taken along `U`; the local data are
lifts `u v` of the upper unipotent group into the local parts of the lift of `U`, lifts `w₀ v`
of the longest permutation, lying in the lifted levels at almost all places, additive Haar
measures `μ v` giving `𝒪_v` measure `1` at almost all finite places, and the local components
`y γ` of the lifted rational diagonal. There is a nonzero constant `κ`, depending only on these
data, such that for every finite set `S` of finite places, every quasicharacter `ω` of
`H̃_{n,𝔸} Z̃_𝔸` as in `IsKPEisensteinCharacter` with real exponent `λ`, every extension `ω_*` of
`ω` to the inducing torus `H̃_{*,𝔸} = kpRankTwoWhittakerAdelicTorus D S` as in
`IsKPStarCharacter`, all `f₀ ∈ 𝓕₀(ω)` and `f ∈ 𝓕_*(ω_*)` with `f₀(g) = ∑_t f(σ(t) g)` and `f`
right invariant under the lifted levels away from a finite set `T` of places, every `ν` with
`λ + Re ν - ρ` in the open dominant chamber, every factorization `F` of the flat member `f_ν` as
a pure tensor of nonzero local functions with `F v = 1` on the lifted level for `v ∉ T`, and
every `x`: for every element `γ` of the rational diagonal the product over the finite places of
the local Jacquet integrals at `y γ` converges (`Multipliable`), and the Whittaker coefficient of
the Eisenstein series of `f₀_ν` at `g = D.coverMap x` is `κ` times the sum over the rational
torus modulo `H*_{n,k} Z*_k` of the products, over the archimedean and over the finite places,
of the local Jacquet integrals `∫ ψ_v(-x) F v (y_η w₀ u(x) x_v) dμ_v`. -/
def KPRankTwoEisensteinWhittakerProductAt [CompactSpace (AdeleQuotient K)] (D : Datum)
    (σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, kpNumberFieldAdelicProjection D (lift γ) = AdelicGL.rational K 2 γ})
    (ε : rootsOfUnity n K →* ℂˣ) : Prop :=
  ∀ [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))),
  let hA : ∀ a : rootsOfUnity n K, a ^ n = 1 := fun a =>
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  ∀ (U : letI := D.adelicTopology
      UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ.val),
  ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
    (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
  ∀ u : ∀ v : NumberFieldPlace K,
      Multiplicative (placeCompletion K v) →* (D.localCocycle v).Extension,
    (∀ (v : NumberFieldPlace K) (x : Multiplicative (placeCompletion K v)),
      u v x ∈ kpRankTwoWhittakerLocalUnipotent D U v ∧
        ((projection (D.localCocycle v) (u v x) : RationalGL (placeCompletion K v) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K v)) 0 1 = Multiplicative.toAdd x) →
  ∀ w₀ : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension,
    (∀ v, projection (D.localCocycle v) (w₀ v) =
      GeneralLinear.permutation 2 (placeCompletion K v) Fin.revPerm) →
    (∀ᶠ v in cofinite, w₀ v ∈ D.liftedLevel v) →
  ∀ μ : ∀ v : NumberFieldPlace K, @Measure (placeCompletion K v) (borel _),
    (∀ v, letI : MeasurableSpace (placeCompletion K v) := borel _
      (μ v).IsAddHaarMeasure) →
    (∀ᶠ v : FinitePlace K in cofinite,
      μ (.inl v) (O (.inl v) : Set (placeCompletion K (.inl v))) = 1) →
  ∀ y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers,
    (∀ γ, D.coverMap (y γ) = σ.val (GroupScheme.GeneralLinear.diagonalMatrixUnits K γ)) →
  ∃ κ : ℂ, κ ≠ 0 ∧
  ∀ (S : Finset (FinitePlace K)) (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (l : Fin 2 → ℝ),
    IsKPEisensteinCharacter D 0 σ.val ε ω → IsKPEisensteinExponent D 0 ω l →
  ∀ (hc : kpPowerCenterPreimage D 0 ≤ kpRankTwoWhittakerAdelicTorus D S)
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ),
    IsKPStarCharacter D 0 σ.val (kpRankTwoWhittakerAdelicTorus D S) hc ω ωStar →
  ∀ f₀ ∈ kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω,
  ∀ f ∈ (letI := D.adelicTopology;
      borelInducedFunctions (kpNumberFieldAdelicProjection D) U
        (kpRankTwoWhittakerAdelicTorus D S) hB ωStar),
    (∀ g : D.cocycle.Extension,
      f₀ g = ∑' t : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ.val,
        f (σ.val (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out t)) * g)) →
  ∀ T : Finset (NumberFieldPlace K),
    (∀ k ∈ D.liftedLevelAway (T : Set (NumberFieldPlace K)),
      ∀ g : D.cocycle.Extension, f (g * k) = f g) →
  ∀ ν : Fin 2 → ℂ, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
  ∀ F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ,
    (∀ v, F v ≠ 0) →
    (∀ v ∉ T, ∀ k ∈ D.liftedLevel v, F v k = 1) →
    (∀ x : D.RestrictedLocalCovers,
      flatBorelFamily (kpNumberFieldAdelicProjection D) f ν (D.coverMap x) =
        ∏ᶠ v, F v (x v)) →
  ∀ x : D.RestrictedLocalCovers,
    (∀ γ : Fin 2 → Kˣ, Multipliable fun v : FinitePlace K =>
      letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
      kpRankTwoWhittakerLocalJacquetIntegral (u (.inl v))
        (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ (.inl v)) (F (.inl v))
        (y γ (.inl v)) (w₀ (.inl v)) (x (.inl v))) ∧
    (letI := D.adelicTopology;
      borelWhittakerCoefficient U ψ
        (kpEisensteinSeries D σ.val (flatBorelFamily (kpNumberFieldAdelicProjection D) f₀ ν))
        (D.coverMap x)) =
      κ * ∑' q : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ.val,
        (∏ w : NumberField.InfinitePlace K,
          letI : MeasurableSpace (placeCompletion K (.inr w)) := borel _
          kpRankTwoWhittakerLocalJacquetIntegral (u (.inr w))
            (ψ.compAddMonoidHom (kpAdeleSingle (.inr w))) (μ (.inr w)) (F (.inr w))
            (y (Quotient.out q) (.inr w)) (w₀ (.inr w)) (x (.inr w))) *
        ∏' v : FinitePlace K,
          letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
          kpRankTwoWhittakerLocalJacquetIntegral (u (.inl v))
            (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ (.inl v)) (F (.inl v))
            (y (Quotient.out q) (.inl v)) (w₀ (.inl v)) (x (.inl v))

/-- The product expansion of the Whittaker coefficient of the rank-two Eisenstein series
(Kazhdan and Patterson, *Metaplectic forms*, §II.2, p. 120) at `c = 0`, on the adelic
Kazhdan–Patterson cover of `GL₂` and its rational splitting, the cover and lift of
`KPRankTwoWhittakerResidueStatement`, for every injective genuine character `ε`. -/
def KPRankTwoEisensteinWhittakerProductStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
    (n : ℕ) [NeZero n] (hζ : (primitiveRoots n K).Nonempty)
    (hc : ∀ v : NumberFieldPlace K, (typeASteinbergProjection 2 (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup 2 (placeCompletion K v)))
    (ρ : ∀ v : NumberFieldPlace K,
      (typeASteinbergProjection 2 (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : NumberFieldPlace K, Subgroup (Matrix.SpecialLinearGroup (Fin 3) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear 3 (kpNumberFieldIntegralRings v))
    (s : ∀ v : NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ (v : NumberFieldPlace K) (α : TypeARoot 3) (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K))
    (ε : rootsOfUnity n K →* ℂˣ), Function.Injective ε →
    KPRankTwoEisensteinWhittakerProductAt
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      ⟨WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor,
        WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor⟩
      ε

end Langlands.KazhdanPatterson
