import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerGaussExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerAnalyticResidue
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerResidueProperties
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement

/-! # Theorem II.3.1: support and equivariance of the rank-two Whittaker residue -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K)

/-- The normalized absolute value `|a / b|_v` of the diagonal entries `a`, `b` of the projection
    of a local cover element: `‖a / b‖` in the completion at a finite place, and
    `‖a / b‖ ^ m_w` at an archimedean place of multiplicity `m_w`. -/
def kpRankTwoLocalRootAbs (D : Datum) :
    ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℝ
  | .inl v, x =>
    let g : Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v)) :=
      (projection (D.localCocycle (.inl v)) x : RationalGL (placeCompletion K (.inl v)) 2)
    ‖finitePlaceCompletionRingEquiv v (g 0 0 / g 1 1)‖
  | .inr w, x =>
    let g : Matrix (Fin 2) (Fin 2) (placeCompletion K (.inr w)) :=
      (projection (D.localCocycle (.inr w)) x : RationalGL (placeCompletion K (.inr w)) 2)
    ‖(show InfiniteCompletion K w from g 0 0 / g 1 1)‖ ^ w.mult

/-- Theorem II.3.1 at `c = 0` for a given cocycle datum `D` and rational lift `σ`. The data are
    those of §II.3, pp. 128–130, with an exceptional inducing quasicharacter `ω`: the ideal `𝔄`
    with support `S`, its levels `L`, the additive character `ψ = e₀`, the extension `ω_*`, the
    family `F z` of test sections for the twists of `ω_*` by `|a/b|^{z/2}`, the self-dual local
    measures, the local components `y γ` of the lifted rational diagonal and the local
    components `yh h` of the torus translates. -/
def KPRankTwoWhittakerResidueAt (D : Datum)
    (σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, kpNumberFieldAdelicProjection D (lift γ) = AdelicGL.rational K 2 γ}) : Prop :=
  ∀ [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension],
    (∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension)) →
    (∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) →
  ∀ (𝔄 : Ideal (𝓞 K)) (S : Finset (FinitePlace K)), 𝔄 ≠ ⊥ →
    (∀ v : FinitePlace K, v ∈ S ↔ 𝔄 ≤ v.asIdeal) →
    IsPrincipalIdealRing R[S] →
  ∀ L : KPRankTwoWhittakerLevels D S,
    (∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)),
      x ∈ L.idealAt v ↔ ∃ a ∈ 𝔄, ∃ z : O (.inl v.val),
        (x : placeCompletion K (.inl v.val)) =
          algebraMap K (placeCompletion K (.inl v.val)) ((a : 𝓞 K) : K) * z) →
    (∀ (v : {v : FinitePlace K // v ∈ S}) (x : O (.inl v.val)), x ∈ L.idealAt v →
      ∃ a : placeCompletion K (.inl v.val), a ^ n = 1 + (x : placeCompletion K (.inl v.val))) →
  ∀ ψ : AddChar (Adeles K) Circle, IsKPRankTwoGaussAdditiveCharacter ψ S →
  ∀ (ε : rootsOfUnity n K →* ℂˣ) (ω : kpPowerCenterPreimage D 0 →* ℂˣ),
    IsKPRankTwoWhittakerCharacter D L σ.val ε ω →
    IsKPAdelicExceptionalCharacter D 0 ω →
  ∀ ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ,
    IsKPRankTwoWhittakerExtension D L σ.val ω ωStar →
  ∀ hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D),
  ∀ (U : letI := D.adelicTopology
         UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ.val)
    (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
    (F : ℂ → ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ),
    (∀ z, IsKPRankTwoWhittakerTestFamily D U L (fun v => w₀ v.val) (F z)) →
    (∀ v : FinitePlace K, v ∉ S → w₀ v ∈ D.liftedLevel (.inl v) ∧
      projection (D.localCocycle (.inl v)) (w₀ v) =
        GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm) →
    (∀ (z : ℂ) (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
        F z (.inl v) (x * g) =
          kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x *
            ((kpRankTwoLocalRootAbs D (.inl v) x : ℂ) ^ (z / 2)) * F z (.inl v) g) →
    (∀ (z : ℂ) (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) →
        F z (.inl v) (x * g) = F z (.inl v) g) →
  ∀ u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension,
    (∀ (v : FinitePlace K) (x : Multiplicative (placeCompletion K (.inl v))),
      u v x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) ∧
        ((projection (D.localCocycle (.inl v)) (u v x) : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = Multiplicative.toAdd x) →
    IsKPRankTwoKubotaLevel D L u w₀ →
  ∀ μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _),
    (∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v)) →
  ∀ y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers,
    (∀ γ, D.coverMap (y γ) = σ.val (GroupScheme.GeneralLinear.diagonalMatrixUnits K γ)) →
  ∀ yh : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D → D.RestrictedLocalCovers,
    (∀ h, D.coverMap (yh h) = h.val) →
    (∀ h, AdelicGL.infinite K 2 (kpNumberFieldAdelicProjection D h.val) = 1 →
      ∀ w : InfinitePlace K, yh h (.inr w) = 1) →
  ∃ ρ : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D → ℂ,
    IsKPRankTwoWhittakerAnalyticResidue D σ
      (fun z γ => ∏ w : InfinitePlace K,
        kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr w) (y γ (.inr w)) *
          ((kpRankTwoLocalRootAbs D (.inr w) (y γ (.inr w)) : ℂ) ^ (z / 2)))
      (fun z h γ v =>
        letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
        kpRankTwoWhittakerLocalJacquetIntegral (u v)
          (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) (F z (.inl v))
          (y γ (.inl v)) (w₀ v) (yh h (.inl v)))
      ρ ∧
    HasKPRankTwoWhittakerResidueProperties D σ.val σ.property S ω ρ

/-- Theorem II.3.1 of *Metaplectic forms* (pp. 130–131) at `c = 0`, on the adelic
    Kazhdan–Patterson cover of `GL₂` and its rational splitting, the cover and lift of
    `KPRankTwoWhittakerExtensionStatement`. -/
def KPRankTwoWhittakerResidueStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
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
    (hTor : Function.Injective (typeATorusQuotientProjection 2 K)),
    KPRankTwoWhittakerResidueAt
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      ⟨WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor,
        WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor⟩

end Langlands.KazhdanPatterson
