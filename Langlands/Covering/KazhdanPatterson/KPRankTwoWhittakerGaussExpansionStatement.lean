import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerGaussExpansion
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerTestSections
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerExtensionStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetLocalCharacters
import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussDirichletConvergenceStatement

/-! # Theorem II.3.3: the Gauss sum expansion of the rank-two Whittaker expression -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (NumberFieldPlace placeCompletion)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.GaloisCohomology (mem_unitsPow unitsPow)
open scoped NumberField

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]

local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "Datum" => RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K)

/-- `μ` is the additive Haar measure on `K_v` that is self-dual for `ψ_v`: the product of the
    measures of `𝒪_v` and of its annihilator `{x | ψ_v(x 𝒪_v) = 1}` is `1`. -/
def IsKPRankTwoSelfDualHaar (v : FinitePlace K)
    (ψv : AddChar (placeCompletion K (.inl v)) Circle)
    (μ : @Measure (placeCompletion K (.inl v)) (borel (placeCompletion K (.inl v)))) : Prop :=
  letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
  μ.IsAddHaarMeasure ∧
    μ (O (.inl v) : Set (placeCompletion K (.inl v))) *
      μ {x | ∀ y ∈ O (.inl v), ψv (x * y) = 1} = 1

/-- The local value of `ω_* μ` at `v`, where `μ = δ^{1/2}`: the local restriction of
    `ω_* δ_B^{1/2}` on the local inducing torus `H̃_{*,v}`, and `0` off that torus. -/
def kpRankTwoWhittakerLocalWeight (D : Datum) (S : Finset (FinitePlace K))
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D))
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ) (v : NumberFieldPlace K)
    (x : (D.localCocycle v).Extension) : ℂ := by
  classical
  exact if hx : x ∈ kpRankTwoWhittakerLocalTorus D S v then
    (kpLocalSphericalCharacter D (kpRankTwoWhittakerLocalTorus D S) hB ωStar v ⟨x, hx⟩ : ℂ)
  else 0

/-- The splittings of the levels `L` at the places of `S` are Kubota's lifts of the principal
    congruence subgroups (p. 128). On the upper and lower unipotent elements of the congruence
    subgroup they are the canonical unipotent lifts `u v x` and `w₀ v * u v x * (w₀ v)⁻¹`. On a
    diagonal element `diag(α ^ n, β ^ n)` of the congruence subgroup they take the value
    `m₁ ^ n * m₂ ^ n`, for any lifts `m₁` of `diag(α, 1)` and `m₂` of `diag(1, β)`. -/
def IsKPRankTwoKubotaLevel (D : Datum) {S : Finset (FinitePlace K)}
    (L : KPRankTwoWhittakerLevels D S)
    (u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
    (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension) : Prop :=
  ∀ v : {v : FinitePlace K // v ∈ S},
    (∀ x : O (.inl v.val), x ∈ L.idealAt v →
      u v.val (Multiplicative.ofAdd (x : placeCompletion K (.inl v.val))) ∈ (L.splitAt v).range ∧
        w₀ v.val * u v.val (Multiplicative.ofAdd (x : placeCompletion K (.inl v.val))) *
          (w₀ v.val)⁻¹ ∈ (L.splitAt v).range) ∧
    ∀ (α β : (placeCompletion K (.inl v.val))ˣ) (x y : O (.inl v.val)),
      x ∈ L.idealAt v → y ∈ L.idealAt v →
      (α : placeCompletion K (.inl v.val)) ^ n = 1 + (x : placeCompletion K (.inl v.val)) →
      (β : placeCompletion K (.inl v.val)) ^ n = 1 + (y : placeCompletion K (.inl v.val)) →
      ∀ m₁ m₂ : (D.localCocycle (.inl v.val)).Extension,
        projection (D.localCocycle (.inl v.val)) m₁ =
            GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v.val))
              (Pi.mulSingle 0 α) →
        projection (D.localCocycle (.inl v.val)) m₂ =
            GroupScheme.GeneralLinear.diagonalMatrixUnits (placeCompletion K (.inl v.val))
              (Pi.mulSingle 1 β) →
        m₁ ^ n * m₂ ^ n ∈ (L.splitAt v).range

/-- Theorem II.3.3 at `c = 0` for a given cocycle datum `D` and rational lift `σ`. The data are
    those of §II.3, pp. 128–131: the ideal `𝔄` with support `S`, its levels `L`, the additive
    character `ψ = e₀`, the quasicharacter `ω` with its extension `ω_*`, the test sections `F`,
    the self-dual local measures, the local components `y γ` of the lifted rational diagonal, the
    root-power Hecke character `χ = ω_α^n` and `φ = ω^{(1)}`. The identity is asserted where
    the absolute exponent `σ(φ)` of p. 132 exceeds `3/2`. -/
def KPRankTwoWhittakerGaussExpansionAt (D : Datum)
    (σ : {lift : RationalGL K 2 →* D.cocycle.Extension //
      ∀ γ, kpNumberFieldAdelicProjection D (lift γ) = AdelicGL.rational K 2 γ})
    (hζ : (primitiveRoots n K).Nonempty) : Prop :=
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
  ∀ ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ,
    IsKPRankTwoWhittakerExtension D L σ.val ω ωStar →
  ∀ hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage (kpNumberFieldAdelicProjection D),
  ∀ (U : letI := D.adelicTopology
         UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ.val)
    (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
    (F : ∀ v : NumberFieldPlace K, (D.localCocycle v).Extension → ℂ),
    IsKPRankTwoWhittakerTestFamily D U L (fun v => w₀ v.val) F →
    (∀ v : FinitePlace K, v ∉ S → w₀ v ∈ D.liftedLevel (.inl v) ∧
      projection (D.localCocycle (.inl v)) (w₀ v) =
        GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm) →
    (∀ (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
        F (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x * F (.inl v) g) →
    (∀ (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) → F (.inl v) (x * g) = F (.inl v) g) →
  ∀ u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension,
    (∀ (v : FinitePlace K) (x : Multiplicative (placeCompletion K (.inl v))),
      u v x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) ∧
        ((projection (D.localCocycle (.inl v)) (u v x) : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = Multiplicative.toAdd x) →
    IsKPRankTwoKubotaLevel D L u w₀ →
  ∀ μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _),
    (∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v)) →
    ∏ v ∈ S, (μ v (O (.inl v) : Set (placeCompletion K (.inl v)))).toReal =
      (Real.sqrt ((NumberField.discr K).natAbs : ℝ))⁻¹ →
  ∀ y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers,
    (∀ γ, D.coverMap (y γ) = σ.val (GroupScheme.GeneralLinear.diagonalMatrixUnits K γ)) →
  ∀ wInf : ∀ w : InfinitePlace K, (D.localCocycle (.inr w)).Extension,
    (∀ w, projection (D.localCocycle (.inr w)) (wInf w) =
      GeneralLinear.permutation 2 (placeCompletion K (.inr w)) Fin.revPerm) →
  ∀ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D 0 ω 0 1 χ →
  ∀ φ : KPGaussSeriesCharacter K S n,
    (∀ (a : (v : ↥S) → (FiniteCompletion K v.val)ˣ)
        (b : (w : InfinitePlace K) → (InfiniteCompletion K w)ˣ),
      (φ.localCharacter (fun v => ⟨a v ^ n, mem_unitsPow.mpr ⟨a v, rfl⟩⟩,
          fun w => ⟨b w ^ n, mem_unitsPow.mpr ⟨b w, rfl⟩⟩) : ℂ) =
        (∏ v : ↥S, ((χ.finiteComponent v.val (a v))⁻¹ : ℂˣ) *
            ((‖((a v : (FiniteCompletion K v.val)ˣ) : FiniteCompletion K v.val)‖ ^
              (-(n : ℤ)) : ℝ) : ℂ)) *
          ∏ w : InfinitePlace K, ((χ.infiniteComponent w (b w))⁻¹ : ℂˣ) *
            ((‖((b w : (InfiniteCompletion K w)ˣ) : InfiniteCompletion K w)‖ ^
              (-((n * w.mult : ℕ) : ℤ)) : ℝ) : ℂ)) →
  ∀ σφ : ℝ, φ.HasAbsoluteExponent σφ → (3 : ℝ) / 2 < σφ →
  ∀ χφ : {χ' : HeckeCharacter K // φ.IsHeckeExtension χ'},
  ∀ (t : Fin 2 → Kˣ) (W : ℂˣ),
    (W : ℂ) = ∏ w : InfinitePlace K,
      kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr w) (wInf w * y t (.inr w) * (wInf w)⁻¹) *
        ((w ((t 0 : K) / (t 1 : K)) ^ w.mult : ℝ) : ℂ) →
    HasKPRankTwoWhittakerGaussExpansion D σ hζ ε ψ 𝔄 S t χ
      (fun γ => ∏ w : InfinitePlace K,
        kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr w) (y γ (.inr w)))
      (fun γ v =>
        letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
        kpRankTwoWhittakerLocalJacquetIntegral (u v)
          (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) (F (.inl v))
          (y γ (.inl v)) (w₀ v) (y t (.inl v)))
      W φ χφ

/-- Theorem II.3.3 of *Metaplectic forms* (p. 134) at `c = 0`, on the adelic
    Kazhdan–Patterson cover of `GL₂` and its rational splitting, the cover and lift of
    `KPRankTwoWhittakerExtensionStatement`. -/
def KPRankTwoWhittakerGaussExpansionStatement : Prop :=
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
    KPRankTwoWhittakerGaussExpansionAt
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 hc ρ hJ s hs)
      ⟨WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ 0 hc ρ hJ s hs hcoeff hTor,
        WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ 0 hc ρ hJ s hs hcoeff hTor⟩
      hζ

end Langlands.KazhdanPatterson
