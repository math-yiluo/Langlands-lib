import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPCoverBorelAutomorphy

/-! # The finite Whittaker coefficient for compact-finite sections -/

noncomputable section

set_option autoImplicit false

open scoped Topology

namespace Langlands.KazhdanPatterson

open Filter NumberField Langlands.Global Langlands.Analysis.Meromorphic
open Langlands.Covering.GenuineAutomorphic Langlands.Automorphic
open Langlands.LocalFactor.Archimedean
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical Manifold NNReal

attribute [local instance] trivialCoefficientAction

universe u w

open Langlands.Archimedean

/-- A complex flat family whose members are finite under right translations by `U(r)`. -/
def IsKPComplexKFiniteFlatFamily {r : ℕ} (k : Fin r → ℤ)
    (F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ) : Prop :=
  IsKPComplexFlatFamily k F ∧ ∀ t, F t ∈
    kFiniteFunctions (principalSeries ℂ r (kpComplexCharacterFamily k t)) (unitaryCompact ℂ r)

/-- Meromorphic Jacquet continuation tested on compact-finite flat families. -/
def IsKPComplexKFiniteJacquetContinuation {r : ℕ} (k : Fin r → ℤ)
    (J : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ) : Prop :=
  ∀ F : (Fin r → ℂ) → Langlands.GeneralLinear r ℂ → ℂ, IsKPComplexKFiniteFlatFamily k F →
    ∃ U : Set (Fin r → ℂ),
      IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun s => J s (F s)) U ∧
        ∀ s ∈ U, s ∈ kpComplexDominantRegion r → J s (F s) = kpComplexCoordinateJacquetIntegral (F s)

theorem IsKPComplexJacquetContinuation.kFinite {r : ℕ} {k : Fin r → ℤ}
    {J : (Fin r → ℂ) → (Langlands.GeneralLinear r ℂ → ℂ) →ₗ[ℂ] ℂ}
    (h : IsKPComplexJacquetContinuation k J) : IsKPComplexKFiniteJacquetContinuation k J :=
  fun F hF => h F hF.1

section Continuation

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  [CompactSpace (AdeleQuotient K)] {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)

local notation "Parameters" => (Fin r → ℂ)
local notation "Place" => NumberField.InfinitePlace K
local notation "ComplexFunctions" => (Langlands.GeneralLinear r ℂ → ℂ)

/-- The compact-finite version of the continuation, singularities and residue in Corollary II.2.4 of Kazhdan and Patterson,
in the model with complex local splittings `j` and the standard additive character at infinity.
For each fixed finite section `G` admitting tensor sections with compact-finite complex components,
`Φ` represents `Γ^n_∞ Ψ_f` on the unramified twists of the inducing character. Its defining
factorization with the normalized complex Jacquet integrals agrees with the full normalized
Eisenstein Whittaker coefficient on a common dense open set. Its singularities in the closed
positive chamber are confined to the root hyperplanes of Theorem II.2.3. At an exceptional
character its finite-L-normalized limit, multiplied by the complex Jacquet values at the base
character, is a positive constant times the Whittaker coefficient of the exceptional residue. -/
def KPFiniteWhittakerContinuationKFiniteProperties (j : KPComplexPlaceLiftFamily D) : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    let sections := kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hA hσ ω
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ,
      (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∀ (Eis : Parameters → (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ)
      (U : Set Parameters),
      (∀ ν : Parameters, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        ∀ f ∈ sections, ∀ F : Parameters → D.cocycle.Extension → ℂ,
          IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν)) →
      (∀ f ∈ sections, ∀ g : D.cocycle.Extension,
        IsMeromorphicOn 𝓘(ℂ, Parameters) (fun ν => Eis ν f g) U) →
    ∀ ψ : AddChar (Adeles K) Circle, Continuous ψ →
      (∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) → (∃ x, ψ x ≠ 1) →
      (∀ (v : Place) (x : Langlands.Global.InfiniteCompletion K v),
        ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
          complexStandardCharacter
            (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
              (IsTotallyComplex.isComplex v) x)) →
    ∀ (k : Place → Fin r → ℤ) (s : Place → Parameters),
      (∀ i j : Fin r, i < j →
        ∀ (v : Place) (z : (Langlands.Global.InfiniteCompletion K v)ˣ),
          ((χ i j).infiniteComponent v z : ℂ) =
            kpComplexCharacter ((n : ℤ) * (k v i - k v j)) ((n : ℂ) * (s v i - s v j))
              (Units.mapEquiv
                (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
                  (IsTotallyComplex.isComplex v)).toMulEquiv z)) →
    ∀ J : Place → Parameters → ComplexFunctions →ₗ[ℂ] ℂ,
      (∀ v, IsKPComplexKFiniteJacquetContinuation (k v) (J v)) →
    let roots := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
    let W (f : D.cocycle.Extension → ℂ) := letI := D.adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ f 1
    let shift (ν : Parameters) (i j : Fin r) := (n : ℂ) * (ν i - ν j)
    ∃ a : ℝ, 0 < a ∧ ∀ G : kpFiniteAdelicCover D → ℂ,
      let factors (F : Place → Parameters → ComplexFunctions) (f : D.cocycle.Extension → ℂ) :=
        f ∈ sections ∧ IsKPComplexSectionFactorization D j f G (fun v => F v (s v))
      (∀ F : Place → Parameters → ComplexFunctions, (∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) →
        ∃ f, factors F f) →
      ∃ (Φ : Parameters → ℂ) (V : Set Parameters),
        IsMeromorphicOn 𝓘(ℂ, Parameters) Φ V ∧ V ⊆ U ∧
        (∀ ν ∈ V, ∀ i j : Fin r, i < j →
          AnalyticAt ℂ (Λ i j) (shift ν i j) ∧ AnalyticAt ℂ (Λ i j) (1 + shift ν i j)) ∧
        (∀ ν₀ : Parameters,
          (∀ i j : Fin r, i < j → l j + (ν₀ j).re ≤ l i + (ν₀ i).re) →
          (∀ i j : Fin r, i < j → ¬ ∀ x : Ideles K,
            ((χ i j).onIdeles x : ℂ) *
                (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ shift ν₀ i j =
              (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ)) →
          ∃ T ∈ 𝓝 ν₀, ∃ h : Parameters → ℂ, DifferentiableOn ℂ h T ∧ Set.EqOn Φ h (T ∩ V)) ∧
        ∀ (F : Place → Parameters → ComplexFunctions) (f : D.cocycle.Extension → ℂ),
          (∀ v, IsKPComplexKFiniteFlatFamily (k v) (F v)) → factors F f →
          let archimedean (ν : Parameters) :=
            ∏ v : Place, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν) *
              J v (s v + ν) (F v (s v + ν))
          (∃ V' : Set Parameters, V' ⊆ V ∧ IsMeromorphicOn 𝓘(ℂ, Parameters) archimedean V' ∧
            ∀ ν ∈ V', Φ ν * archimedean ν =
              (Real.pi : ℂ) ^ (Fintype.card Place * roots.card) *
                (∏ p ∈ roots, Λ p.1 p.2 (1 + shift ν p.1 p.2)) * W (Eis ν f)) ∧
          (IsKPAdelicExceptionalCharacter D c ω →
            ∀ θ : (D.cocycle.Extension → ℂ) → D.cocycle.Extension → ℂ,
              IsKPExceptionalResidue D sections Λ Eis U θ →
            Tendsto
              (fun ν : Parameters =>
                Φ ν * (∏ p ∈ roots,
                  kpFiniteRootLFunction n k s p.1 p.2 (Λ p.1 p.2) (shift ν p.1 p.2))⁻¹ *
                ∏ v : Place, kpComplexCoordinateJacquetIntegral (F v (s v)))
              (𝓝[V] 0) (𝓝 ((a : ℂ) * W (θ f))))

end Continuation

open KTheory GlobalClassFieldTheory.Reciprocity

/-- The compact-finite version of the continuation, singularity bound and residue of the finite Whittaker coefficient in
Corollary II.2.4 of Kazhdan and Patterson (§II.2, pp. 121–122), for their adelic
cover over a totally imaginary number field. The local splittings over `ℂ` are supplied with their
continuity and projection properties. The rational lift is the one formed from the inverse
Steinberg defects for the source Hilbert pairing. -/
def KPFiniteWhittakerContinuationKFiniteStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K]
    [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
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
    (hTor : Function.Injective (typeATorusQuotientProjection r K)),
    let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
    ∀ [∀ v, TopologicalSpace (D.localCocycle v).Extension]
      [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
      (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
      (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
      (ε : rootsOfUnity n K →* ℂˣ) (j : KPComplexPlaceLiftFamily D),
      Function.Injective ε → IsKPComplexPlaceSplitting D j →
      KPFiniteWhittakerContinuationKFiniteProperties D c hOpen hπ
        (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
        (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
        (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
        ε j

end Langlands.KazhdanPatterson

