import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerFactoredEquation
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerAnalyticGluing
import Langlands.Covering.KazhdanPatterson.KPComplexOpenCellJacquet
import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw

/-! # The finite residue as an exceptional Whittaker coefficient -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter _root_.MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open KTheory (placeCompletion)
open NumberField (IsTotallyComplex)
open NormalizedTwoCocycle.Extension (projection inl)
open GroupScheme.GeneralLinear (diagonalMatrixUnits)
open Langlands.Archimedean
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel
    (kpNumberFieldIntegralRings (K := K)) (kpNumberFieldTamePlaces (K := K) n) 2)
    (rootsOfUnity n K))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]

local notation "V" => KTheory.NumberFieldPlace K
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "Place" => NumberField.InfinitePlace K
local notation "Parameters" => Fin 2 → ℂ
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
open scoped commutatorElement
open Langlands.Analysis.Meromorphic KPComplexOpenCell
open scoped Manifold
local notation "Functions" => (Langlands.GeneralLinear 2 ℂ → ℂ)
local notation "Torus" => kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D

set_option maxHeartbeats 4800000 in
/-- The analytic residue is a common nonzero multiple of the Whittaker
coefficient of a single exceptional residue on the finite arguments. -/
theorem exists_kpRankTwoWhittakerResidueFormula
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (σ : {lift : RationalGL K 2 →* E // ∀ γ, p (lift γ) = AdelicGL.rational K 2 γ})
    (ε : rootsOfUnity n K →* ℂˣ) (hProd : KPRankTwoEisensteinWhittakerProductAt D σ ε)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    {S : Finset (FinitePlace K)} (L : KPRankTwoWhittakerLevels D S)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (l : Fin 2 → ℝ)
    (hω : IsKPRankTwoWhittakerCharacter D L σ.val ε ω) (hl : IsKPEisensteinExponent D 0 ω l)
    (ωStar : kpRankTwoWhittakerAdelicTorus D S →* ℂˣ)
    (hStar : IsKPRankTwoWhittakerExtension D L σ.val ω ωStar)
    (hB : kpRankTwoWhittakerAdelicTorus D S ≤ borelPreimage p)
    (U : letI := D.adelicTopology
      UnipotentLiftFamily p σ.val)
    (ψ : AddChar (Adeles K) Circle) (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (ψ₀ : AddChar (Adeles K) Circle) (hψK : ∀ a : K, ψ₀ (algebraMap K (Adeles K) a) = 1)
    (hψarch : ∀ (w : Place) (x : Langlands.Global.InfiniteCompletion K w),
      ψ₀ (HeckeFunctionalEquation.infiniteAdditiveInclusion K w x) =
        Langlands.LocalFactor.Archimedean.complexStandardCharacter
          (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (IsTotallyComplex.isComplex w) x))
    (a : Kˣ) (ha : ψ = ψ₀.compAddMonoidHom (AddMonoidHom.mulLeft (algebraMap K (Adeles K) (a : K))))
    (w₀ : ∀ v : FinitePlace K, (D.localCocycle (.inl v)).Extension)
    (F : ℂ → ∀ v : V, (D.localCocycle v).Extension → ℂ)
    (hF : ∀ z, IsKPRankTwoWhittakerTestFamily D U L (fun v => w₀ v.val) (F z))
    (hw : ∀ v : FinitePlace K, v ∉ S → w₀ v ∈ D.liftedLevel (.inl v) ∧
      projection (D.localCocycle (.inl v)) (w₀ v) =
        GeneralLinear.permutation 2 (placeCompletion K (.inl v)) Fin.revPerm)
    (u : ∀ v : FinitePlace K,
      Multiplicative (placeCompletion K (.inl v)) →* (D.localCocycle (.inl v)).Extension)
    (hu : ∀ (v : FinitePlace K) (x : Multiplicative (placeCompletion K (.inl v))),
      u v x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) ∧
        ((projection (D.localCocycle (.inl v)) (u v x) : RationalGL (placeCompletion K (.inl v)) 2) :
          Matrix (Fin 2) (Fin 2) (placeCompletion K (.inl v))) 0 1 = Multiplicative.toAdd x)
    (μ : ∀ v : FinitePlace K, @Measure (placeCompletion K (.inl v)) (borel _))
    (hμ : ∀ v, IsKPRankTwoSelfDualHaar v (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v))
    (y : (Fin 2 → Kˣ) → D.RestrictedLocalCovers)
    (hy : ∀ γ, D.coverMap (y γ) = σ.val (diagonalMatrixUnits K γ))
    (k : Place → Fin 2 → ℤ) (s : Place → Parameters)
    (hdiag : ∀ (w : Place) (d : Fin 2 → ℂˣ),
      (ω (kpComplexPlaceDiagonalLift D 0 (IsTotallyComplex.isComplex w)
        ((D.localEmbedding (.inr w)).comp (j w)) (hj.rankTwo_projection D w) d) : ℂ) =
        ∏ i, kpComplexCharacter (k w i) (s w i) (d i))
    (hL : ∀ v, IsOpen (KPRankTwoWhittakerLevels.localLevel D L v :
      Set (D.localCocycle (.inl v)).Extension))
    (hle : torusScalarPowerSubgroup (U := Kˣ) 0 n 2 ≤ kpRationalPowerCenterTorus D 0 σ.val)
    (hcent : ∀ m ∈ kpPowerCenterPreimage D 0, ∀ t : Fin 2 → Kˣ,
      m * σ.val (diagonalMatrixUnits K t) = σ.val (diagonalMatrixUnits K t) * m)
    (hconj : ∀ (v : FinitePlace K), v ∈ S → ∀ k ∈ KPRankTwoWhittakerLevels.localLevel D L v,
      (w₀ v)⁻¹ * k * w₀ v ∈ KPRankTwoWhittakerLevels.localLevel D L v)
    (hsep : ∀ (v : FinitePlace K), v ∉ S → ∀ t ∈ kpLocalTorusPreimage D (.inl v),
      t ∉ kpRankTwoWhittakerLocalTorus D S (.inl v) → 
        ∃ k ∈ D.liftedLevel (.inl v), k ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) ∧
        ∃ b : rootsOfUnity n K, b ≠ 1 ∧ ⁅t, k⁆ = inl _ b)
    (hFu : ∀ (z : ℂ) (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalUnipotent D U (.inl v) → F z (.inl v) (x * g) = F z (.inl v) g)
    (hFt : ∀ (z : ℂ) (v : FinitePlace K) (x g : (D.localCocycle (.inl v)).Extension),
      x ∈ kpRankTwoWhittakerLocalTorus D S (.inl v) →
        F z (.inl v) (x * g) = kpRankTwoWhittakerLocalWeight D S hB ωStar (.inl v) x *
          ((kpRankTwoLocalRootAbs D (.inl v) x : ℂ) ^ (z / 2)) * F z (.inl v) g)
    (yh : Torus → D.RestrictedLocalCovers) (hyh : ∀ h, D.coverMap (yh h) = h.val)
    (hyhinf : ∀ h, AdelicGL.infinite K 2 (p h.val) = 1 → ∀ w : Place, yh h (.inr w) = 1)
    (hψcont : Continuous ψ₀) (hψne : ∃ x, ψ₀ x ≠ 1)
    (hCor : KPFiniteWhittakerContinuationProperties D 0 hOpen hπ hA σ.val σ.property ε j)
    (hωex : IsKPAdelicExceptionalCharacter D 0 ω)
    (χ : Fin 2 → Fin 2 → HeckeCharacter K)
    (hχ : ∀ i j : Fin 2, i < j → IsKPRootPowerHeckeCharacter D 0 ω i j (χ i j))
    (Λ : Fin 2 → Fin 2 → ℂ → ℂ)
    (hΛ : ∀ i j : Fin 2, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : Parameters → (E → ℂ) → E → ℂ) (Ω : Set Parameters)
    (hEis : ∀ ν ∈ kpEisensteinConvergenceSet l,
      ∀ f ∈ kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω, ∀ F : Parameters → E → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ.val (F ν))
    (hEismer : ∀ f ∈ kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω, ∀ g : E,
      IsMeromorphicOn 𝓘(ℂ, Parameters) (fun ν => Eis ν f g) Ω)
    (θ : (E → ℂ) → E → ℂ)
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω) Λ Eis Ω θ)
    (hθinv : letI := D.adelicTopology
      ∀ f ∈ kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω,
        θ f ∈ continuousRationalInvariantFunctions σ.val)
    (hθright : ∀ f ∈ kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω, ∀ (h : E),
      θ (fun x => f (x * h)) = fun x => θ f (x * h))
    (hχarch : ∀ i j : Fin 2, i < j →
      ∀ (v : Place) (z : (Langlands.Global.InfiniteCompletion K v)ˣ),
        ((χ i j).infiniteComponent v z : ℂ) =
          kpComplexCharacter ((n : ℤ) * (k v i - k v j)) ((n : ℂ) * (s v i - s v j))
            (kpComplexPlaceUnit v z))
    (J : Place → Parameters → Functions →ₗ[ℂ] ℂ)
    (hJ : ∀ v, IsKPComplexEntireJacquetContinuation (k v) (J v))
    : letI := D.adelicTopology
      ∃ ρ : kpAdelicTorusPreimage (K := K) (n := n) (r := 2) D → ℂ,
        IsKPRankTwoWhittakerAnalyticResidue D σ
          (fun z γ => ∏ w : Place,
            kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr w) (y γ (.inr w)) *
              ((kpRankTwoLocalRootAbs D (.inr w) (y γ (.inr w)) : ℂ) ^ (z / 2)))
          (fun z h γ v =>
            letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
            kpRankTwoWhittakerLocalJacquetIntegral (u v)
              (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) (F z (.inl v))
              (y γ (.inl v)) (w₀ v) (yh h (.inl v)))
          ρ ∧
        ∃ f ∈ kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω,
          (∀ v : FinitePlace K, v ∉ S → ∀ x ∈ D.liftedLevel (.inl v), ∀ g : E,
            f (g * D.localEmbedding (.inl v) x) = f g) ∧
          ∃ C : ℂ, C ≠ 0 ∧ ∀ h : Torus, AdelicGL.infinite K 2 (p h.val) = 1 →
            ρ h = C * borelWhittakerCoefficient U ψ (θ f) h.val := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  choose δ φ hδ hφ hJent hJ₀ using fun w => exists_jacquetIntegral_ne_zero (k w) (s w)
  let G := fun w => openCellSection (k w) (δ w) (φ w)
  have hG (w : Place) : IsKPComplexFlatFamily (k w) (G w) :=
    isKPComplexFlatFamily_openCellSection (k w) (hδ w) (hφ w)
  obtain ⟨f₀, hf₀, R, hfac, hstable, hinv, B, hdiff, hne, heq⟩ :=
    exists_kpRankTwoWhittakerFactoredEquation D hOpen hπ hA σ ε hProd hj L ω l hω hl ωStar hStar hB
      U ψ hψ ψ₀ hψK hψarch a ha w₀ F hF hw u hu μ hμ y hy k s hdiag G hG hJ₀ hL hle hcent hconj
      hsep hFu hFt
  let t := y ![a, 1]
  let x (h : Torus) := kpRankTwoWhittakerFiniteArgument D t (yh h)
  let localSum (z : ℂ) (h : Torus) :=
        (∑' q : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ.val,
          (∏ w : Place, kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr w) (y q.out (.inr w)) *
            ((kpRankTwoLocalRootAbs D (.inr w) (y q.out (.inr w)) : ℂ) ^ (z / 2))) *
          ∏' v : FinitePlace K,
            letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
            kpRankTwoWhittakerLocalJacquetIntegral (u v)
              (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) (F z (.inl v))
              (y q.out (.inl v)) (w₀ v) (yh h (.inl v)))
  let U₀ := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ.val hA σ.property
  have hU : U = U₀ := kpRankTwoUnipotentLiftFamily_eq D U U₀
  rw [hU] at heq
  obtain ⟨Φ, b, C, hC, hmer, hright, hlim⟩ := exists_kpRankTwoWhittakerContinuation_of_product D 0
    hOpen hπ hA σ.val σ.property ε j hCor hω.2.1 hl hωex χ hχ Λ hΛ Eis Ω hEis hEismer θ hθ
    hθinv hθright ψ₀ hψcont hψK hψne hψarch k s hχarch J hJ δ φ hδ hφ x localSum B hdiff
    (hne 0) (b₁ := 1 - l 0 + l 1) (fun z _ => hne z) hJent hJ₀ f₀ hf₀ R hfac hstable
    (fun z hz h => heq z hz (yh h))
  let e := kpRankTwoWhittakerArchimedeanTranslate D t
  refine ⟨fun h => C * borelWhittakerCoefficient U₀ ψ₀ (θ f₀) (x h),
    ⟨Φ, b, hmer, hright, hlim⟩, fun g => f₀ (g * e),
    kpEisensteinSections_comp_mul_right D 0 hOpen hπ hA σ.val σ.property hf₀ e, ?_, C, hC, ?_⟩
  · intro v hv m hm g
    have hc : Commute e (D.localEmbedding (.inl v) m) :=
      kpRankTwoWhittakerArchimedeanTranslate_commute D t v m
    change f₀ (g * D.localEmbedding (.inl v) m * e) = f₀ (g * e)
    rw [mul_assoc, ← hc.eq, ← mul_assoc, hinv v hv m hm]
  · intro h hh
    rw [hθright f₀ hf₀ e, hU, ha]
    have he := borelWhittakerCoefficient_kpRankTwoWhittakerFiniteArgument_of_infinite_eq_one
      D U₀ hA ψ₀ hψK a t (yh h) (hy ![a, 1]) (hyhinf h hh) (hθinv f₀ hf₀).2
    rw [hyh h] at he
    exact congrArg (C * ·) he

end Langlands.KazhdanPatterson
