import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerFactoredEquation
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerAnalyticGluingKFinite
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
coefficient of a fixed archimedean translate of a compact-finite section’s residue. -/
theorem exists_kpRankTwoWhittakerResidueFormulaKFinite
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
    (hCor : KPFiniteWhittakerContinuationKFiniteProperties D 0 hOpen hπ hA σ.val σ.property ε j)
    (hωex : IsKPAdelicExceptionalCharacter D 0 ω)
    (χ : Fin 2 → Fin 2 → HeckeCharacter K)
    (hχ : ∀ i j : Fin 2, i < j → IsKPRootPowerHeckeCharacter D 0 ω i j (χ i j))
    (Λ : Fin 2 → Fin 2 → ℂ → ℂ)
    (hΛ : ∀ i j : Fin 2, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : Parameters → (E → ℂ) → E → ℂ) (Ω : Set Parameters)
    (hEis : ∀ ν ∈ kpEisensteinConvergenceSet l,
      ∀ f ∈ kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω, ∀ F : Parameters → E → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ.val (F ν))
    (hEismer : ∀ f ∈ kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω, ∀ g : E,
      IsMeromorphicOn 𝓘(ℂ, Parameters) (fun ν => Eis ν f g) Ω)
    (θ : (E → ℂ) → E → ℂ)
    (hθ : IsKPExceptionalResidue D (kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω) Λ Eis Ω θ)
    (hθinv : letI := D.adelicTopology
      ∀ f ∈ kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω,
        θ f ∈ continuousRationalInvariantFunctions σ.val)
    (hθright : ∀ f ∈ kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω, ∀ (h : kpFiniteAdelicCover D),
      θ (fun x => f (x * h.val)) = fun x => θ f (x * h.val))
    (hlin : let M := kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω
      (∀ f ∈ M, ∀ g ∈ M, θ (f + g) = θ f + θ g) ∧ ∀ (b : ℂ), ∀ f ∈ M, θ (b • f) = b • θ f)
    (hχarch : ∀ i j : Fin 2, i < j →
      ∀ (v : Place) (z : (Langlands.Global.InfiniteCompletion K v)ˣ),
        ((χ i j).infiniteComponent v z : ℂ) =
          kpComplexCharacter ((n : ℤ) * (k v i - k v j)) ((n : ℂ) * (s v i - s v j))
            (kpComplexPlaceUnit v z))
    (J : Place → Parameters → Functions →ₗ[ℂ] ℂ)
    (hJ : ∀ v, IsKPComplexEntireJacquetContinuation (k v) (J v))
    (hnz : ∀ (k : Fin 2 → ℤ) (s : Parameters), s ∈ kpComplexDominantRegion 2 →
      ∃ F, IsKPComplexKFiniteFlatFamily k F ∧ kpComplexCoordinateJacquetIntegral (F s) ≠ 0)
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
        ∃ f ∈ kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω,
          (∀ v : FinitePlace K, v ∉ S → ∀ x ∈ D.liftedLevel (.inl v), ∀ g : E,
            f (g * D.localEmbedding (.inl v) x) = f g) ∧
          ∃ C : ℂ, C ≠ 0 ∧ ∀ h : Torus, AdelicGL.infinite K 2 (p h.val) = 1 →
            ρ h = C * borelWhittakerCoefficient U ψ
              (fun g => θ f (g * kpRankTwoWhittakerArchimedeanTranslate D (y ![a, 1]))) h.val := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup hOpen
  have hdom (w : Place) : s w ∈ kpComplexDominantRegion 2 := by
    have hs := (hωex.eq_of_infiniteComponent (i := 0) (j := 1) (by decide)
      (hχ 0 1 (by decide)) (hχarch 0 1 (by decide) w)).2
    have hh := congrArg Complex.re hs
    simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero, Complex.one_re] at hh
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) |
      exact pos_of_mul_pos_right (hh ▸ zero_lt_one) (Nat.cast_nonneg n)
  choose G hG hJ₀ using fun w =>
    hnz (k w) (s w) (hdom w)
  have hJbase (w : Place) : J w (s w) (G w (s w)) ≠ 0 := by
    rw [(hJ w _ (hG w).1).2 _ (hdom w)]
    exact hJ₀ w
  have hJline (z : ℂ) (hz : 0 < z.re) :
      kpRankTwoJacquetLineProduct s (fun w t => J w t (G w t)) z =
        kpRankTwoJacquetLineProduct s (fun w t => kpComplexCoordinateJacquetIntegral (G w t)) z := by
    apply Finset.prod_congr rfl
    intro w _
    apply (hJ w _ (hG w).1).2
    intro i j hij
    have hi : i = 0 := by omega
    have hj' : j = 1 := by omega
    rw [hi, hj', Pi.add_apply, Pi.add_apply, add_sub_add_comm,
      ← kpRankTwoRootDifference_apply (z • kpRankTwoRootDirection), kpRankTwoRootDifference_smul_direction, Complex.add_re]
    exact add_pos (hdom w 0 1 (by decide)) hz
  obtain ⟨f₀, hf₀, R, hfac, hstable, hinv, B, hdiff, hne, heq⟩ :=
    exists_kpRankTwoWhittakerFactoredEquation D hOpen hπ hA σ ε hProd hj L ω l hω hl ωStar hStar hB
      U ψ hψ ψ₀ hψK hψarch a ha w₀ F hF hw u hu μ hμ y hy k s hdiag G (fun w => (hG w).1) hJ₀ hL hle hcent hconj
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
  have hfk : f₀ ∈ kpArchimedeanFiniteEisensteinSections D σ.val 0 hOpen hπ hA σ.property ω :=
    ⟨hf₀, IsKPComplexSectionFactorization.rankTwo_isInfiniteCompactFinite D hj hfac
      (fun w => ((hG w).2 (s w)).2)⟩
  obtain ⟨Φ, b, C, hC, hmer, hright, hlim⟩ :=
    exists_kpRankTwoWhittakerContinuationKFinite_of_product D 0 hOpen hπ hA σ.val σ.property ε hj
      hCor hω.2.1 hl hωex χ hχ Λ hΛ Eis Ω hEis hEismer θ hθ hθinv hθright hlin ψ₀ hψcont hψK
      hψne hψarch k s hχarch J hJ G hG hdom x localSum B hdiff (hne 0)
      (b₁ := max (1 - l 0 + l 1) 0) (fun z _ => hne z) hJbase f₀ hfk R hfac hstable (by
        intro z hz h
        rw [hJline z ((le_max_right _ _).trans_lt hz)]
        exact heq z ((le_max_left _ _).trans_lt hz) (yh h))
  refine ⟨fun h => C * borelWhittakerCoefficient U₀ ψ₀ (θ f₀) (x h),
    ⟨Φ, b, hmer, hright, hlim⟩, f₀, hfk, hinv, C, hC, ?_⟩
  intro h hh
  rw [hU, ha]
  have he := borelWhittakerCoefficient_kpRankTwoWhittakerFiniteArgument_of_infinite_eq_one
    D U₀ hA ψ₀ hψK a t (yh h) (hy ![a, 1]) (hyhinf h hh) (hθinv f₀ hfk).2
  rw [hyh h] at he
  exact congrArg (C * ·) he

end Langlands.KazhdanPatterson
