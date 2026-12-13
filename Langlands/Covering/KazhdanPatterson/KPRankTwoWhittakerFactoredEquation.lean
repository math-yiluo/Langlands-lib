import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerSectionFactors
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerProductEquation

/-! # The finite expression with a factored Eisenstein section -/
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

omit [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
private theorem invariant_sum_of_levelAway
    {σ : RationalGL K 2 →* D.cocycle.Extension} {f₀ f : E → ℂ}
    (hsum : ∀ g : E, f₀ g = ∑' t : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ,
      f (σ (diagonalMatrixUnits K (Quotient.out t)) * g))
    {T : Finset V} (hinv : ∀ x ∈ D.liftedLevelAway (T : Set V), ∀ g : E, f (g * x) = f g)
    {v : V} (hv : v ∉ T) (x : (D.localCocycle v).Extension) (hx : x ∈ D.liftedLevel v) (g : E) :
    f₀ (g * D.localEmbedding v x) = f₀ g := by
  rw [hsum, hsum]
  refine tsum_congr fun t => ?_
  rw [← mul_assoc]
  apply hinv
  refine D.mem_liftedLevelAway_iff.mpr ⟨RestrictedProduct.mulSingle D.liftedLevel v x, ?_, ?_, rfl⟩
  · intro j
    by_cases hj : j = v
    · subst j
      rwa [RestrictedProduct.mulSingle_eq_same]
    · rw [RestrictedProduct.mulSingle_eq_of_ne _ _ hj]
      exact one_mem _
  · intro j hj
    exact RestrictedProduct.mulSingle_eq_of_ne _ _ (fun h : j = v => hv (h ▸ hj))

set_option maxHeartbeats 4000000 in
/-- The product formula with the section and its common finite factor,
including invariance at the omitted places. -/
theorem exists_kpRankTwoWhittakerFactoredEquation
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
    (G : Place → Parameters → Langlands.GeneralLinear 2 ℂ → ℂ)
    (hG : ∀ w, IsKPComplexFlatFamily (k w) (G w))
    (hJ : ∀ w, kpComplexCoordinateJacquetIntegral (G w (s w)) ≠ 0)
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
          ((kpRankTwoLocalRootAbs D (.inl v) x : ℂ) ^ (z / 2)) * F z (.inl v) g) :
    letI := D.adelicTopology
    let sections := kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω
    ∃ f₀ ∈ sections, ∃ C : kpFiniteAdelicCover D → ℂ,
      IsKPComplexSectionFactorization D j f₀ C (fun w => G w (s w)) ∧
      (∀ A : Place → Parameters → Langlands.GeneralLinear 2 ℂ → ℂ,
        (∀ w, IsKPComplexFlatFamily (k w) (A w)) →
          ∃ g ∈ sections, IsKPComplexSectionFactorization D j g C (fun w => A w (s w))) ∧
      (∀ v : FinitePlace K, v ∉ S → ∀ x ∈ D.liftedLevel (.inl v), ∀ g : E,
        f₀ (g * D.localEmbedding (.inl v) x) = f₀ g) ∧
    ∃ B : ℂ → ℂ, Differentiable ℂ B ∧ (∀ z, B z ≠ 0) ∧
    ∀ z : ℂ, 1 - l 0 + l 1 < z.re → ∀ x : D.RestrictedLocalCovers,
      B z * kpRankTwoJacquetLineProduct s (fun w t => kpComplexCoordinateJacquetIntegral (G w t)) z *
        (∑' q : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ.val,
          (∏ w : Place, kpRankTwoWhittakerLocalWeight D S hB ωStar (.inr w) (y q.out (.inr w)) *
            ((kpRankTwoLocalRootAbs D (.inr w) (y q.out (.inr w)) : ℂ) ^ (z / 2))) *
          ∏' v : FinitePlace K,
            letI : MeasurableSpace (placeCompletion K (.inl v)) := borel _
            kpRankTwoWhittakerLocalJacquetIntegral (u v)
              (ψ.compAddMonoidHom (kpAdeleSingle (.inl v))) (μ v) (F z (.inl v))
              (y q.out (.inl v)) (w₀ v) (x (.inl v))) =
        borelWhittakerCoefficient U ψ₀
          (kpEisensteinSeries D σ.val (flatBorelFamily p f₀ (z • kpRankTwoRootDirection)))
          (kpRankTwoWhittakerFiniteArgument D (y ![a, 1]) x) := by
  let := D.adelicTopology
  intro sections
  let T : Finset V := S.image Sum.inl ∪ Finset.univ.image Sum.inr
  have hTS (v : FinitePlace K) (hv : v ∈ S) : Sum.inl v ∈ T := by simp [T, hv]
  have hT (w : Place) : Sum.inr w ∈ T := by simp [T]
  obtain ⟨hc, hω'⟩ := hStar.1
  have hε (b : rootsOfUnity n K) (hb : inl D.cocycle b ∈ kpRankTwoWhittakerAdelicTorus D S) :
      ωStar ⟨_, hb⟩ = ε b :=
    (hω'.2.1 ⟨_, inl_mem_kpPowerCenterPreimage D 0 b⟩).trans (hω.2.1.2.1 b)
  obtain ⟨C, hC⟩ := exists_kpRankTwoWhittakerFiniteFactor D hj σ.property ε hB ωStar hε ω hc
    hω'.2.1 hdiag (F 0) T
  have hsec := fun (A : Place → Parameters → Langlands.GeneralLinear 2 ℂ → ℂ)
      (h : ∀ w, IsKPComplexFlatFamily (k w) (A w)) =>
    exists_kpRankTwoWhittakerSections D U L hB ωStar ε hω.1 w₀ F hF hFt hFu hOpen hπ σ.property
      hL ω hω hStar y hy hle hcent hA hconj hsep hj s h T hTS hT hdiag
  obtain ⟨f₀, hf₀, f, hf, hsum, hinv, hfac⟩ := hsec G hG
  refine ⟨f₀, hf₀, C, ?_, ?_, ?_, ?_⟩
  · refine hC _ (fun w => (hG w).1 (s w))
      (kpRankTwoWhittakerProductFactors_level D j ε (hF 0) _ hTS hT) f₀ f hsum ?_
    simpa only [zero_smul, add_zero, flatBorelFamily_zero] using hfac 0
  · intro A h
    obtain ⟨g₀, hg₀, g, _, hgSum, _, hgFac⟩ := hsec A h
    refine ⟨g₀, hg₀, hC _ (fun w => (h w).1 (s w))
      (kpRankTwoWhittakerProductFactors_level D j ε (hF 0) _ hTS hT) g₀ g hgSum ?_⟩
    simpa only [zero_smul, add_zero, flatBorelFamily_zero] using hgFac 0
  · intro v hv x hx g
    exact invariant_sum_of_levelAway D hsum hinv (v := .inl v) (by simp [T, hv]) x hx g
  · exact exists_kpRankTwoWhittakerProductEquation D hOpen hπ hA σ ε hProd hj L ω l hω.2.1 hl
      ωStar hStar hB U ψ hψ ψ₀ hψK hψarch a ha w₀ F hF hw u hu μ hμ y hy k s hdiag G hG hJ
      f₀ hf₀ f hf hsum T hTS hT hinv hfac

end Langlands.KazhdanPatterson
