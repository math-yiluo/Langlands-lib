import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerProductInputs

/-! # The finite expression in the rank-two Eisenstein product formula -/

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

set_option maxHeartbeats 3200000 in
/-- A flat tensor with the prescribed finite factors and nonvanishing initial complex
Jacquet values gives the finite sum, up to a common entire unit and the complex Jacquet
product, throughout the right half-plane of absolute convergence. -/
theorem exists_kpRankTwoWhittakerProductEquation
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : rootsOfUnity n K, a ^ n = 1)
    (σ : {lift : RationalGL K 2 →* E // ∀ γ, p (lift γ) = AdelicGL.rational K 2 γ})
    (ε : rootsOfUnity n K →* ℂˣ) (hProd : KPRankTwoEisensteinWhittakerProductAt D σ ε)
    {j : KPComplexPlaceLiftFamily D} (hj : IsKPComplexPlaceSplitting D j)
    {S : Finset (FinitePlace K)} (L : KPRankTwoWhittakerLevels D S)
    (ω : kpPowerCenterPreimage D 0 →* ℂˣ) (l : Fin 2 → ℝ)
    (hω : IsKPEisensteinCharacter D 0 σ.val ε ω) (hl : IsKPEisensteinExponent D 0 ω l)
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
    (f₀ : E → ℂ) (hf₀ : f₀ ∈ kpEisensteinSections D 0 σ.val hOpen hπ hA σ.property ω)
    (f : E → ℂ) (hf : f ∈ (letI := D.adelicTopology
      borelInducedFunctions p U (kpRankTwoWhittakerAdelicTorus D S) hB ωStar))
    (hsum : ∀ g : E, f₀ g = ∑' t : (Fin 2 → Kˣ) ⧸ kpRationalPowerCenterTorus D 0 σ.val,
        f (σ.val (diagonalMatrixUnits K (Quotient.out t)) * g))
    (T : Finset V) (hTS : ∀ v ∈ S, Sum.inl v ∈ T) (hT : ∀ w : Place, Sum.inr w ∈ T)
    (hinv : ∀ x ∈ D.liftedLevelAway (T : Set V), ∀ g : E, f (g * x) = f g)
    (hfac : ∀ (z : ℂ) (x : D.RestrictedLocalCovers),
      flatBorelFamily p f (z • kpRankTwoRootDirection) (D.coverMap x) =
        ∏ᶠ v, kpRankTwoWhittakerProductFactors D j ε (F z)
          (fun w => G w (s w + z • kpRankTwoRootDirection)) v (x v)) :
    letI := D.adelicTopology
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
  let := D.adelic_isTopologicalGroup hOpen
  let u' : ∀ v : V, Multiplicative (placeCompletion K v) →* (D.localCocycle v).Extension
    | .inl v => u v
    | .inr w => kpLocalUpperRootLift D hA (.inr w)
  let w' : ∀ v : V, (D.localCocycle v).Extension
    | .inl v => w₀ v
    | .inr w => j w (GeneralLinear.permutation 2 ℂ Fin.revPerm)
  let μ' : ∀ v : V, @Measure (placeCompletion K v) (borel _)
    | .inl v => μ v
    | .inr w => kpComplexPlaceMeasure w
  have hw' : ∀ᶠ v in cofinite, w' v ∈ D.liftedLevel v := by
    apply eventually_cofinite.mpr
    apply T.finite_toSet.subset
    rintro (v | w) hv
    · exact hTS v (Classical.byContradiction fun h => hv (hw v h).1)
    · exact hT w
  have hμ' : ∀ᶠ v : FinitePlace K in cofinite,
      μ' (.inl v) (O (.inl v) : Set (placeCompletion K (.inl v))) = 1 := by
    apply eventually_cofinite.mpr
    apply S.finite_toSet.subset
    exact fun v hv => Classical.byContradiction fun h => hv ((hμ v).volume_integers hψ h)
  have he := hProd hOpen hπ U ψ hψ.1 hψ.2.1 hψ.2.2.1 u' (by
    rintro (v | w) x
    · exact hu v x
    · exact kpLocalUpperRootLift_spec D U hA (.inr w) x) w' (by
    rintro (v | w)
    · by_cases hv : v ∈ S
      · exact ((hF 0).2.2 ⟨v, hv⟩).1
      · exact (hw v hv).2
    · exact hj.rankTwo_weyl D j w) hw' μ' (by
    rintro (v | w)
    · exact (hμ v).1
    · exact kpComplexPlaceMeasure_isAddHaarMeasure w) hμ' y hy
  obtain ⟨κ, hκ, hκeq⟩ := he
  obtain ⟨hc, hωs⟩ := hStar.1
  have hε (b : rootsOfUnity n K) (hb : inl D.cocycle b ∈ kpRankTwoWhittakerAdelicTorus D S) :
      ωStar ⟨_, hb⟩ = ε b :=
    (hωs.2.1 ⟨_, inl_mem_kpPowerCenterPreimage D 0 b⟩).trans (hω.2.1 b)
  have harch := exists_kpRankTwoWhittakerArchimedeanProduct D hj hA σ.val σ.property y hy S hB
    ωStar ε hε ω hc hωs.2.1 k s hdiag ψ₀ hψarch a G hG
  obtain ⟨B, hBdiff, hBne, hBeq⟩ := harch
  rw [← ha] at hBeq
  refine ⟨fun z => κ * B z, (differentiable_const _).mul hBdiff,
    fun z => mul_ne_zero hκ (hBne z), ?_⟩
  intro z hz x
  let ν := z • kpRankTwoRootDirection
  have hν : ν ∈ kpEisensteinConvergenceSet l :=
    mem_kpEisensteinConvergenceSet_of_kpRankTwoRootDifference (by simpa only [ν, kpRankTwoRootDifference_smul_direction] using hz)
  let G' := fun w => G w (s w + ν)
  have hG' (w : Place) : G' w ≠ 0 := (hG w).ne_zero_of_jacquet (hJ w) _
  have heq := (hκeq S ω l hω hl hc hB ωStar hωs f₀ hf₀ f hf hsum T hinv ν hν
    (kpRankTwoWhittakerProductFactors D j ε (F z) G')
    (kpRankTwoWhittakerProductFactors_ne_zero D j ε hj (hF z) hG')
    (kpRankTwoWhittakerProductFactors_level D j ε (hF z) G' hTS hT) (hfac z)
    (kpRankTwoWhittakerMixedLift D (y ![a, 1]) x)).2
  have hrat := kpEisensteinFlatFamily_rationalInvariant D 0 hOpen hπ hA σ.val σ.property ω hf₀ ν
  rw [borelWhittakerCoefficient_kpRankTwoWhittakerFiniteArgument D U hA ψ₀ hψK a _ _
    (hy ![a, 1]) hrat, ← ha, heq, mul_assoc κ, mul_assoc κ, ← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro q
  simp only [kpRankTwoWhittakerMixedLift_inl, kpRankTwoWhittakerMixedLift_inr]
  rw [← mul_assoc, ← hBeq z q.out]
  rfl

end Langlands.KazhdanPatterson
