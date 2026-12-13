import Langlands.Covering.KazhdanPatterson.KPRankTwoFiniteWhittakerLine

/-! # Corollary II.2.4 on the rank-two root line -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Set NumberField
open Langlands.Analysis.Meromorphic Langlands.Covering.GenuineAutomorphic Langlands.Global
open Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open NormalizedTwoCocycle.Extension (projection)
open scoped _root_.Topology Manifold

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [IsTotallyComplex K]
  [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K 2 →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
  (ε : A →* ℂˣ) (j : KPComplexPlaceLiftFamily D)

local notation "Parameters" => (Fin 2 → ℂ)
local notation "Place" => NumberField.InfinitePlace K
local notation "Functions" => (Langlands.GeneralLinear 2 ℂ → ℂ)
local notation "E" => D.cocycle.Extension
local notation "Coordinates" => (InversionRoot (Fin.revPerm : Equiv.Perm (Fin 2)) → ℂ)

omit [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)] [NeZero n] in
/-- The finite root factor on the rank-two line is meromorphic. -/
theorem meromorphic_kpRankTwoFiniteRootLFunction
    (k : Place → Fin 2 → ℤ) (s : Place → Parameters) {Λ : ℂ → ℂ} (hΛ : Meromorphic Λ) :
    Meromorphic (fun z => kpFiniteRootLFunction n k s 0 1 Λ ((n : ℂ) * z)) := by
  have hlin : AnalyticOnNhd ℂ (fun z : ℂ => (n : ℂ) * z) univ :=
    fun _ _ => analyticAt_const.mul analyticAt_id
  have hΛ' : Meromorphic (fun z : ℂ => Λ ((n : ℂ) * z)) :=
    fun z => hΛ.comp_analyticOnNhd hlin z (mem_univ z)
  refine hΛ'.fun_mul (Meromorphic.fun_prod fun v _ => ?_)
  have hd : Differentiable ℂ (fun z : ℂ => gammaComplex.denominator
      ((n : ℂ) * z + (n : ℂ) * (s v 0 - s v 1) +
        (((n : ℤ) * (k v 0 - k v 1)).natAbs : ℂ) / 2)) :=
    gammaComplex.entire.comp (by fun_prop)
  exact fun z => (hd.analyticAt z).meromorphicAt

set_option maxHeartbeats 1600000 in
/-- The line factorization and residue of Corollary II.2.4 for complex open-cell sections.
The constant multiplying the exceptional Whittaker coefficient is shared by all finite
sections with the stated tensor extensions. -/
theorem KPFiniteWhittakerContinuationProperties.exists_rankTwo_line
    (hCor : KPFiniteWhittakerContinuationProperties D c hOpen hπ hA σ hσ ε j)
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin 2 → ℝ}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    (hωex : IsKPAdelicExceptionalCharacter D c ω)
    (χ : Fin 2 → Fin 2 → HeckeCharacter K)
    (hχ : ∀ i j : Fin 2, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    (Λ : Fin 2 → Fin 2 → ℂ → ℂ)
    (hΛ : ∀ i j : Fin 2, i < j → (χ i j).IsCompletedLFunction (Λ i j))
    (Eis : Parameters → (E → ℂ) → E → ℂ) (U : Set Parameters)
    (hEis : ∀ ν ∈ kpEisensteinConvergenceSet l,
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ F : Parameters → E → ℂ,
        IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ν f = kpEisensteinSeries D σ (F ν))
    (hEismer : ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : E,
      IsMeromorphicOn 𝓘(ℂ, Parameters) (fun ν => Eis ν f g) U)
    (θ : (E → ℂ) → E → ℂ)
    (hθ : IsKPExceptionalResidue D (kpEisensteinSections D c σ hOpen hπ hA hσ ω) Λ Eis U θ)
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1) (hψ₀ : ∃ x, ψ x ≠ 1)
    (hψarch : ∀ (v : Place) (x : Langlands.Global.InfiniteCompletion K v),
      ψ (HeckeFunctionalEquation.infiniteAdditiveInclusion K v x) =
        complexStandardCharacter
          (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
            (IsTotallyComplex.isComplex v) x))
    (k : Place → Fin 2 → ℤ) (s : Place → Parameters)
    (hχarch : ∀ i j : Fin 2, i < j →
      ∀ (v : Place) (z : (Langlands.Global.InfiniteCompletion K v)ˣ),
        ((χ i j).infiniteComponent v z : ℂ) =
          kpComplexCharacter ((n : ℤ) * (k v i - k v j)) ((n : ℂ) * (s v i - s v j))
            (Units.mapEquiv
              (NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex
                (IsTotallyComplex.isComplex v)).toMulEquiv z))
    (J : Place → Parameters → Functions →ₗ[ℂ] ℂ)
    (hJ : ∀ v, IsKPComplexEntireJacquetContinuation (k v) (J v))
    (δ : Place → Fin 2 → ℝ) (φ : Place → Coordinates → ℝ)
    (hδ : ∀ v i, 0 < δ v i) (hφ : ∀ v, ContDiff ℝ (⊤ : ℕ∞) (φ v))
    {b₀ : ℝ} (hb₀ : 1 - l 0 + l 1 ≤ b₀)
    (hbs : ∀ w, -(s w 0 - s w 1).re ≤ b₀) :
    let archF v := KPComplexOpenCell.openCellSection (k v) (δ v) (φ v)
    let archJ v t := kpComplexCoordinateJacquetIntegral (archF v t)
    (∀ v, Differentiable ℂ (archJ v)) → (∀ v, archJ v (s v) ≠ 0) →
    let sections := kpEisensteinSections D c σ hOpen hπ hA hσ ω
    let W (f : E → ℂ) := letI := D.adelicTopology
      borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ f 1
    ∃ a : ℝ, 0 < a ∧ ∀ G : kpFiniteAdelicCover D → ℂ,
      (∀ F : Place → Parameters → Functions, (∀ v, IsKPComplexFlatFamily (k v) (F v)) →
        ∃ f ∈ sections, IsKPComplexSectionFactorization D j f G (fun v => F v (s v))) →
      ∀ f ∈ sections, IsKPComplexSectionFactorization D j f G (fun v => archF v (s v)) →
      ∃ (V : Set Parameters) (M : ℂ → ℂ), IsOpen V ∧ Dense V ∧ Meromorphic M ∧
        (∀ ν ∈ V, let z := kpRankTwoRootDifference ν
          b₀ < z.re → M z * kpRankTwoArchimedeanWhittakerLineProduct n k s archJ z =
            ((Real.pi : ℂ) ^ Fintype.card Place * Λ 0 1 (1 + (n : ℂ) * z)) *
              W (kpEisensteinSeries D σ (flatBorelFamily (kpNumberFieldAdelicProjection D) f
                (z • kpRankTwoRootDirection)))) ∧
        Tendsto (fun z => ((kpFiniteRootLFunction n k s 0 1 (Λ 0 1) ((n : ℂ) * z))⁻¹ *
          kpRankTwoJacquetLineProduct s archJ 0) * M z) (𝓝[≠] 0) (𝓝 ((a : ℂ) * W (θ f))) := by
  intro archF archJ hArchJ hArchJ₀
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let lift := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let W (f : E → ℂ) := borelWhittakerCoefficient lift ψ f 1
  let B (z : ℂ) := (kpFiniteRootLFunction n k s 0 1 (Λ 0 1) ((n : ℂ) * z))⁻¹ *
    kpRankTwoJacquetLineProduct s archJ 0
  let R (z : ℂ) := (Real.pi : ℂ) ^ Fintype.card Place * Λ 0 1 (1 + (n : ℂ) * z)
  have hJ' (v : Place) := (hJ v).isKPComplexJacquetContinuation
  have hCor' := hCor ω l hω hl χ hχ Λ hΛ Eis U hEis hEismer ψ hψ hψK hψ₀ hψarch k s hχarch J hJ'
  obtain ⟨a, ha, haG⟩ := hCor'
  refine ⟨a, ha, fun G hG f hf hfG => ?_⟩
  obtain ⟨Φ, V, hΦ, _, _, _, hΦF⟩ := haG G hG
  have hArchF (v : Place) : IsKPComplexFlatFamily (k v) (archF v) :=
    KPComplexOpenCell.isKPComplexFlatFamily_openCellSection (k v) (hδ v) (hφ v)
  obtain ⟨⟨V', hV'V, hArch, hEq⟩, hlim⟩ := hΦF archF f hArchF ⟨hf, hfG⟩
  have hJval (v : Place) (t : Parameters) : J v t (archF v t) = archJ v t :=
    KPComplexOpenCell.entireJacquetContinuation_apply_openCellSection
      (hJ v) (hδ v) (hφ v) (hArchJ v) t
  have hJshift (v : Place) (t : Parameters) (z : ℂ) :
      archJ v (fun i => t i + z) = archJ v t :=
    KPComplexOpenCell.jacquetIntegral_openCellSection_add_const (k v) (δ v) (φ v) t z
  have hflat := isFlatBorelFamily_flatBorelFamily p f
  have hW (ν : Parameters) (hν : b₀ < (kpRankTwoRootDifference ν).re) :
      W (Eis ν f) = W (Eis (kpRankTwoRootDifference ν • kpRankTwoRootDirection) f) := by
    have hνc := mem_kpEisensteinConvergenceSet_of_kpRankTwoRootDifference (hb₀.trans_lt hν)
    have hline : kpRankTwoRootDifference ν • kpRankTwoRootDirection ∈ kpEisensteinConvergenceSet l :=
      mem_kpEisensteinConvergenceSet_of_kpRankTwoRootDifference
        (by simpa only [kpRankTwoRootDifference_smul_direction] using hb₀.trans_lt hν)
    rw [hEis ν hνc f hf _ hflat, hEis _ hline f hf _ hflat]
    exact borelWhittakerCoefficient_genuineEisensteinSeries_flat_rootLine lift ψ f ν
  have hFactor (ν : Parameters) (hν : ν ∈ V') :
      Φ ν * (∏ v, kpComplexNormalizedWhittakerFactor n (k v) (s v + ν) * archJ v (s v + ν)) =
        R (kpRankTwoRootDifference ν) * W (Eis ν f) := by
    simpa only [hJval, kpRankTwoPositiveRoots_eq, Finset.card_singleton, Finset.prod_singleton,
      mul_one, R, kpRankTwoRootDifference_apply] using hEq ν hν
  have hΛmer : Meromorphic (Λ 0 1) := fun z => (hΛ 0 1 (by decide)).1 z (mem_univ z)
  have hB : MeromorphicAt B 0 :=
    ((meromorphic_kpRankTwoFiniteRootLFunction k s hΛmer).fun_inv.fun_mul
      (Meromorphic.const _)) 0
  have hlim' : Tendsto (fun ν => B (kpRankTwoRootDifference ν) * Φ ν)
      (𝓝[V] 0) (𝓝 ((a : ℂ) * W (θ f))) := by
    simpa only [kpRankTwoPositiveRoots_eq, Finset.prod_singleton, B, kpRankTwoRootDifference_apply,
      kpRankTwoJacquetLineProduct, zero_smul, add_zero, mul_comm, mul_left_comm, mul_assoc]
      using hlim hωex θ hθ
  obtain ⟨M, hM, hMfact, hMlim⟩ := exists_kpRankTwoFiniteWhittakerLine (NeZero.pos n) k s
    hArchJ hArchJ₀ hJshift hbs hΦ hArch.1 hArch.2.1 hV'V hW hFactor hB hlim'
  refine ⟨V', M, hArch.1, hArch.2.1, hM, fun ν hν hz => ?_, hMlim⟩
  have hline : kpRankTwoRootDifference ν • kpRankTwoRootDirection ∈ kpEisensteinConvergenceSet l :=
    mem_kpEisensteinConvergenceSet_of_kpRankTwoRootDifference
      (by simpa only [kpRankTwoRootDifference_smul_direction] using hb₀.trans_lt hz)
  simpa only [hEis _ hline f hf _ hflat] using hMfact ν hν hz

end Langlands.KazhdanPatterson
